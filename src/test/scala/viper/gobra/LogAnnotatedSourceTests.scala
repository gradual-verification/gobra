// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.gobra

import java.nio.file.{Files, Path}
import org.scalatest.funsuite.AnyFunSuite
import viper.gobra.frontend.{Config, InputConfig, ScallopGobraConfig}
import viper.gobra.reporting.{AnnotatedSourceLogWriter, NoopReporter, VerifierResult}
import viper.gobra.util.DefaultGobraExecutionContext

import scala.concurrent.Await
import scala.concurrent.duration._
import scala.jdk.CollectionConverters._

class LogAnnotatedSourceTests extends AnyFunSuite {
  private def withDirectory(test: Path => Unit): Unit = {
    val directory = Files.createTempDirectory("gobra-log-annotated-source-tests")
    try test(directory)
    finally {
      val files = Files.list(directory)
      try files.iterator().asScala.foreach(Files.delete(_))
      finally files.close()
      Files.delete(directory)
    }
  }

  private def config(args: String*): Config =
    new ScallopGobraConfig(args, isInputOptional = true).config.fold(
      errors => fail(errors.map(_.formattedMessage).mkString("\n")), identity)

  private def verify(config: Config): VerifierResult = {
    val executor = new DefaultGobraExecutionContext()
    try Await.result(new Gobra().verify(config.packageInfoInputMap.keys.head,
      config.copy(reporter = NoopReporter))(executor), 60.seconds)
    finally executor.terminateAndAssertInexistanceOfTimeout()
  }

  /** Writes `source` to `name` in `directory`, verifies it with the log enabled, and returns the result and the
    * lines of the annotated copy. */
  private def annotate(directory: Path, name: String, source: String): (VerifierResult, Vector[String]) = {
    val input = directory.resolve(name)
    Files.writeString(input, source)
    val result = verify(config("-i", input.toString, "--logAnnotatedSource"))
    (result, annotatedLines(input))
  }

  private def annotatedLines(input: Path): Vector[String] =
    Files.readString(AnnotatedSourceLogWriter.outputFile(input)).split("\n", -1).toVector

  /** The text that an annotated line had before comments were added to it. */
  private def withoutComments(line: String): String = {
    val comment = line.indexOf(" // ")
    if (comment < 0) line else line.substring(0, comment)
  }

  test("logAnnotatedSource defaults to false and survives CLI and in-file configuration merging") {
    assert(!config().logAnnotatedSource)
    val enabled = new ScallopGobraConfig(Seq("--logAnnotatedSource"), isInputOptional = true).toInputConfig
    assert(enabled.config(isInputOptional = true).exists(_.logAnnotatedSource))
    assert(Config().applyInputConfig(enabled).logAnnotatedSource)
    assert((InputConfig() orElse enabled).config(isInputOptional = true).exists(_.logAnnotatedSource))
    assert((InputConfig() merge enabled).config(isInputOptional = true).exists(_.logAnnotatedSource))
  }

  test("each logged statement's line gets the heap and the path conditions added since the previous one") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Cell struct {
          |	value int
          |}
          |
          |requires x > 0
          |requires acc(&c.value)
          |func store(c *Cell, x int) {
          |	y := x + 1
          |	c.value = y
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "store.gobra", source)
      assert(result == VerifierResult.Success)
      // only comments are added
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // the first logged statement shows the path conditions of the precondition as well
      assert(lines(9).startsWith("\ty := x + 1 // {heap: [acc(&c.value)], pcs_added: ["))
      assert(lines(9).contains("(x > 0)"))
      assert(lines(9).contains("(y == (x + 1))"))
      // later statements only show what they added
      assert(lines(10).startsWith("\tc.value = y // {heap: [acc(&c.value)], pcs_added: [(c.value == y)"))
      assert(!lines(10).contains("(x > 0)"))
      // the end of the function
      assert(lines(11).startsWith("} // {heap: [acc(&c.value)], pcs_added: []}"))
      // lines without statements have no state
      Seq(1, 2, 3, 4, 5, 6, 7, 8).foreach(index => assert(!lines(index).contains("heap:")))
    }
  }

  test("paths that part when a predicate is unfolded are guarded by a conditional expression") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Node struct {
          |	val  int
          |	next *Node
          |}
          |
          |pred list(n *Node) {
          |	acc(&n.val) && acc(&n.next) && (n.next != nil ==> list(n.next))
          |}
          |
          |requires list(n)
          |ensures  list(n)
          |func touch(n *Node) {
          |	unfold list(n)
          |	n.val = 0
          |	fold list(n)
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "list.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // unfolding branches on whether the list continues: the heaps of the two paths differ
      val unfolded = lines(14)
      assert(unfolded.startsWith("\tunfold list(n) // (n.next != nil) ? {heap: [list(n.next), acc(&n.next), acc(&n.val)], pcs_added: ["))
      assert(unfolded.contains("} : {heap: [acc(&n.next), acc(&n.val)], pcs_added: ["))
      assert(unfolded.contains("(n.next == nil)"))
      assert(lines(15).startsWith("\tn.val = 0 // (n.next != nil) ? {heap: ["))
      // after folding, both paths have the same state, which is shown once
      assert(lines(16) == "\tfold list(n) // {heap: [list(n)], pcs_added: []}")
    }
  }

  test("path conditions that are not printed as Gobra code are left out") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |requires x > 0
          |requires len(s) > 0
          |requires forall i int :: 0 <= i && i < len(s) ==> acc(&s[i])
          |func first(s []int, x int) (res int) {
          |	res = s[0] + x
          |	return res
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "slice.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      val assigned = lines(6)
      assert(assigned.startsWith("\tres = s[0] + x // {heap: ["))
      val start = assigned.indexOf(", pcs_added: [")
      val pathConditions = assigned.substring(start, assigned.indexOf("]}", start))
      assert(pathConditions.contains("(x > 0)"))
      // The permissions to the elements of a slice are quantified. What Silicon records about them, and what the
      // encoding of slices adds, such as (slen[Int](s) > 0) and the value that is read from s[0], is not Gobra code.
      Seq("🦁", "🐉", "$", "@", "[Int](").foreach(encoded => assert(!pathConditions.contains(encoded)))
    }
  }

  test("the definition of a name is only appended if a state uses the name") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Cell struct {
          |	value int
          |}
          |
          |requires acc(&c.value)
          |func incr(c *Cell) {
          |	c.value = c.value + 1
          |}
          |
          |requires acc(&d.value)
          |func add(d *Cell, s []int) {
          |	d.value = d.value + len(s)
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "definitions.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      val (states, others) = lines.flatMap(_.split(" // ").drop(1)).partition(_.contains("{heap: "))
      val definitions = others.flatMap(_.split("; "))
      // The value that c.value had before the assignment has a name, which the state after the assignment uses.
      assert(definitions.count(_.endsWith(" = c.value")) == 1)
      // The value that d.value had before its assignment gets a name as well, when the path condition of the
      // assignment is printed. It is left out, because the length of a slice is not printed as Gobra code, and
      // with it goes the definition of the name.
      assert(!definitions.exists(_.endsWith(" = d.value")))
      definitions.foreach { definition =>
        val name = definition.takeWhile(_ != ' ')
        assert(states.exists(_.contains(name)), s"no state uses $name")
      }
    }
  }

  test("the targets of pointers and the variables whose address is taken are printed as Gobra code") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |requires acc(a) && acc(b)
          |func swap(a *int, b *int) {
          |	tmp := *a
          |	*a = *b
          |	*b = tmp
          |}
          |
          |func client() {
          |	x@ := 1
          |	p := &x
          |	q@ := p
          |	r := &q
          |	**r = 2
          |	assert x == 2
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "pointers.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // the target of a pointer: the permission to it is written with the pointer, its value as the dereference
      assert(lines(4).startsWith("\ttmp := *a // {heap: [acc(b), acc(a)], pcs_added: ["))
      assert(lines(4).contains("(tmp == *a)"))
      assert(lines(5).contains("(*a == *b)"))
      assert(lines(6).contains("(*b == tmp)"))
      // the value that *a had before its assignment has a name, which is defined where *a first had it
      assert(lines(3).endsWith(" = *a"))
      // a variable whose address is taken is in the heap: the permission to it is written with its address
      assert(lines(10).startsWith("\tx@ := 1 // {heap: [acc(&x)], pcs_added: [(&x != null), "))
      assert(lines(10).contains("(x == 1)"))
      assert(lines(11) == "\tp := &x // {heap: [acc(&x)], pcs_added: [(p == &x)]}")
      assert(lines(12).startsWith("\tq@ := p // {heap: [acc(&q), acc(&x)], pcs_added: [(&q != null), "))
      assert(lines(12).contains("(q == p)"))
      assert(lines(13) == "\tr := &q // {heap: [acc(&q), acc(&x)], pcs_added: [(r == &q)]}")
      // The assignment goes through q, which holds the pointer: Silicon knows the location that it changes as the
      // target of that pointer from then on, so the permission to it is acc(q), next to acc(&q) for q itself. That
      // the target is x follows from the conditions above.
      assert(lines(14).startsWith("\t**r = 2 // {heap: [acc(q), acc(&q)], pcs_added: [(*q == 2)"))
      // nothing is printed by its encoding
      lines.flatMap(_.split(" // ").drop(1)).foreach { comment =>
        Seq("$", "@", "#").foreach(encoded => assert(!comment.contains(encoded), comment))
      }
    }
  }

  test("a field of a struct is selected from a pointer, and its address differs from its value") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Node struct {
          |	val  int
          |	next *Node
          |}
          |
          |requires acc(p) && acc(*p)
          |func advance(p **Node) {
          |	s@ := Node{val: 1}
          |	n := *p
          |	n.val = s.val
          |	(*p).next = &s
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "fields.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      def heap(line: String): String = line.substring(line.indexOf("{heap: ["), line.indexOf("], pcs_added: "))
      // The fields of the node are reached through the target of p, as long as no variable holds the pointer: a
      // selector binds tighter than a dereference. The fields of s are fields of the variable itself. A permission
      // is written with a pointer to its location: p for the target of p, the address of a field for the field.
      Seq("acc(p)", "acc(&(*p).val)", "acc(&(*p).next)", "acc(&s.val)", "acc(&s.next)").foreach { chunk =>
        assert(heap(lines(9)).contains(chunk), lines(9))
      }
      // the address of a field is not its value
      assert(lines(9).contains("(&s.val != null)"))
      assert(lines(9).contains("(&(*p).val != null)"))
      assert(lines(10).contains("(n == *p)"))
      // the assignment goes through n: from then on, the field that it changes is a field of n
      assert(heap(lines(11)).contains("acc(&n.val)"))
      assert(lines(11).contains("(n.val == s.val)"))
      // the address of s, which is a pointer to the struct
      assert(lines(12).contains("((*p).next == &s)"))
    }
  }

  test("a global variable is printed by its name") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Counter struct {
          |	f int
          |}
          |
          |var total@ int
          |var current@ *Counter
          |
          |requires acc(&total) && acc(&current)
          |func record(c *Counter) {
          |	total = total + 1
          |	current = c
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "globals.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // a global variable is encoded as a function that has its address
      assert(lines(11).startsWith("\ttotal = total + 1 // {heap: ["))
      Seq("acc(&total)", "acc(&current)", "(&total != null)", "(&current != null)").foreach { text =>
        assert(lines(11).contains(text), lines(11))
      }
      assert(lines(12).contains("(current == c)"))
      lines.slice(10, 14).flatMap(_.split(" // ").drop(1)).foreach { comment =>
        Seq("$", "#", "_G").foreach(encoded => assert(!comment.contains(encoded), comment))
      }
    }
  }

  test("predicates and pure methods with a receiver are applied to it as in Gobra") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Counter struct {
          |	n int
          |}
          |
          |pred (c *Counter) Mem() {
          |	acc(&c.n)
          |}
          |
          |requires acc(c.Mem(), 1/2)
          |decreases
          |pure func (c *Counter) Value() int {
          |	return unfolding acc(c.Mem(), 1/2) in c.n
          |}
          |
          |decreases
          |pure func double(x int) int {
          |	return 2 * x
          |}
          |
          |type Valued interface {
          |	pred Mem()
          |}
          |
          |(*Counter) implements Valued
          |
          |requires c.Mem() && c.Value() == double(d)
          |ensures  c.Mem()
          |func bump(c *Counter, d int) {
          |	unfold c.Mem()
          |	c.n = c.n + 1
          |	fold c.Mem()
          |}
          |
          |requires v.Mem()
          |ensures  v.Mem()
          |func keep(v Valued, d int) {
          |	d = d + 1
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "receivers.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // a pure method is applied to its receiver, a pure function to all its arguments
      assert(lines(30).contains("(c.Value() == double(d))"))
      // The predicate implements a predicate of an interface, so the encoding applies it to an interface value that
      // holds c: the receiver is c all the same, and so is the receiver in the body of the predicate.
      assert(lines(30).startsWith("\tunfold c.Mem() // {heap: [acc(&c.n)], pcs_added: ["))
      assert(lines(32) == "\tfold c.Mem() // {heap: [c.Mem()], pcs_added: []}")
      // the predicate of the interface, applied to a value of the interface type
      assert(lines(38).startsWith("\td = d + 1 // {heap: [v.Mem()], pcs_added: ["))
    }
  }

  test("the value of a pure method in an earlier heap has a name of its own") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Counter struct {
          |	n int
          |}
          |
          |pred (c *Counter) Mem() {
          |	acc(&c.n)
          |}
          |
          |requires acc(c.Mem(), 1/2)
          |decreases
          |pure func (c *Counter) Value() int {
          |	return unfolding acc(c.Mem(), 1/2) in c.n
          |}
          |
          |requires c.Mem()
          |ensures  c.Mem() && c.Value() == old(c.Value()) + 1
          |func incr(c *Counter) {
          |	unfold c.Mem()
          |	c.n = c.n + 1
          |	fold c.Mem()
          |}
          |
          |requires c.Mem() && c.Value() == 0
          |func client(c *Counter) {
          |	incr(c)
          |	incr(c)
          |	assert c.Value() == 2
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "heaps.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // The method reads the heap, so each call of incr relates its values in two heaps. In the state after a call,
      // c.Value() is the value in the heap of that state. The value before the call has a name, which is defined at
      // the line after which the heap first was as the method read it: the start of the function, and the first call.
      assert(lines(25).endsWith(" // cとValueとと_26_13 = c.Value()"))
      assert(lines(26).contains("(cとValueとと_26_13 == 0)"))
      assert(lines(26).contains("(c.Value() == (cとValueとと_26_13 + 1))"))
      assert(lines(26).endsWith(" // cとValueとと_27_2 = c.Value()"))
      assert(lines(27).contains("(c.Value() == (cとValueとと_27_2 + 1))"))
      assert(lines(28).contains("(c.Value() == 2)"))
      // no condition states the value of the method in terms of itself
      assert(!lines.exists(_.contains("(c.Value() == (c.Value() + 1))")))
    }
  }

  test("the result of a call is printed as the variable that it is assigned to, or named after the call") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Counter struct {
          |	n int
          |}
          |
          |ensures acc(&res.n) && res.n == v
          |func create(v int) (res *Counter) {
          |	res = &Counter{n: v}
          |	return res
          |}
          |
          |ensures 0 <= r
          |func random() (r int)
          |
          |ensures 0 <= q && rem < d
          |func divide(n int, d int) (q int, rem int)
          |
          |func client() {
          |	c := create(3)
          |	k := random()
          |	c.n = k + random()
          |	_, m := divide(k, 2)
          |	c.n = m
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "calls.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // What the postconditions say about the results `res` and `r` of the callees is said about c and k. That a
      // variable equals the result that it was assigned is not shown: it would compare the variable with itself.
      assert(lines(19) == "\tc := create(3) // {heap: [acc(&c.n)], pcs_added: [(&c.n != null), (c.n == 3)]}")
      assert(lines(20) == "\tk := random() // {heap: [acc(&c.n)], pcs_added: [(0 <= k)]}")
      // A result that no variable holds has a name after the call, which the line of the call defines.
      assert(lines(21).contains("(0 <= randomとと_22_12)"))
      assert(lines(21).contains("(c.n == (k + randomとと_22_12))"))
      assert(lines(21).endsWith(" // randomとと_22_12 = random()"))
      // Of two results, the one that the source discards has a name after the call and the result parameter, and
      // the other one is the variable m.
      assert(lines(22) == "\t_, m := divide(k, 2) // {heap: [acc(&c.n)], pcs_added: [(0 <= divideとkとと2ととq_23_10), " +
        "(m < 2)]} // divideとkとと2ととq_23_10, _ = divide(k, 2)")
      // the callees' names for their results, and the temporaries of the encoding, do not occur in the caller
      lines.slice(19, 25).flatMap(_.split(" // ").drop(1)).foreach { comment =>
        assert("""\b(res|r|rem|q|N\d+)\b""".r.findFirstIn(comment).isEmpty, comment)
      }
    }
  }

  test("a parameter that is assigned stands for its new value, and its value at the start has a name") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Node struct {
          |	val  int
          |	next *Node
          |}
          |
          |requires x > 0
          |func assigned(x int) (res int) {
          |	x = 5
          |	return x
          |}
          |
          |requires acc(&p.val) && acc(&p.next) && p.next != nil && acc(&p.next.val)
          |func walk(p *Node) {
          |	p.val = 1
          |	p = p.next
          |	p.val = 2
          |}
          |
          |requires acc(&n.val)
          |func (n *Node) drop() {
          |	share n
          |	q := &n
          |	*q = nil
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "parameters.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // The encoding has two variables for a parameter: the parameter of the Viper method, which keeps the value
      // from the start, and a copy of it that the body assigns. After the assignment, x is the new value, and the
      // precondition is about the value that x had at the start, under a name that the line of the parameter defines.
      assert(lines(8).endsWith(" // x_9_15 = x"))
      assert(lines(9) == "\tx = 5 // {heap: [], pcs_added: [(x_9_15 > 0), (res == 0), (x == 5)]}")
      // The permissions of the precondition are to the fields of the node that p pointed to at the start. They are
      // fields of p until p is assigned, and of its value at the start from then on.
      assert(lines(14).endsWith(" // p_15_11 = p"))
      assert(lines(15).startsWith("\tp.val = 1 // {heap: [acc(&p.val), acc(&p.next), acc(&p.next.val)], pcs_added: ["))
      assert(lines(16) == "\tp = p.next // {heap: [acc(&p_15_11.val), acc(&p_15_11.next), acc(&p_15_11.next.val)], " +
        "pcs_added: [(p == p_15_11.next)]}")
      assert(lines(17).startsWith("\tp.val = 2 // {heap: [acc(&p.val), acc(&p_15_11.next), acc(&p_15_11.val)], "))
      // a receiver whose address is taken is copied into the heap
      assert(lines(21).endsWith(" // n_22_6 = n"))
      assert(lines(23) == "\tq := &n // {heap: [acc(&n), acc(&n.val)], pcs_added: [(q == &n)]}")
      assert(lines(24).startsWith("\t*q = nil // {heap: [acc(q), acc(&n_22_6.val)], pcs_added: ["))
      // no state says that a variable has the value that it had at the start, as the copy of the parameter would
      lines.flatMap(_.split(" // ").drop(1)).filter(_.contains("{heap: ")).foreach { state =>
        assert("""\((\w+)_\d+_\d+ == \1\)""".r.findFirstIn(state).isEmpty, state)
      }
    }
  }

  test("the zero value of a named result is a value of the result, and not of the result of the Viper method") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |func first(x int) (res int) {
          |	res = x + 1
          |	return
          |}
          |
          |requires n >= 0
          |func count(n int) (s int) {
          |	invariant 0 <= n && 0 <= s
          |	for n > 0 {
          |		n = n - 1
          |		s = s + 1
          |	}
          |	return s
          |}
          |
          |func kept(x int) (res int) {
          |	y := x + 1
          |	return y
          |}
          |
          |func unnamed(x int) int {
          |	return x + 1
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "results.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // A named result has the zero value of its type until it is assigned: as long as it has, the result is 0.
      assert(lines(18) == "\ty := x + 1 // {heap: [], pcs_added: [(res == 0), (y == (x + 1))]}")
      assert(lines(19) == "\treturn y // {heap: [], pcs_added: [(res == y)]}")
      // Once the result is assigned, its name is the new value, and the zero value has a name that the line of the
      // result defines. The state does not say that the result is 0 and x + 1.
      assert(lines(2).endsWith(" // res_3_20 = res"))
      assert(lines(3) == "\tres = x + 1 // {heap: [], pcs_added: [(res_3_20 == 0), (res == (x + 1))]}")
      // a loop that reads the result before the function assigns it: its invariant holds for the zero value
      assert(lines(8).endsWith(" // n_9_12 = n; s_9_20 = s"))
      Seq("(n_9_12 >= 0)", "(s_9_20 == 0)", "(0 <= s_9_20)").foreach(text => assert(lines(11).contains(text), lines(11)))
      // The result of the Viper method has no value of the source before the function returns, and a result
      // without a name is not a variable of the source at all: nothing is said about a zero value of it.
      assert(lines(22) == "func unnamed(x int) int {")
      assert(lines(23) == "\treturn x + 1 // {heap: [], pcs_added: [(result == (x + 1))]}")
    }
  }

  test("a result without a name is called result, or by its index if there are several") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |func early(x int) int {
          |	if x > 0 {
          |		return 1
          |	}
          |	return 0
          |}
          |
          |func pair(x int) (int, bool) {
          |	return x, x > 0
          |}
          |
          |func taken(xs int) int {
          |	result := xs * 2
          |	return result + 1
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "unnamed.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // what a return statement returns
      assert(lines(4) == "\t\treturn 1 // {heap: [], pcs_added: [(x > 0), (result == 1)]}")
      assert(lines(6) == "\treturn 0 // {heap: [], pcs_added: [(!(x > 0)), (result == 0)]}")
      assert(lines(10) == "\treturn x, x > 0 // {heap: [], pcs_added: [(result0 == x), (result1 == (x > 0))]}")
      // the function has a variable `result` of its own, which keeps its name
      assert(lines(14) == "\tresult := xs * 2 // {heap: [], pcs_added: [(result == (xs * 2))]}")
      assert(lines(15) == "\treturn result + 1 // {heap: [], pcs_added: [(result_ == (result + 1))]}")
      // the encoding's names for the results do not occur
      lines.flatMap(_.split(" // ").drop(1)).foreach(comment => assert(!comment.contains("_PO"), comment))
    }
  }

  test("returning a result with a name, or assigning a variable to itself, does not change its value") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |func one(x int) (res int) {
          |	res = x + 1
          |	return res
          |}
          |
          |func two(x int) (a int, err error) {
          |	a = x
          |	return a, nil
          |}
          |
          |func kept(x int) (res int) {
          |	share res
          |	res = x
          |	q := &res
          |	*q = 4
          |	return res
          |}
          |
          |func same(x int) int {
          |	x = x
          |	return x
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "returns.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // The encoding of `return res` assigns the result to itself before it leaves the function. The result has the
      // value that it had: the state says nothing new, and the line of the assignment before defines no name for
      // an earlier value.
      assert(lines(3) == "\tres = x + 1 // {heap: [], pcs_added: [(res_3_18 == 0), (res == (x + 1))]}")
      assert(lines(4) == "\treturn res // {heap: [], pcs_added: []}")
      // of two results, the one that is returned as it is
      assert(lines(8) == "\ta = x // {heap: [], pcs_added: [(a_8_18 == 0), (err == nil), (a == x)]}")
      assert(lines(9) == "\treturn a, nil // {heap: [], pcs_added: [(err == nil)]}")
      // a result in the heap, which was last assigned through a pointer
      assert(lines(16) == "\t*q = 4 // {heap: [acc(q)], pcs_added: [(*q == 4), (q != null)]}")
      assert(lines(17) == "\treturn res // {heap: [acc(&res)], pcs_added: []}")
      // an assignment of a variable to itself in the source
      assert(lines(21) == "\tx = x // {heap: [], pcs_added: []}")
      assert(lines(22) == "\treturn x // {heap: [], pcs_added: [(result == x)]}")
      // no state says that a variable has the value that it had at an earlier line
      lines.flatMap(_.split(" // ").drop(1)).filter(_.contains("{heap: ")).foreach { state =>
        assert("""\((\w+) == \w*\1_\d+_\d+\)""".r.findFirstIn(state).isEmpty, state)
      }
    }
  }

  test("a value that is converted to an interface type is printed as the value") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Counter struct {
          |	n int
          |}
          |
          |pred owns(v interface{}, w interface{})
          |
          |requires owns(c, d)
          |func keep(c *Counter, d int, e error) {
          |	var i interface{} = c
          |	var j interface{} = d
          |	if e != nil {
          |		assert i != j
          |	}
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "interfaces.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // The encoding of an interface value that holds c or d is a pair of the value and its type, for which Gobra has
      // no syntax: where an interface type is expected, the source has the value.
      assert(lines(10) == "\tvar i interface{} = c // {heap: [owns(c, d)], pcs_added: [(i == c)]}")
      assert(lines(11) == "\tvar j interface{} = d // {heap: [owns(c, d)], pcs_added: [(j == d)]}")
      // nil of an interface type is a pair as well, of no value and the type of nil
      assert(lines(13) == "\t\tassert i != j // {heap: [owns(c, d)], pcs_added: [(e != nil)]}")
      assert(lines(15).startsWith("} // (e != nil) ? {heap: [owns(c, d)], pcs_added: []} : "))
      lines.flatMap(_.split(" // ").drop(1)).foreach { comment =>
        Seq("box_Poly", "tuple2").foreach(encoded => assert(!comment.contains(encoded), comment))
      }
    }
  }

  test("a value is named after the chunk that holds it on the path of the state") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Node struct {
          |	next *Node
          |	val  int
          |}
          |
          |pred list(n *Node) {
          |	acc(&n.val) && acc(&n.next) && (n.next != nil ==> list(n.next))
          |}
          |
          |requires acc(p) && list(*p)
          |func branches(p **Node, b bool) {
          |	if b {
          |		x := *p
          |		unfold list(x)
          |	} else {
          |		y := *p
          |		unfold list(y)
          |	}
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "branches.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // Both branches unfold the same predicate instance, so the fields of the node hold the same values in both.
      // In each branch they are the fields of the variable of that branch.
      assert(lines(15).startsWith(
        "\t\tunfold list(x) // (x.next != nil) ? {heap: [list(x.next), acc(&x.next), acc(&x.val), "))
      assert(lines(18).startsWith(
        "\t\tunfold list(y) // (y.next != nil) ? {heap: [list(y.next), acc(&y.next), acc(&y.val), "))
      val names = "[A-Za-z0-9_]+".r.findAllIn(lines(18)).toSet
      assert(!names.exists(name => name == "x" || name.startsWith("x_")))
    }
  }

  test("the runs of a loop for the states of its invariant are shown as alternatives") {
    withDirectory { directory =>
      val source =
        """package main
          |
          |type Cell struct {
          |	value int
          |}
          |
          |requires acc(&c.value)
          |func loop(n int, c *Cell) {
          |	i := 0
          |	held := true
          |	invariant 0 <= i
          |	invariant held ==> acc(&c.value)
          |	for i < n {
          |		i = i + 1
          |		held = held
          |	}
          |}
          |""".stripMargin
      val (result, lines) = annotate(directory, "loop.gobra", source)
      assert(result == VerifierResult.Success)
      assert(lines.map(withoutComments) == source.split("\n", -1).toVector)
      // The invariant holds in two states, with and without the permission, and the loop is executed for each of
      // them. These are two paths, which part at the condition of the implication.
      assert(lines(13).startsWith("\t\ti = i + 1 // held ? {heap: [acc(&c.value)], pcs_added: ["))
      assert(lines(13).contains("} : {heap: [], pcs_added: ["))
      assert(!lines.exists(_.contains(", then ")))
    }
  }

  test("every input file is annotated beside it, also when the verification is chopped") {
    withDirectory { directory =>
      val first = directory.resolve("first.test.gobra")
      val second = directory.resolve("second.go")
      Files.writeString(first,
        "package main\nfunc first() {\n\tassert true\n}\nfunc another() {\n\tassert 1 < 2\n}\n")
      Files.writeString(second, "package main\nfunc second() {\n\t//@ assert true\n}\n")
      val cfg = config("-i", first.toString, second.toString, "--logAnnotatedSource", "--chop", "2")
      assert(verify(cfg) == VerifierResult.Success)
      val firstLines = annotatedLines(first)
      val secondLines = annotatedLines(second)
      assert(AnnotatedSourceLogWriter.outputFile(first) == directory.resolve("first.test.gobra.annotated"))
      assert(AnnotatedSourceLogWriter.outputFile(second) == directory.resolve("second.go.annotated"))
      assert(firstLines.map(withoutComments) == Files.readString(first).split("\n", -1).toVector)
      // the methods of a file are verified by different tasks, and each is annotated exactly once
      assert(firstLines(2) == "\tassert true // {heap: [], pcs_added: []}")
      assert(firstLines(5) == "\tassert 1 < 2 // {heap: [], pcs_added: []}")
      // statements in the annotations of a Go file
      assert(secondLines(2) == "\t//@ assert true // {heap: [], pcs_added: []}")
      assert(!firstLines.exists(_.contains("second")))
    }
  }

  test("the statements before a verification error are annotated") {
    withDirectory { directory =>
      val (result, lines) = annotate(directory, "failure.gobra",
        "package main\nfunc failure(x int) {\n\ty := x\n\tassert y > 0\n\ty = 2\n}\n")
      assert(result.isInstanceOf[VerifierResult.Failure])
      assert(lines(2) == "\ty := x // {heap: [], pcs_added: [(y == x)]}")
      // the path ends at the failing assertion
      assert(lines(3) == "\tassert y > 0")
      assert(lines(4) == "\ty = 2")
    }
  }

  test("verification without logAnnotatedSource does not create an annotated copy") {
    withDirectory { directory =>
      val input = directory.resolve("disabled.gobra")
      Files.writeString(input, "package main\nfunc disabled() { assert true }\n")
      assert(verify(config("-i", input.toString)) == VerifierResult.Success)
      assert(!Files.exists(AnnotatedSourceLogWriter.outputFile(input)))
    }
  }
}
