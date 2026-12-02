// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.gobra.reporting

import viper.gobra.ast.{frontend, internal}
import viper.gobra.frontend.PackageResolver.RegularImport
import viper.gobra.frontend.info.TypeInfo
import viper.gobra.translator.Names
import viper.gobra.translator.library.fields.Fields
import viper.silicon.logger.{DomainFunctionRole, FunctionRole, VariableRole}
import viper.silver.{ast => vpr}

import java.nio.file.Path
import scala.collection.concurrent.TrieMap

/** Recovers display names without changing the identifiers used for verification. */
object SourceNames {
  def fromViper(node: vpr.Node): Option[String] = Source.unapply(node).flatMap { info =>
    info.node match {
      case internal.FieldRef(_, field) => Some(fieldName(field))
      case _: internal.LocalVar | _: internal.BoundVar | _: internal.Parameter =>
        identifier(info.pnode)
      case global: internal.GlobalVar => globalVariableName(node, info.pnode, global)
      case _ => memberProxy(node, info.node).flatMap(memberName)
    }
  }

  /** The type of the variable of the source that `node` declares, as the source writes it, if it declares the
    * variable of a quantifier: `int32` for the declaration that encodes `i` in `forall i int32 :: ...`. */
  def typeOf(node: vpr.Node): Option[String] = Source.unapply(node).flatMap { info =>
    info.pnode match {
      case frontend.PBoundVariable(_, typ) => Some(typePrinter.format(typ))
      case _ => None
    }
  }

  private lazy val typePrinter = new frontend.DefaultPrettyPrinter

  /** What `node` has of the variable of the source that it encodes: Gobra encodes a shared variable (`x@`), whose
    * address can be taken, by its address, and keeps the value in the heap; an exclusive variable is encoded by
    * its value. A local variable or a parameter is a local variable of the Viper program, and a global variable is
    * a function without arguments (`DefaultGlobalVarEncoding`). Temporaries of the encoding can carry the source
    * metadata of a variable, but only its own encoding has its name. */
  def variableRole(node: vpr.Node): Option[VariableRole] = Source.unapply(node).flatMap { info =>
    val variable: Option[internal.Var] = (node, info.node) match {
      case (declaration: vpr.LocalVarDecl, local: internal.BodyVar) if declaration.name == local.id => Some(local)
      case (use: vpr.AbstractLocalVar, local: internal.BodyVar) if use.name == local.id => Some(local)
      case (_, global: internal.GlobalVar) if encodesGlobalVariable(node, global) => Some(global)
      case _ => None
    }
    variable.map(v => if (v.typ.addressability.isShared) VariableRole.Address else VariableRole.Value)
  }

  /** Whether the predicate or function that `node` declares or applies has a receiver in the source, which Gobra
    * applies it to as `receiver.name(arguments)`: a predicate or a pure method of a type or of an interface, or a
    * built-in one such as `c.SendChannel()`. The encoding passes the receiver as the first argument. */
  def hasReceiver(node: vpr.Node): Boolean = Source.unapply(node).exists { info =>
    memberProxy(node, info.node).exists {
      case _: internal.MethodProxy | _: internal.MPredicateProxy => true
      case _ => false
    }
  }

  /** Whether `field` holds the value of a memory location, so that for a pointer `p`, `p.field` is `*p`: the
    * fields that `Fields` generates do, one for each type of the values that are stored. */
  def isPointerTarget(field: vpr.Field): Boolean =
    field.info.getUniqueInfo[Fields.MemoryLocation.type].isDefined

  private def encodesGlobalVariable(node: vpr.Node, global: internal.GlobalVar): Boolean = node match {
    case function: vpr.Function => function.name == global.name.uniqueName
    case call: vpr.FuncApp => call.funcname == global.name.uniqueName
    case _ => false
  }

  /** The name of a global variable where `node` declares or uses it, as it is written there: a variable of another
    * package is used with a qualifier (`pkg.x`). A variable that the desugarer adds has no name in the source. */
  private def globalVariableName(node: vpr.Node, pnode: frontend.PNode, global: internal.GlobalVar): Option[String] = {
    val isDeclared = global.name.info match {
      case Source.Parser.Single(_: frontend.PVarDecl, _) => true
      case _ => false
    }
    val name = global.name.name
    val written = pnode match {
      case frontend.PDot(frontend.PNamedOperand(qualifier), id) if id.name == name => s"${qualifier.name}.$name"
      case _ => name
    }
    Option.when(encodesGlobalVariable(node, global) && isDeclared && name != "_")(written)
  }

  /** What a domain function of the encoding of ADTs (`AdtEncoding`) denotes in the source of `member`, with the
    * source names of the clause and fields involved. Each of these functions carries the internal node it is
    * generated for: the ADT definition (tag, default value and rank), a clause (constructor and clause tag) or a
    * field (destructor). A constructor that the file of `member` cannot name, because it does not import the ADT's
    * package, has no role: its applications keep their encoded form, which the JSON log leaves out. The domain
    * functions of the encodings of slices and arrays have roles as well ([[collectionFunctionRole]]). */
  def domainFunctionRole(function: vpr.DomainFunc, member: vpr.Member): Option[DomainFunctionRole] =
    collectionFunctionRole(function).orElse(adtFunctionRole(function, member))

  /** What the domain functions of the encodings of slices (`SlicesImpl`) and of arrays whose elements are in the
    * heap (`ArraysImpl`) denote, by domain and name: they are generated without a node of the source. */
  private val collectionFunctionRoles: Map[(String, String), DomainFunctionRole] = Map(
    (Names.sliceDomain, Names.sliceArrayFunc) -> DomainFunctionRole.SliceArray,
    (Names.sliceDomain, Names.sliceOffsetFunc) -> DomainFunctionRole.SliceOffset,
    (Names.sliceDomain, Names.sliceLengthFunc) -> DomainFunctionRole.Length,
    (Names.sliceDomain, Names.sliceCapacityFunc) -> DomainFunctionRole.Capacity,
    (Names.sharedArrayDomain, Names.sharedArrayLocFunc) -> DomainFunctionRole.ArrayElement,
    (Names.sharedArrayDomain, Names.sharedArrayLenFunc) -> DomainFunctionRole.Length)

  private def collectionFunctionRole(function: vpr.DomainFunc): Option[DomainFunctionRole] =
    if (Source.unapply(function).isDefined) None
    else collectionFunctionRoles.get((function.domainName, function.name))

  /** What a function that the encodings of slices (`SliceEncoding`, `SlicesImpl`) and of arrays (the embeddings of
    * `ExclusiveArrayComponentImpl` and `SharedArrayComponentImpl`) generate denotes ([[FunctionRole]]). They are
    * generated without a node of the source, and are recognized by their names. Most names end with the type that
    * the function is generated for, e.g. `ssliceFromSlice_Ref`, and the embeddings of arrays unbox an array value
    * (`unbox_Emb_3_Intint$$$$_E_$$$_Seq_Int`) or a pointer to an array whose elements are in the heap
    * (`unbox_Emb_3_Intint$$$_S_$$$_ShArray_Ref`): what they unbox to tells them apart. */
  def functionRole(function: vpr.Function): Option[FunctionRole] =
    if (Source.unapply(function).isDefined) None
    else {
      val name = function.name
      def isGeneratedBy(prefix: String): Boolean = name.startsWith(prefix + "_")
      if (name == Names.sliceAddFunc) Some(FunctionRole.Sum)
      else if (Seq(Names.sliceFromSlice, Names.fullSliceFromSlice, Names.sliceFromArray, Names.fullSliceFromArray)
          .exists(isGeneratedBy)) Some(FunctionRole.Slicing)
      else if (isGeneratedBy(Names.sliceToSequence)) Some(FunctionRole.SliceElements)
      else if (isGeneratedBy(Names.sliceDefaultFunc)) Some(FunctionRole.NilValue)
      else if (isGeneratedBy(s"${Names.embeddingUnboxFunc}_${Names.embeddingDomain}")) function.typ match {
        case array: vpr.DomainType if array.domainName == Names.sharedArrayDomain => Some(FunctionRole.PointedArray)
        case _: vpr.SeqType => Some(FunctionRole.ArrayElements)
        case _ => None
      }
      else None
    }

  private def adtFunctionRole(function: vpr.DomainFunc, member: vpr.Member): Option[DomainFunctionRole] =
    Source.unapply(function).flatMap { info =>
      val adt = function.domainName
      info.node match {
        case _: internal.AdtDefinition =>
          if (function.name == Names.tagAdtFunction(adt)) Some(DomainFunctionRole.Tag)
          else if (function.name == Names.dfltAdtValue(adt)) Some(DomainFunctionRole.Default)
          else if (function.name == Names.rankAdtFunction(adt)) Some(DomainFunctionRole.Rank)
          else None
        case clause: internal.AdtClause =>
          clauseName(clause).flatMap { name =>
            if (function.name == Names.constructorAdtName(adt, clause.name.name))
              constructorName(name, clause, member).map(DomainFunctionRole.Constructor(_, clause.args.map(fieldName)))
            else if (function.name == Names.adtClauseTagFunction(adt, clause.name.name))
              Some(DomainFunctionRole.ClauseTag(name))
            else None
          }
        case field: internal.Field if function.name == Names.destructorAdtName(adt, field.name) =>
          Some(DomainFunctionRole.Destructor(fieldName(field)))
        case _ => None
      }
    }

  /** For each file of a verified package, the files whose declarations it can name, with the qualifier it names
    * them by: none for the files of its own package and of packages it imports with `.`, the import's name for the
    * files of packages it imports by name. All paths are normalized. */
  private val namedFiles = TrieMap.empty[Path, Map[Path, Option[String]]]

  /** Records how each file of the package that `info` checked names the declarations of its own package and of
    * the packages it imports, so that constructors of ADTs are qualified as in that file. */
  def registerImports(info: TypeInfo): Unit = {
    val pkg = info.tree.originalRoot
    val ownFiles = files(pkg).map(_ -> Option.empty[String])
    pkg.programs.foreach { program =>
      val importedFiles = program.imports.flatMap { imported =>
        val qualifier = imported match {
          case frontend.PExplicitQualifiedImport(frontend.PIdnDef(name), _, _) => Some(Some(name))
          case _: frontend.PUnqualifiedImport => Some(None)
          case _ => None // a blank import (`_`) makes nothing accessible
        }
        for {
          q <- qualifier.toVector
          dependency <- info.dependentTypeInfo.get(RegularImport(imported.importPath)).toVector
          file <- files(dependency.getTypeInfo.tree.originalRoot)
        } yield file -> q
      }
      // If a file imports a package more than once, its first import decides how it names the package.
      file(pkg, program).foreach(path => namedFiles.update(path, (ownFiles ++ importedFiles).reverse.toMap))
    }
  }

  private def files(pkg: frontend.PPackage): Vector[Path] = pkg.programs.flatMap(file(pkg, _))

  private def file(pkg: frontend.PPackage, node: frontend.PNode): Option[Path] = {
    val positions = pkg.positions.positions
    for (start <- positions.getStart(node); finish <- positions.getFinish(node))
      yield pkg.positions.translate(start, finish).file.toAbsolutePath.normalize()
  }

  /** The name of the constructor of `clause` in the source of `member`, qualified as the file of `member` imports
    * the ADT's package, or None if it does not import it. Unqualified if no verified package has that file. */
  private def constructorName(name: String, clause: internal.AdtClause, member: vpr.Member): Option[String] = {
    val named = member.pos match {
      case position: vpr.AbstractSourcePosition => namedFiles.get(position.file.toAbsolutePath.normalize())
      case _ => None
    }
    val declaredIn = clause.info match {
      case Source.Parser.Single(_, origin) => Some(origin.pos.file.toAbsolutePath.normalize())
      case _ => None
    }
    (named, declaredIn) match {
      case (Some(files), Some(file)) => files.get(file).map(_.fold(name)(qualifier => s"$qualifier.$name"))
      case _ => Some(name)
    }
  }

  private def clauseName(clause: internal.AdtClause): Option[String] = clause.info match {
    case Source.Parser.Single(declaration: frontend.PAdtClause, _) => identifier(declaration.id)
    case _ => None
  }

  // Desugar's NameManager.field and NameManager.adtField append exactly one "A" to the source field name.
  private def fieldName(field: internal.Field): String = field.name.stripSuffix("A")

  private def memberProxy(node: vpr.Node, source: internal.Node): Option[internal.Proxy] = {
    // Encodings can attach the same source metadata to auxiliary expressions and
    // declarations. Only the corresponding member or invocation has its name.
    val proxy: Option[internal.Proxy] = (node, source) match {
      case (_: vpr.Method, member: internal.Function) => Some(member.name)
      case (_: vpr.Method, member: internal.Method) => Some(member.name)
      case (_: vpr.Function, member: internal.PureFunction) => Some(member.name)
      case (_: vpr.Function, member: internal.PureMethod) => Some(member.name)
      case (_: vpr.Predicate, member: internal.FPredicate) => Some(member.name)
      case (_: vpr.Predicate, member: internal.MPredicate) => Some(member.name)
      case (_: vpr.MethodCall, call: internal.FunctionCall) => Some(call.func)
      case (_: vpr.MethodCall, call: internal.MethodCall) => Some(call.meth)
      case (_: vpr.FuncApp, call: internal.PureFunctionCall) => Some(call.func)
      case (_: vpr.FuncApp, call: internal.PureMethodCall) => Some(call.meth)
      // Dynamic predicate families have generated names, but an individual
      // access still identifies the source predicate that was invoked.
      case (_: vpr.PredicateAccess | _: vpr.PredicateAccessPredicate, _) =>
        return predicateProxy(source)
      case _ => None
    }
    proxy.filter { p =>
      val encoded = p match {
        case member: internal.MemberProxy => member.uniqueName
        case _ => p.name
      }
      node match {
        case member: vpr.Member => member.name == encoded
        case call: vpr.MethodCall => call.methodName == encoded
        case call: vpr.FuncApp => call.funcname == encoded
        case _ => false
      }
    }
  }

  private def predicateProxy(node: internal.Node): Option[internal.PredicateProxy] = node match {
    case internal.Access(internal.Accessible.Predicate(access), _) => predicateProxy(access)
    case internal.Accessible.Predicate(access) => predicateProxy(access)
    case internal.FPredicateAccess(pred, _) => Some(pred)
    case internal.MPredicateAccess(_, pred, _) => Some(pred)
    case _ => None
  }

  private def memberName(proxy: internal.Proxy): Option[String] = proxy match {
    case method: internal.MethodProxy => Some(method.name).filterNot(_ == "_")
    case predicate: internal.MPredicateProxy => Some(predicate.name).filterNot(_ == "_")
    case _: internal.FunctionProxy | _: internal.FPredicateProxy => proxy.info match {
      case Source.Parser.Single(node, _) => node match {
        case declaration: frontend.PFunctionDecl => identifier(declaration.id)
        case declaration: frontend.PFPredicateDecl => identifier(declaration.id)
        case _ => identifier(node)
      }
      case _ => None
    }
    case _ => None
  }

  private def identifier(node: frontend.PNode): Option[String] = {
    val name = node match {
      case frontend.PIdnDef(name) => Some(name)
      case frontend.PIdnUse(name) => Some(name)
      case frontend.PIdnUnk(name) => Some(name)
      case frontend.PNamedParameter(id, _) => Some(id.name)
      case frontend.PNamedReceiver(id, _, _) => Some(id.name)
      case frontend.PBoundVariable(id, _) => Some(id.name)
      case frontend.PExplicitGhostParameter(actual) => identifier(actual)
      case _ => None
    }
    name.filterNot(_ == "_")
  }
}
