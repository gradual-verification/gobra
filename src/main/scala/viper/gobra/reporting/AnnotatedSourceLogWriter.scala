// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.gobra.reporting

import java.nio.file.{Files, Path}
import viper.gobra.util.OutputUtil
import viper.silicon.logger.MemberSymbExLogger
import viper.silver.ast.{AbstractSourcePosition, Method}
import viper.silver.reporter.ExecutionTraceReport

/** Writes, beside each input file, a copy that is annotated with the symbolic-execution logs of the methods that the
  * file declares (see `MemberSymbExLogger.annotateSource`). The logs of several reports are accumulated, because
  * the tasks of a chopped verification report their methods separately. */
class AnnotatedSourceLogWriter(inputs: Vector[Path]) {
  /** For each input file, the logs of the methods that it declares, by the names of the methods. */
  private var logs: Map[Path, Map[String, MemberSymbExLogger]] =
    inputs.map(path => path.toAbsolutePath.normalize() -> Map.empty[String, MemberSymbExLogger]).toMap

  def write(trace: ExecutionTraceReport): Unit = synchronized {
    trace.memberTraces.foreach {
      case log: MemberSymbExLogger =>
        log.member match {
          // A method without a body has no statements: it is declared for the callers in the same task, and its
          // log must not replace the one of the task that verifies its body.
          case method: Method if method.body.nonEmpty =>
            method.pos match {
              case position: AbstractSourcePosition =>
                val input = position.file.toAbsolutePath.normalize()
                logs.get(input).foreach(methods => logs += input -> (methods + (method.name -> log)))
              case _ =>
            }
          case _ =>
        }
      case _ =>
    }
    logs.foreach { case (input, methods) =>
      // Each log only adds comments to the ends of lines, so the logs can be applied one after the other.
      val annotated = methods.toVector.sortBy(_._1).foldLeft(Files.readString(input)) {
        case (source, (_, log)) => log.annotateSource(source)
      }
      Files.writeString(AnnotatedSourceLogWriter.outputFile(input), annotated)
    }
  }
}

object AnnotatedSourceLogWriter {
  /** The extension that is added to the name of an input file to name its annotated copy. */
  val extension: String = "annotated"

  def outputFile(input: Path): Path = OutputUtil.postfixFile(input, extension)
}
