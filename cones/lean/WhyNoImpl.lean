import Lib.Cohomology.Etale.TestEnvelope
import ConeExport
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let I := `Envelope.SolutionName
  logInfo m!"isFamily: {← ImplGen.isFamily I}, isSumType: {← ImplGen.isSumType I}, isLinearRec: {← ImplGen.isLinearRec I}"
  try
    ImplGen.implFamily I
    logInfo "implFamily: done"
  catch e => logInfo m!"implFamily: {e.toMessageData}"
