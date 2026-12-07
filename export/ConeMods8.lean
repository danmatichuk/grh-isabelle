import Main
import BandLimitsSplit
import ComplexShellsSplit
import FixedLinesSplit
import KernelReductionSplit
import LiftCharactersSplit
import NormalizationPullbackSplit
import TestEnvelopeSplit
import TestCoverSplit
import CrystallineCongruenceSplit
import GaloisRepSplit
import CrystallineFrobRelSplit
import GRHBridge
import GRHPort
import ConeModules
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some gi := env.getModuleIdx? `GRHPort | throwError "no module GRHPort"
  -- every theorem of the module GRHPort (the facts about the wrappers, the restated bridge theorem)
  let port := env.constants.map₁.toList.filterMap fun (n, ci) =>
    match ci with
    | .thmInfo _ => if env.getModuleIdxFor? n == some gi && !n.isInternal then some n else none
    | _ => none
  let roots := [`riemannHypothesis, `riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re,
    `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive] ++ port
  IO.println s!"{port.length} roots from GRHPort"
  let txt := "#port_cone_modules \"D:/Code/grh-lean/export/mod8\" replacing \"D:/Code/grh-lean/export/replacements.txt\" " ++
    String.intercalate " " (roots.map fun n => "\"" ++ toString n ++ "\"")
  match Parser.runParserCategory env `command txt with
  | .ok stx => elabCommand stx
  | .error e => throwError e
