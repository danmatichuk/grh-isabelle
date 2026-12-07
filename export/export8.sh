#!/bin/bash
# (Git Bash) the chain export with the replaced proofs; roots: the five theorems of Main.lean, the
# bridge theorem restated for the port and every theorem of GRHPort (the wrappers' facts): export/mod8
cd /d/Code/grh-lean/grh-compact
export ELAN_HOME='D:\elan' PATH="/d/elan/bin:$PATH"
OL='D:\Code\grh-lean\reproofs_olean'
mods="BandLimitsSplit ComplexShellsSplit FixedLinesSplit KernelReductionSplit LiftCharactersSplit NormalizationPullbackSplit TestEnvelopeSplit TestCoverSplit CrystallineCongruenceSplit GaloisRepSplit CrystallineFrobRelSplit GRHBridge GRHPort $EXTRA_MODS"
{
  echo "import Main"
  for m in $mods; do echo "import $m"; done
  echo "import ConeModules"
  cat <<'EOF'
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
EOF
} > ../export/ConeMods8.lean
timeout 14400 lake env sh -c "LEAN_PATH=\"\$LEAN_PATH;D:\\Code\\grh-lean\\cic-tools3;$OL\" lean --tstack=400000 ../export/ConeMods8.lean" > ../export/ConeMods8.log 2>&1
echo "export exit $?"
tail -n 4 ../export/ConeMods8.log | cut -c1-300
ls ../export/mod8 2>/dev/null | wc -l
tail -n 3 ../export/mod8/modules.txt
