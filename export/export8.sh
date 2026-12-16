#!/bin/bash
# The chain export with the replaced proofs; roots: the five theorems of Main.lean, the bridge
# theorem restated for the port and every theorem of GRHPort (the wrappers' facts): export/mod8.
# Needs Lean (elan) on the PATH, grh-compact built, and build/tools, build/reproofs (build_lean.sh).
# On Windows, run it in Git Bash.
REPO=$(cd "$(dirname "$0")/.." && pwd)
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*) SEP=';'; native() { cygpath -m "$1"; } ;;
  *) SEP=':'; native() { echo "$1"; } ;;
esac
export LEAN_EXTRA="$SEP$(native "$REPO/build/tools")$SEP$(native "$REPO/build/reproofs")"
OUT=$(native "$REPO/export/mod8")
REPL=$(native "$REPO/export/replacements.txt")
DRIVER=$REPO/export/ConeMods8.lean
mkdir -p "$REPO/export/mod8"
cd "$REPO/grh-lean/grh-compact"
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
  let txt := "#port_cone_modules \"@OUT@\" replacing \"@REPL@\" " ++
    String.intercalate " " (roots.map fun n => "\"" ++ toString n ++ "\"")
  match Parser.runParserCategory env `command txt with
  | .ok stx => elabCommand stx
  | .error e => throwError e
EOF
} | sed -e "s|@OUT@|$OUT|" -e "s|@REPL@|$REPL|" > "$DRIVER"
export DRIVER_N=$(native "$DRIVER")
timeout 14400 lake env sh -c 'LEAN_PATH="$LEAN_PATH$LEAN_EXTRA" lean --tstack=400000 "$DRIVER_N"' > "$REPO/export/ConeMods8.log" 2>&1
r=$?
echo "export exit $r"
tail -n 4 "$REPO/export/ConeMods8.log" | cut -c1-300
ls "$REPO/export/mod8" 2>/dev/null | wc -l
tail -n 3 "$REPO/export/mod8/modules.txt"
exit $r
