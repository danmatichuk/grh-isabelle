#!/bin/bash
# What the export needs besides the Lean project, compiled:
#   build/tools     the export tools of the checker (Leanabelle/lean, ConeModules and what it imports)
#   build/reproofs  the bridge (GRHBridge, GRHPort) and the re-proofs (reproofs/), on grh-compact
# Needs Lean (elan) on the PATH and grh-compact built:
#   cd grh-lean/grh-compact && lake exe cache get && lake build
# On Windows, run it in Git Bash.
set -e
set -e
REPO=$(cd "$(dirname "$0")/.." && pwd)
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*) SEP=';'; native() { cygpath -m "$1"; } ;;
  *) SEP=':'; native() { echo "$1"; } ;;
esac
TOOLS=$REPO/build/tools
RE=$REPO/build/reproofs
mkdir -p "$TOOLS" "$RE"

cd "$REPO/Leanabelle/lean"
for m in Dump Impl ImplRose Ops ImplGen Targets Modules ConeExport ConeModules; do
  echo "build/tools: $m"
  LEAN_PATH=$(native "$TOOLS") lean -o "$(native "$TOOLS/$m.olean")" $m.lean
done

cd "$REPO/grh-lean/grh-compact"
export RE_PATH=$(native "$RE") SRC_ROOT=$(native "$REPO/reproofs") SEP
for m in SplitTools BandLimitsSplit ComplexShellsSplit CrystallineCongruenceSplit \
    CrystallineFrobRelSplit FixedLinesSplit GaloisRepSplit KernelReductionSplit \
    LiftCharactersSplit NormalizationPullbackSplit TestEnvelopeSplit TestCoverSplit \
    GRHBridge GRHPort; do
  echo "build/reproofs: $m"
  OUT=$(native "$RE/$m.olean") SRC=$(native "$REPO/reproofs/$m.lean") \
    lake env sh -c 'LEAN_PATH="$LEAN_PATH$SEP$RE_PATH" lean --root="$SRC_ROOT" -o "$OUT" "$SRC"'
done
