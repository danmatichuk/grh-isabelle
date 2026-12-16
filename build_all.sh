#!/bin/bash
# Build everything, from the Lean project to the final theorem: the steps of the README's Build
# section, in order, stopping at the first that fails.
#
#   bash build_all.sh [--skip-proofs] [--from STEP]
#
# Steps (--from starts at one, default lean):
#   lean    the Lean project: lake exe cache get, lake build (grh-lean/grh-compact)
#   tools   the export tools and the re-proofs: export/build_lean.sh (into build/)
#   init    the modules of Lean's Init: Leanabelle/lean/Export.lean (into Leanabelle/export/mod),
#           which session Lean_Init loads
#   export  the chain export: export/export8.sh (into export/mod8)
#   chain   the chain: chain_p/build_chain.sh
#   final   the final theorem: Final/mk_root.sh, Final/build_final.sh (the audits are at the end
#           of Final/build_final.out)
#
# --skip-proofs: check the chain without the proofs of the Lean theorems (the checker's option
# lean_skip_proofs). Definitions, structures and statements are checked; the theorems are taken
# by their statements on the word of the oracle lean_skip_proofs. Much faster than the check with
# proofs, but the result rests on that oracle: it is not the theorem the README describes. For
# this it changes two files of the worktree, which stay changed (git checkout -- chain_p/ROOT
# Final/GRH_Lean.thy undoes it):
#   - chain_p/ROOT: the sessions' option lean_skip_proofs = false becomes true;
#   - Final/GRH_Lean.thy: the oracle audit also allows CIC_Module.lean_skip_proofs.
# A build without --skip-proofs refuses to start while either change is there. The heaps go to
# build/heaps_skip (CIC_HEAPS, unless set), not over those of a build with proofs, whose
# sessions have the same names.
#
# Environment: as for the step scripts: AFP (the thys directory of the AFP, required), ISABELLE,
# USER_HOME, THREADS; MIN_COMMIT_MB for chain_p/build_chain.sh. On Windows, run this in Git Bash
# (the Lean steps run there) and set ISABELLE_BASH to the bash of the Cygwin that Isabelle runs
# in, e.g. C:/cygwin64/bin/bash.exe: the Isabelle steps run there. Give AFP, ISABELLE and
# CIC_HEAPS as Windows paths (C:/...) or Git Bash paths (/c/...); they are converted.
REPO=$(cd "$(dirname "$0")" && pwd)
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*) SEP=';'; native() { cygpath -m "$1"; } ;;
  *) SEP=':'; native() { echo "$1"; } ;;
esac

SKIP=0
FROM=lean
while [ $# -gt 0 ]; do
  case $1 in
    --skip-proofs) SKIP=1 ;;
    --from) FROM=$2; shift ;;
    *) echo "usage: bash build_all.sh [--skip-proofs] [--from lean|tools|init|export|chain|final]"; exit 2 ;;
  esac
  shift
done
STEPS="lean tools init export chain final"
case " $STEPS " in *" $FROM "*) ;; *) echo "no step $FROM (steps: $STEPS)"; exit 2 ;; esac

: "${AFP:?set AFP to the thys directory of the AFP}"

# the two changes of --skip-proofs
ROOT_FULL='lean_skip_proofs = false'
ROOT_SKIP='lean_skip_proofs = true'
AUDIT_FULL='\["Code_Generator.holds_by_evaluation"\]'
AUDIT_SKIP='["Code_Generator.holds_by_evaluation", "CIC_Module.lean_skip_proofs"]'
if [ $SKIP = 1 ]; then
  sed -i "s/$ROOT_FULL/$ROOT_SKIP/" "$REPO/chain_p/ROOT"
  grep -qF "$AUDIT_SKIP" "$REPO/Final/GRH_Lean.thy" ||
    sed -i "s/$AUDIT_FULL/$AUDIT_SKIP/" "$REPO/Final/GRH_Lean.thy"
  grep -qF "$AUDIT_SKIP" "$REPO/Final/GRH_Lean.thy" || { echo "could not change the audit of Final/GRH_Lean.thy"; exit 1; }
  export CIC_HEAPS=${CIC_HEAPS:-$(native "$REPO/build/heaps_skip")}
  mkdir -p "$REPO/build/heaps_skip"
  echo "without proofs (lean_skip_proofs): chain_p/ROOT and Final/GRH_Lean.thy changed; heaps in $CIC_HEAPS"
elif grep -qF "$ROOT_SKIP" "$REPO/chain_p/ROOT" || grep -qF "lean_skip_proofs\"]" "$REPO/Final/GRH_Lean.thy"; then
  echo "chain_p/ROOT or Final/GRH_Lean.thy still has the changes of --skip-proofs:"
  echo "  git checkout -- chain_p/ROOT Final/GRH_Lean.thy"
  exit 1
fi

# a script of the checkout in Isabelle's shell (ISABELLE_BASH), or here
isa() {
  if [ -n "$ISABELLE_BASH" ]; then
    "$ISABELLE_BASH" -lc '
      for v in AFP ISABELLE USER_HOME CIC_HEAPS; do
        eval "x=\${$v:-}"
        case "$x" in [A-Za-z]:*) export "$v=$(cygpath -u "$x")" ;; esac
      done
      cd "$(cygpath -u "$0")" && bash "$@"' "$(native "$REPO")" "$@"
  else
    (cd "$REPO" && bash "$@")
  fi
}

step() { echo; echo "== $1 ($(date '+%F %T'))"; }
fail() { echo "build_all: step $1 failed"; exit 1; }
on=0
for s in $STEPS; do
  [ $s = $FROM ] && on=1
  [ $on = 1 ] || continue
  step $s
  case $s in
    lean)
      (cd "$REPO/grh-lean/grh-compact" && lake exe cache get && lake build) || fail $s ;;
    tools)
      bash "$REPO/export/build_lean.sh" || fail $s ;;
    init)
      (cd "$REPO/Leanabelle/lean" && LEAN_PATH=$(native "$REPO/build/tools") lean Export.lean) || fail $s
      [ -f "$REPO/Leanabelle/export/mod/modules.txt" ] || fail $s ;;
    export)
      bash "$REPO/export/export8.sh" || fail $s
      [ -f "$REPO/export/mod8/modules.txt" ] || fail $s ;;
    chain)
      isa chain_p/build_chain.sh || fail $s ;;
    final)
      isa Final/mk_root.sh || fail $s
      isa Final/build_final.sh || fail $s ;;
  esac
done
echo
echo "build_all: done$([ $SKIP = 1 ] && echo ' (without proofs: the theorems of the chain rest on the oracle lean_skip_proofs)')"
