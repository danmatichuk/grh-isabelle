#!/bin/bash
# Export the cones of re-proof files (reproofs/<File>.lean) and check them with the checker of
# ../Leanabelle (check_stable.sh): 300 s per declaration, heap guard 16 GB.
#   bash run_split.sh File1 File2 ...
# Needs Lean (elan) on the PATH, grh-compact built and ../build/tools, ../build/reproofs
# (../export/build_lean.sh). The check runs here if Isabelle does (ISABELLE, AFP as for
# check_stable.sh); on Windows, run this in Git Bash and the check in Isabelle's Cygwin, as printed.
cd "$(dirname "$0")"
REPO=$(cd .. && pwd)
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*) SEP=';'; native() { cygpath -m "$1"; } ;;
  *) SEP=':'; native() { echo "$1"; } ;;
esac
export LEAN_EXTRA="$SEP$(native "$REPO/build/tools")$SEP$(native "$REPO/build/reproofs")"
python -I mk_split.py "$@" | tail -1
sess=""
for f in "$@"; do
  rm -f retry/s/sexp/$f.*
  export CONE=$(native "$REPO/cones/retry/s/lean/${f}Cone.lean")
  (cd ../grh-lean/grh-compact && timeout 3600 lake env sh -c 'LEAN_PATH="$LEAN_PATH$LEAN_EXTRA" lean --tstack=400000 "$CONE"') > retry/s/lean/${f}Cone.log 2>&1
  echo "$f export exit $?: $(wc -l < retry/s/lean/$f.names 2>/dev/null) names; $(grep -c 'error' retry/s/lean/${f}Cone.log) errors"
  sess="$sess S_$f"
done
if "${ISABELLE:-isabelle}" version >/dev/null 2>&1; then
  # watchdog: the whole check is cut after 2 hours
  timeout 7200 bash check_stable.sh $sess
else
  echo "now check them where Isabelle runs:  bash cones/check_stable.sh$sess"
fi
