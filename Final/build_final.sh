#!/bin/bash
# The final theorem: GRH_Lean on the end of the chain with proofs (../chain_p), with the checker of
# ../Leanabelle; then the audit at the end of GRH_Lean. First write Final/ROOT (mk_root.sh), and
# build with the user home that has the chain's heaps (USER_HOME, as for ../chain_p/build_chain.sh).
# Environment: AFP (the thys directory of the AFP, required), ISABELLE (default: isabelle),
# THREADS (default 12). On Windows, run it in Isabelle's Cygwin. Output: build_final.out.
cd "$(dirname "$0")"
ISABELLE=${ISABELLE:-isabelle}
: "${AFP:?set AFP to the thys directory of the AFP}"
[ -f ROOT ] || { echo "no Final/ROOT: run mk_root.sh first"; exit 1; }
"$ISABELLE" build -b -o threads=${THREADS:-12} -o ML_system_64=true \
  -d "$AFP" -d ../Leanabelle -d ../chain_p -d .. -d . GRH_Lean > build_final.out 2>&1
r=$?
echo "exit $r" >> build_final.out
tail -n 3 build_final.out
exit $r
