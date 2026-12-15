#!/bin/bash
# Check the cones of re-proof files (written by run_split.sh) with the checker of ../Leanabelle:
# 300 s per declaration, heap guard 16 GB (a chain run may be going on alongside).
#   bash check_stable.sh S_File1 S_File2 ...
# Environment: AFP (the thys directory of the AFP, required), ISABELLE (default: isabelle).
# On Windows, run it in Isabelle's Cygwin.
cd "$(dirname "$0")"
ISABELLE=${ISABELLE:-isabelle}
: "${AFP:?set AFP to the thys directory of the AFP}"
R=retry/s
heaps=$("$ISABELLE" getenv -b ISABELLE_HEAPS)
for s in "$@"; do
  f=${s#S_}
  rm -f $R/isa/$s/*.ok $R/isa/$s/*.fail $R/isa/$s/cone.*.log
  rm -f "$heaps"/*/log/$s.*      # so that the session runs again
done
"$ISABELLE" build -j 1 -o threads=8 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=16 -o lean_side_decl_seconds=300 \
  -d "$AFP/ZFC_in_HOL" -d ../Leanabelle -d $R/isa "$@" > $R/check.out 2>&1
echo "exit $?" >> $R/check.out
tail -3 $R/check.out
for s in "$@"; do
  f=${s#S_}
  d=$R/isa/$s
  echo "== $f: ok $(( $(grep -c . $d/$f.target.ok 2>/dev/null) - 1 )) of $(wc -l < $R/lean/$f.names); fail: $(tail -n +2 $d/$f.target.fail 2>/dev/null | sed 's/.*\.//' | tr '\n' ' ')"
  grep "no result\|rejected" $d/cone.$s.log | cut -c1-200
done
