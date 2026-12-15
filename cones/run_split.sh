#!/bin/bash
# (Git Bash) export the cones of re-proof files and check them: 600 s per declaration, guard 28 GB
#   bash run_split.sh File1 File2 ...   (checks with the pinned checker, check_stable.sh)
cd /d/Code/grh-lean/cones
python -I mk_split.py "$@" | tail -1
export ELAN_HOME='D:\elan' PATH="/d/elan/bin:$PATH"
sess=""
for f in "$@"; do
  rm -f retry/s/sexp/$f.* retry/s/isa/S_$f/*.ok retry/s/isa/S_$f/*.fail retry/s/isa/S_$f/cone.*.log
  rm -f /c/Users/user/.isabelle/heaps/*/log/S_$f.*
  (cd ../grh-compact && timeout 3600 lake env sh -c "LEAN_PATH=\"\$LEAN_PATH;D:\\Code\\grh-lean\\cic-tools3;D:\\Code\\grh-lean\\reproofs_olean\" lean --tstack=400000 ../cones/retry/s/lean/${f}Cone.lean" > ../cones/retry/s/lean/${f}Cone.log 2>&1)
  echo "$f export exit $?: $(wc -l < retry/s/lean/$f.names 2>/dev/null) names; $(grep -c 'error' retry/s/lean/${f}Cone.log) errors"
  sess="$sess S_$f"
done
# watchdog: the whole check is cut after 2 hours
MSYS_NO_PATHCONV=1 timeout 7200 /c/cygwin64/bin/bash -lc "bash /cygdrive/d/Code/grh-lean/cones/check_stable.sh $sess"
tail -3 retry/s/check.out
for f in "$@"; do
  d=retry/s/isa/S_$f
  echo "== $f: ok $(( $(grep -c . $d/$f.target.ok 2>/dev/null) - 1 )) of $(wc -l < retry/s/lean/$f.names); fail: $(tail -n +2 $d/$f.target.fail 2>/dev/null | sed 's/.*\.//' | tr '\n' ' ')"
  grep "no result\|rejected" $d/cone.S_$f.log | cut -c1-200
done
