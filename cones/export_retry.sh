#!/bin/bash
# (Git Bash) export the cones of a retry set (mk_retry.py <tag>): its 4 Lean files, side by side
#   bash export_retry.sh <tag>
tag=$1
cd /d/Code/grh-lean/grh-compact
export ELAN_HOME='D:\elan' PATH="/d/elan/bin:$PATH"
run() {
  timeout 14400 lake env sh -c "LEAN_PATH=\"\$LEAN_PATH;D:\\Code\\grh-lean\\cic-tools2\" lean --tstack=400000 ../cones/retry/$tag/lean/R$1.lean" > ../cones/retry/$tag/lean/R$1.log 2>&1
  echo "exit $?" >> ../cones/retry/$tag/lean/R$1.log
}
for b in 0 1 2 3; do run $b & done; wait
tail -n 2 ../cones/retry/$tag/lean/R*.log
echo "exported: $(ls ../cones/retry/$tag/sexp/*.target.sexp 2>/dev/null | wc -l) of $(wc -l < ../cones/retry/$tag/cones.tsv)"
