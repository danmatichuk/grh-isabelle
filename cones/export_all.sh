#!/bin/bash
# (Git Bash) export the cones: the 8 Lean files, 4 at a time; each writes <module>.base.sexp and
# <module>.target.sexp into sexp/ for every module in it, and logs to lean/ConesN.log
cd /d/Code/grh-lean/grh-compact
export ELAN_HOME='D:\elan' PATH="/d/elan/bin:$PATH"
run() {
  timeout 36000 lake env sh -c "LEAN_PATH=\"\$LEAN_PATH;D:\\Code\\grh-lean\\cic-tools2\" lean --tstack=400000 ../cones/lean/Cones$1.lean" > ../cones/lean/Cones$1.log 2>&1
  echo "exit $?" >> ../cones/lean/Cones$1.log
}
for b in 0 1 2 3; do run $b & done; wait
for b in 4 5 6 7; do run $b & done; wait
echo "exported: $(ls ../cones/sexp/*.target.sexp 2>/dev/null | wc -l) of $(wc -l < ../cones/cones.tsv)"
