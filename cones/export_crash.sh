#!/bin/bash
# (Git Bash) export the cones of the two declarations that crashed the process, side by side
cd /d/Code/grh-lean/grh-compact
export ELAN_HOME='D:\elan' PATH="/d/elan/bin:$PATH"
run() {
  timeout 7200 lake env sh -c "LEAN_PATH=\"\$LEAN_PATH;D:\\Code\\grh-lean\\cic-tools2\" lean --tstack=400000 ../cones/lean/Crash$1.lean" > ../cones/lean/Crash$1.log 2>&1
  echo "exit $?" >> ../cones/lean/Crash$1.log
}
run 25 & run 86 & wait
tail -2 ../cones/lean/Crash25.log ../cones/lean/Crash86.log
ls -la ../cones/sexp | grep -i "PointsPi\|GridParameters"
