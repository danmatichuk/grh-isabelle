#!/bin/bash
# (Git Bash) the cones of the 10 modules earliest in the chain: export, then check
cd /d/Code/grh-lean/grh-compact
export ELAN_HOME='D:\elan' PATH="/d/elan/bin:$PATH"
timeout 20000 lake env sh -c 'LEAN_PATH="$LEAN_PATH;D:\Code\grh-lean\cic-tools2" lean --tstack=400000 ../cones/lean/ConesFirst10.lean' > ../cones/lean/ConesFirst10.log 2>&1
echo "exit $?" >> ../cones/lean/ConesFirst10.log
/c/cygwin64/bin/bash -lc "bash /cygdrive/d/Code/grh-lean/cones/check_first10.sh"
cd /d/Code/grh-lean/cones && python -I collect.py
