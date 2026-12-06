#!/bin/bash
cd /cygdrive/d/Code/grh-lean/chain
I=/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle
$I build -o threads=24 -o ML_system_64=true -o lean_fast_forward=true -o lean_side_max=4 -o lean_heap_gb=24 -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC -d . GRH_Chain_10 > build35.out 2>&1
echo "exit $?" >> build35.out
# the logs of the sessions (one file each), in the order of the sessions
for f in $(ls -tr /cygdrive/c/Users/user/.isabelle/lean_grh_chain.*.log 2>/dev/null); do cat "$f"; done > lean_grh_chain.run35.log
