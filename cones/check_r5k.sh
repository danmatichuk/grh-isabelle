#!/bin/bash
# (Cygwin) the round-5 re-proof cones with the STABLE checker: 300 s per declaration, heap guard 16 GB,
# debug reports in retry/s/debug_r5k
R=/cygdrive/d/Code/grh-lean/cones/retry/s
rm -rf "${R:?}/debug_r5k"; mkdir -p "$R/debug_r5k"
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=8 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=12 -o lean_side_decl_seconds=1200 \
  -o lean_debug_dir=$R/debug_r5k \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/d/Code/grh-isabelle/Leanabelle \
  -d $R/isa S_CrystallineFrobRelSplit > $R/check_r5k.out 2>&1
echo "exit $?" >> $R/check_r5k.out
