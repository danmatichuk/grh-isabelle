#!/bin/bash
# (Cygwin) the round-5 re-proof cones with the STABLE checker: 300 s per declaration, heap guard 16 GB,
# debug reports in retry/s/debug_r5
R=/cygdrive/d/Code/grh-lean/cones/retry/s
rm -rf "${R:?}/debug_r5"; mkdir -p "$R/debug_r5"
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=8 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=16 -o lean_side_decl_seconds=300 \
  -o lean_debug_dir=$R/debug_r5 \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/d/Code/grh-isabelle/Leanabelle \
  -d $R/isa S_GaloisRepSplit S_CrystallineFrobRelSplit > $R/check_r5.out 2>&1
echo "exit $?" >> $R/check_r5.out
