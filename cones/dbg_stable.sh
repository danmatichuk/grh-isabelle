#!/bin/bash
# (Cygwin) the failing parts of the two split files, with the STABLE checker (grh-isabelle/Leanabelle)
# and the debug hooks: a report per declaration in retry/s/debug_stable; 60 s each, heap guard 16 GB
R=/cygdrive/d/Code/grh-lean/cones/retry/s
rm -rf $R/debug_stable; mkdir -p $R/debug_stable
rm -f /cygdrive/c/Users/user/.isabelle/heaps/*/log/S_GaloisRepSplit.* /cygdrive/c/Users/user/.isabelle/heaps/*/log/S_CrystallineFrobRelSplit.*
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=8 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=16 -o lean_side_decl_seconds=60 \
  -o lean_debug_dir=$R/debug_stable \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/d/Code/grh-isabelle/Leanabelle \
  -d $R/isa S_GaloisRepSplit S_CrystallineFrobRelSplit > $R/check_dbg.out 2>&1
echo "exit $?" >> $R/check_dbg.out
