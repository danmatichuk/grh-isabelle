#!/bin/bash
# (Cygwin) the failing parts of the two split files, with the STABLE checker (grh-isabelle/Leanabelle)
# and the debug hooks: a report per declaration in retry/s/debug_noproof; 60 s each, heap guard 16 GB
R=/cygdrive/d/Code/grh-lean/cones/retry/s
rm -rf $R/debug_noproof; mkdir -p $R/debug_noproof
rm -f /cygdrive/c/Users/user/.isabelle/heaps/*/log/S_GaloisRepSplit.* /cygdrive/c/Users/user/.isabelle/heaps/*/log/S_CrystallineFrobRelSplit.*
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=8 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=18 -o lean_side_decl_seconds=180 \
   \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/d/Code/cic-noproof \
  -d $R/isa S_GaloisRepSplit S_CrystallineFrobRelSplit > $R/check_noproof.out 2>&1
echo "exit $?" >> $R/check_noproof.out
