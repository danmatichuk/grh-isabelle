#!/bin/bash
# (Cygwin) check split cones with the STABLE checker (grh-isabelle/Leanabelle): 300 s per declaration,
# heap guard 16 GB (a chain run may be going on alongside)
R=/cygdrive/d/Code/grh-lean/cones/retry/s
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=8 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=16 -o lean_side_decl_seconds=300 \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/d/Code/grh-isabelle/Leanabelle \
  -d $R/isa "$@" > $R/check.out 2>&1
echo "exit $?" >> $R/check.out
