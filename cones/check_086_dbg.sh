#!/bin/bash
# (Cygwin) the GridParameters cone with the debug hooks and a short limit, for a snapshot
cd /cygdrive/d/Code/grh-lean/cones
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=24 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=24 -o lean_side_decl_seconds=45 \
  -o lean_debug_dir=/cygdrive/d/Code/grh-lean/cones/debug_built \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC \
  -d isa Cone_086 > check_086_dbg.out 2>&1
echo "exit $?" >> check_086_dbg.out
