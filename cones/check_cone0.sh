#!/bin/bash
cd /cygdrive/d/Code/grh-lean/cones
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=24 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=10 -o lean_debug_dir=/cygdrive/d/Code/grh-lean/cones/debug \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC \
  -d isa Cone_000 > check0.out 2>&1
echo "exit $?" >> check0.out
