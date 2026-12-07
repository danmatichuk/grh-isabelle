#!/bin/bash
# (Cygwin) check the cones of the two crashing declarations, one at a time, heap guard on, debugging on
cd /cygdrive/d/Code/grh-lean/cones
mkdir -p debug_crash
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=24 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=10 -o lean_debug_dir=/cygdrive/d/Code/grh-lean/cones/debug_crash \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC \
  -d isa Cone_086 Cone_025 > check_crash.out 2>&1
echo "exit $?" >> check_crash.out
