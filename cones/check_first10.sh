#!/bin/bash
cd /cygdrive/d/Code/grh-lean/cones
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 2 -o threads=12 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=10 -o lean_debug_dir=/cygdrive/d/Code/grh-lean/cones/debug \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC \
  -d isa Cone_000 Cone_001 Cone_002 Cone_003 Cone_004 Cone_005 Cone_006 Cone_007 Cone_008 Cone_009 > check.out 2>&1
echo "exit $?" >> check.out
