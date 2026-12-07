#!/bin/bash
# (Cygwin) check every cone: one session per module, 2 at a time, side checks one at a time with
# the heap guard; a session that fails (a crash, the timeout) does not stop the others
cd /cygdrive/d/Code/grh-lean/cones
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 2 -o threads=12 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=10 -o lean_debug_dir=/cygdrive/d/Code/grh-lean/cones/debug \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC \
  -D isa > check.out 2>&1
echo "exit $?" >> check.out
