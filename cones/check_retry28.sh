#!/bin/bash
while [ -e /cygdrive/d/Code/grh-lean/cones/retry/s/busy.lock ]; do sleep 20; done   # another check of this set is running
# (Cygwin) check the cones of a retry set: one session per module, side checks one at a time
#   bash check_retry.sh <tag> <seconds per declaration> <sessions at once> [debug: 1] [sessions...]
# without sessions: all of the set. With debug, the hooks write to retry/<tag>/debug.
tag=$1; secs=$2; jobs=$3; dbg=$4; shift 4
R=/cygdrive/d/Code/grh-lean/cones/retry/$tag
opt=""
if [ "$dbg" = "1" ]; then mkdir -p $R/debug; opt="-o lean_debug_dir=$R/debug"; fi
if [ $# -eq 0 ]; then sel="-D $R/isa"; else sel="-d $R/isa $*"; fi
/cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j $jobs -o threads=12 -o ML_system_64=true \
  -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=28 -o lean_side_decl_seconds=$secs $opt \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC \
  $sel > $R/check.out 2>&1
echo "exit $?" >> $R/check.out
