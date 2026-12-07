#!/bin/bash
# (Cygwin) Cone_000 under each setting of the two experiment flags, without the debug hooks
cd /cygdrive/d/Code/grh-lean/cones
T=isa/Cone_000/Cone_000.thy
for cfg in "false false" "true false" "false true" "true true"; do
  set -- $cfg
  sed -i "s/^ML .*Lean_Debug.*$/ML \\\\<open>Lean_Debug.skip_irrel := $1; Lean_Debug.same_head := $2\\\\<close>/" $T
  rm -f isa/Cone_000/*.ok isa/Cone_000/*.fail
  /cygdrive/c/Users/user/Documents/Code/isabelle/bin/isabelle build -j 1 -o threads=24 -o ML_system_64=true \
    -o lean_fast_forward=true -o lean_side_max=1 -o lean_heap_gb=10 \
    -d /cygdrive/c/Users/user/Documents/Code/afp/thys/ZFC_in_HOL -d /cygdrive/c/Users/user/Documents/Code/CIC \
    -d isa Cone_000 > check0.out 2>&1
  echo "exit $?" >> check0.out
  { echo "=== skip_irrel=$1 same_head=$2"; grep -v hugo check0.out | tail -3; grep "on the side\|does not check" isa/Cone_000/cone.Cone_000.log; echo "ok: $(tail -n +2 isa/Cone_000/*.ok 2>/dev/null | tr '\n' ' ')"; } >> ab.out
done
