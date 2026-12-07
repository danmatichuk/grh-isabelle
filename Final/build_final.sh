#!/bin/bash
# (Cygwin) the final theorem: GRH_Lean on the end of the chain with proofs (grh-lean/chain_p), in the
# second user home (the chain's heaps), with the pinned checker; then the audit at the end of GRH_Lean
cd /cygdrive/d/Code/grh-isabelle/Final
bash /cygdrive/d/isa_alt/isa.sh build -b -o threads=12 -o ML_system_64=true \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys -d /cygdrive/d/Code/grh-isabelle/Leanabelle \
  -d /cygdrive/d/Code/grh-lean/chain_p -d /cygdrive/d/Code/grh-isabelle -d . GRH_Lean > build_final.out 2>&1
echo "exit $?" >> build_final.out
