#!/bin/bash
# (Cygwin) a run of the chain WITH PROOFS in the chain (no side checks, no fast-forward), with the
# pinned checker (grh-isabelle/Leanabelle) in the second Isabelle home; a survey: a declaration
# without a result in time is left out and logged (LEAN_TIMEOUT_FAILS=0 at generation)
#   bash run.sh <last session>
cd /cygdrive/d/Code/grh-lean/chain_p
bash /cygdrive/d/isa_alt/isa.sh build -b -o threads=12 -o ML_system_64=true \
  -d /cygdrive/c/Users/user/Documents/Code/afp/thys -d /cygdrive/d/Code/grh-isabelle/Leanabelle -d . $1 > build.out 2>&1
echo "exit $?" >> build.out
