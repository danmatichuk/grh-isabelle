#!/bin/bash
# Final/ROOT from Final/ROOT.in: on the last session of the chain as its ROOT has it; and
# Final/env/Lean_Env.thy, the one import of Lean_Numbers: it imports the last theory of the chain.
cd "$(dirname "$0")"
# the chain: CHAIN_DIR (relative to Final/ or absolute), by default ../chain_p
chain=${CHAIN_DIR:-../chain_p}
last=$(grep '^session ' $chain/ROOT | tail -n 1 | awk '{print $2}')
[ -n "$last" ] || { echo "no sessions in $chain/ROOT"; exit 1; }
# the last theory: the last word of chain/ROOT (which ends with the theories of its last session)
thy=$(grep -v '^[[:space:]]*$' $chain/ROOT | tail -n 1 | awk '{print $NF}')
[ -n "$thy" ] || { echo "no theory at the end of $chain/ROOT"; exit 1; }
sed "s/@CHAIN@/$last/" ROOT.in > ROOT
mkdir -p env
{
  echo "(* Written by Final/mk_root.sh. *)"
  echo "theory Lean_Env"
  echo "  imports $last.$thy"
  echo "begin"
  echo "text \\<open>The environment that the bridge works on: the end of the chain of Lean modules.\\<close>"
  echo "end"
} > env/Lean_Env.thy
echo "Final/ROOT: GRH_Lean on $last; Final/env/Lean_Env.thy imports $last.$thy"
