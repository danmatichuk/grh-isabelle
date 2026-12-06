#!/bin/bash
# Final/ROOT from Final/ROOT.in: on the last session of the chain as chain/ROOT has it.
cd "$(dirname "$0")"
last=$(grep '^session ' ../chain/ROOT | tail -n 1 | awk '{print $2}')
[ -n "$last" ] || { echo "no sessions in ../chain/ROOT"; exit 1; }
sed "s/@CHAIN@/$last/" ROOT.in > ROOT
echo "Final/ROOT: GRH_Lean on $last"
