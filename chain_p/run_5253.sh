#!/bin/bash
# (Cygwin) sessions 52 and 53 with sequential certification (lean_certify_futures = 0), 4 threads
cd /cygdrive/d/Code/grh-lean/chain_p
for s in GRH_Chain_52 GRH_Chain_53; do
  THREADS=4 bash run_loop.sh $s || exit 1
  echo "   commit free: $(systeminfo | grep -i 'Virtual Memory: Available' | sed 's/[^0-9]//g') MB" >> build_loop.out
done
