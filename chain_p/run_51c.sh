#!/bin/bash
# (Cygwin) 51c (GaloisWeight, 1 thread by its ROOT options), then 51 at 4 threads, then 52 and 53 at 12
cd /cygdrive/d/Code/grh-lean/chain_p
bash run_loop.sh GRH_Chain_51c || exit 1
THREADS=4 bash run_loop.sh GRH_Chain_51 || exit 1
bash run_loop.sh GRH_Chain_52 GRH_Chain_53
