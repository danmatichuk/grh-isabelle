#!/bin/bash
# (Cygwin) 51d at 4 threads, 51e (CrystallineCohomology, 1 thread by its ROOT options), 51 at 4,
# then 52 and 53 at 12
cd /cygdrive/d/Code/grh-lean/chain_p
THREADS=4 bash run_loop.sh GRH_Chain_51d GRH_Chain_51e GRH_Chain_51 || exit 1
bash run_loop.sh GRH_Chain_52 GRH_Chain_53
