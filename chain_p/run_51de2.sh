#!/bin/bash
# (Cygwin) within the commit that is left (about 21 GB): heap cap 20G (etc/settings); 51d and 51 at
# 2 threads, 51e at 1 (its ROOT options); then 52 and 53 at 4
cd /cygdrive/d/Code/grh-lean/chain_p
THREADS=2 bash run_loop.sh GRH_Chain_51d GRH_Chain_51e GRH_Chain_51 || exit 1
THREADS=4 bash run_loop.sh GRH_Chain_52 GRH_Chain_53
