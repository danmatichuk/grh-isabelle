#!/bin/bash
# (Cygwin) session 51 at 4 threads (its heaviest batches, run side by side at 12, thrash under the
# heap cap), then 52 and 53 at 12
cd /cygdrive/d/Code/grh-lean/chain_p
THREADS=4 bash run_loop.sh GRH_Chain_51 || exit 1
bash run_loop.sh GRH_Chain_52 GRH_Chain_53
