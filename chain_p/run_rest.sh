#!/bin/bash
# (Cygwin) session 48 at 4 threads (its GridParameters proofs by evaluation hold a lot at once), then the
# rest of the chain (loop_sessions.txt) at 12
cd /cygdrive/d/Code/grh-lean/chain_p
THREADS=4 bash run_loop.sh GRH_Chain_48 && grep -q "^GRH_Chain_48 exit 0" build_loop.out || exit 1
sed -i '$d' build_loop.out   # the loop's "all done" after the single session
bash run_loop.sh
