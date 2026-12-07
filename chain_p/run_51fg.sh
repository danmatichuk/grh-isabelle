#!/bin/bash
# (Cygwin) cap 30G (etc/settings); 51d and 51 at 4 threads, 51e at 1 (its ROOT options); then 52 and 53
# at 12. Free commit is logged after each session (a run of "Run out of store" with RAM free was the
# Windows commit limit).
cd /cygdrive/d/Code/grh-lean/chain_p
for s in GRH_Chain_51f GRH_Chain_51g GRH_Chain_51; do
  THREADS=4 bash run_loop.sh $s || exit 1
  echo "   commit free: $(systeminfo | grep -i 'Virtual Memory: Available' | sed 's/[^0-9]//g') MB" >> build_loop.out
done
bash run_loop.sh GRH_Chain_52 GRH_Chain_53
