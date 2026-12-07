#!/bin/bash
# (Cygwin) session 51 (from GaloisTwist) at 4 threads, with poly's memory and free RAM sampled every
# 30 s to mem51.txt; then 52 and 53 at 12
cd /cygdrive/d/Code/grh-lean/chain_p
rm -f mem51.txt
( while true; do
    echo "$(date +%H:%M:%S) $(tasklist /V /FI 'IMAGENAME eq poly.exe' /FO CSV 2>/dev/null | tail -n +2 | awk -F'","' '{m=$5; gsub(/[^0-9]/,"",m); print m}' | sort -n -r | head -1) $(systeminfo 2>/dev/null | grep -i 'Available Physical' | sed 's/[^0-9]//g')" >> mem51.txt
    sleep 30
  done ) &
SP=$!
THREADS=4 bash run_loop.sh GRH_Chain_51; r=$?
kill $SP
[ $r = 0 ] || exit 1
bash run_loop.sh GRH_Chain_52 GRH_Chain_53
