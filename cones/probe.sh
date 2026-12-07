#!/bin/bash
# (Git Bash) one declaration (Split.chartC_mem) with the debug hooks and a short limit: bash probe.sh <seconds> <label>
cd /d/Code/grh-lean/cones
rm -f /c/Users/user/.isabelle/heaps/*/log/S_Probe.*; rm -rf retry/s/debug; cp retry/s/S_GaloisRepSplit.round4/*.target.* retry/s/isa/S_Probe/
MSYS_NO_PATHCONV=1 LEAN_MEASURE_SKIP=${3:-0} timeout 1500 /c/cygwin64/bin/bash -lc "bash /cygdrive/d/Code/grh-lean/cones/check_retry.sh s $1 1 1 S_Probe"
grep -v "^###" retry/s/check.out | cut -c1-200 | tail -4
f=retry/s/debug/Split.chartC_mem.timeout.txt
cp $f retry/s/probe_$2.txt 2>/dev/null
grep -E "done in|no result" retry/s/isa/S_Probe/cone.*.log | cut -c1-160
sed -n '/^where the time went/,/^requests computed/p' $f | cut -c1-110 | head -34
