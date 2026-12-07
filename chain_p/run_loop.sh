#!/bin/bash
# (Cygwin) the chain with proofs, one session per build (each in a fresh process tree), from the
# given sessions on; stops at the first failure. Log: build_loop.out (one line per session) and
# loop/<session>.out
cd /cygdrive/d/Code/grh-lean/chain_p
mkdir -p loop
[ $# -gt 0 ] || set -- $(cat loop_sessions.txt)
for s in "$@"; do
  bash /cygdrive/d/isa_alt/isa.sh build -b -o threads=${THREADS:-12} -o ML_system_64=true \
    -d /cygdrive/c/Users/user/Documents/Code/afp/thys -d /cygdrive/d/Code/grh-isabelle/Leanabelle -d . $s > loop/$s.out 2>&1
  r=$?
  echo "$s exit $r $(grep -a 'Finished\|FAILED' loop/$s.out | tail -1)" >> build_loop.out
  [ $r = 0 ] || { echo "stopped at $s" >> build_loop.out; exit 1; }
done
echo "all done" >> build_loop.out
