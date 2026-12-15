#!/bin/bash
# Build the chain with proofs, with the settings each session needed in the run that completed it
# (7 Dec 2026). What the ROOT and the session theories hold is not repeated here; this script adds
# what they cannot hold:
#   - the checker: ../Leanabelle, whose isabelle-component must be registered in the Isabelle user
#     home (isabelle components -u <this checkout>/Leanabelle/isabelle-component);
#   - the ML heap cap: on the machine of that run, --maxheap 30G in ML_OPTIONS and ML_OPTIONS64 of
#     the user home's etc/settings; checked here (a warning if there is none), not changed;
#   - ML_system_64=true (64-bit Poly/ML);
#   - the threads of each session (below); a session whose ROOT entry sets threads uses that;
#   - one session per build, in the order of the ROOT, stopping at the first failure;
#   - on Windows, enough free commit before each session (a poly with a 30G cap needs up to about
#     32 GB; "Run out of store" with RAM free means the commit limit was reached, e.g. by stray
#     lean.exe processes).
#
# Environment: AFP (the thys directory of the AFP, required), ISABELLE (default: isabelle),
# USER_HOME (Isabelle's: another user home, e.g. one with its own heaps and heap cap),
# THREADS (default 12), MIN_COMMIT_MB (default 34000). On Windows, run it in Isabelle's Cygwin.
#
#   bash build_chain.sh                 every session of the ROOT, in order (built ones are skipped
#                                        by Isabelle as up to date)
#   bash build_chain.sh FIRST [LAST]    from session FIRST to LAST
#
# Reads export/mod8 and plans_p at the top of the checkout. Log: build_chain.out (a line per
# session), loop/<session>.out (the build's output).
cd "$(dirname "$0")"
ISABELLE=${ISABELLE:-isabelle}
: "${AFP:?set AFP to the thys directory of the AFP}"
MIN_COMMIT_MB=${MIN_COMMIT_MB:-34000}
DEFAULT_THREADS=${THREADS:-12}

# threads per session where the default was too many: at 12 the heavy modules of these sessions
# ran side by side and thrashed at the heap cap, or ran out of store
threads_of() {
  case $1 in
    GRH_Chain_48) echo 4 ;;           # GridParameters: proofs by evaluation; 68 min thrashing at 12
    GRH_Chain_51a|GRH_Chain_51b|GRH_Chain_51d|GRH_Chain_51f|GRH_Chain_51) echo 4 ;;
    GRH_Chain_52|GRH_Chain_53) echo 4 ;;
    GRH_Chain_50b|GRH_Chain_51c|GRH_Chain_51e|GRH_Chain_51g) echo 1 ;;   # also in their ROOT entries
    *) echo $DEFAULT_THREADS ;;
  esac
}

"$ISABELLE" options -g lean_skip_proofs >/dev/null 2>&1 || {
  echo "the checker's options are not declared: register its component with"
  echo "  $ISABELLE components -u $(cd .. && pwd)/Leanabelle/isabelle-component"; exit 1; }
"$ISABELLE" getenv -b ML_OPTIONS64 | grep -q -- "--maxheap" ||
  echo "warning: no --maxheap in ML_OPTIONS64 (the run of 7 Dec 2026 had 30G)"

sessions=$(grep '^session ' ROOT | awk '{print $2}')
if [ -n "$1" ]; then
  sessions=$(echo "$sessions" | awk -v a="$1" -v b="${2:-}" '$0==a{on=1} on{print} $0==b{exit}')
  [ -n "$sessions" ] || { echo "no session $1 in the ROOT"; exit 1; }
fi

commit_free() { systeminfo | grep -i 'Virtual Memory: Available' | sed 's/[^0-9]//g'; }

mkdir -p loop
for s in $sessions; do
  c=$(commit_free)
  if [ -n "$c" ] && [ "$c" -lt $MIN_COMMIT_MB ]; then
    echo "$s not started: $c MB of commit free, under $MIN_COMMIT_MB (stray lean.exe processes?)" | tee -a build_chain.out
    exit 1
  fi
  t=$(threads_of $s)
  "$ISABELLE" build -b -o threads=$t -o ML_system_64=true -d "$AFP" -d ../Leanabelle -d . \
    $s > loop/$s.out 2>&1
  r=$?
  echo "$s threads $t exit $r $(grep -a 'Finished\|FAILED' loop/$s.out | tail -1)" | tee -a build_chain.out
  [ $r = 0 ] || { echo "stopped at $s" | tee -a build_chain.out; exit 1; }
done
echo "all done" | tee -a build_chain.out
