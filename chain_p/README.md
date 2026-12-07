# chain_p: the chain of Lean modules with proofs

A copy of the chain's configuration from the working directory `D:\Code\grh-lean\chain_p`, where it
runs (the theories load `../../export/mod8/*.sexp` relative to that directory, and the scripts name
it): the ROOT, the theory of each session, the known-slow list and the run scripts. The exports,
heaps, records (`plans_p`) and logs stay there.

It is built with proofs in the second Isabelle user home (`D:\isa_alt`, heap cap 30G in its
etc/settings) with the pinned checker in `../Leanabelle`. `GRH_Chain_53` is its last session,
which `Final/` builds on (`CHAIN_DIR=/d/Code/grh-lean/chain_p bash Final/mk_root.sh`).

Sessions split at modules that failed in a longer session, so that what passed keeps its heap:
50a / 50b / 50 (KernelReduction alone in 50b, 1 thread), 51a to 51g / 51 (GaloisWeight in 51c,
CrystallineCohomology in 51e and GaloisRep in 51g, each at 1 thread). Sessions 51, 52 and 53
certify sequentially (lean_certify_futures = 0): in futures mode their heavy certifications piled
up and ran out of store. `run_loop.sh` builds one session per build; the run_*.sh scripts are the
runs of 7 Dec 2026 in order.
