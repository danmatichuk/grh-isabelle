# chain_p: the chain of Lean modules with proofs

The configuration of the chain: the ROOT, the theory of each session, the known-slow list and the
build script. The theories load the exported modules from `../export/mod8` and keep the records of
each module in `../plans_p`, both relative to their session directories; the heaps and logs are in
the Isabelle user home. `GRH_Chain_53` is the last session, which `../Final` builds on.

It was built with proofs in an Isabelle user home of its own (heap cap 30G in its etc/settings),
with the checker of `../Leanabelle`, on 7 Dec 2026. Since Leanabelle models W-types without the
axiom U_W, it needs a heap cap of 50G: in the run of 16 Dec 2026 `GRH_Chain_48` ran out of store at
30G, and its heap peaked at the 50G cap; the sessions took 10–20% longer.

Sessions split at modules that failed in a longer session, so that what passed keeps its heap:
50a / 50b / 50 (KernelReduction alone in 50b, 1 thread), 51a to 51g / 51 (GaloisWeight in 51c,
CrystallineCohomology in 51e and GaloisRep in 51g, each at 1 thread). Sessions 51, 52 and 53
certify sequentially (lean_certify_futures = 0): in futures mode their heavy certifications piled
up and ran out of store.

To build it: `bash build_chain.sh` (in Isabelle's Cygwin on Windows; the environment it reads is in
its header and in the top README). It holds what the ROOT and the theories cannot: the checker's
component (checked), the heap cap (a warning if it is under 50G), 64-bit Poly/ML, the threads of each
session (4 for 48, 51a, 51b, 51d, 51f, 51, 52 and 53; 1 for 50b, 51c, 51e, 51g; 12 for the rest),
one session per build in the ROOT's order, and a check of the free Windows commit before each
session.
