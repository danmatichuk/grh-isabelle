# GRH in Isabelle/HOL, from the Lean proof

The goal: an Isabelle/HOL theorem that states the Riemann hypothesis and GRH for Dirichlet
L-functions with the AFP's `zeta` and `Dirichlet_L` (no reference to Lean), proved by checking
the Lean 4 proof (`grh-lean`) with the verified Lean kernel checker of `Leanabelle` and carrying
the checked statement over to HOL. The final theorem is to rest only on

- the axioms of HOL and the axiom of `ZFC_in_HOL` (AFP),
- the checker's axioms about its universes (`CIC_Sets`: `U`, closed under function spaces and
  dependent pairs; `CIC_W`: closed under W-types),
- the oracle of the code generator (the checker runs as generated code).

`Final/Axiom_Audit.thy` checks this at the end of the final session.

## Layout

| Path | What | Tracked |
|---|---|---|
| `Leanabelle/` | submodule: the checker (sessions `CIC_Base`, `CIC_Model`, `CIC_Port`, `Lean_Init`), the Lean export tools (`lean/`), the chain generator (`tools/make_chain.py`) | submodule |
| `grh-lean/` | submodule: the Lean proof (`grh-compact`), unchanged | submodule (not yet added, see below) |
| `Statement/`, `Base/`, `ROOT` | the statements in HOL and their derivations from one core statement; the HOL side of the bridge (`BRIDGE.md`) | yes |
| `lean/Bridge/GRHBridge.lean` | Lean: the elementary form of the core statement, proved from `New.grh`; this is the theorem that is ported | yes |
| `reproofs/` | Lean: proofs of the library that the checker cannot check as they are, proved again in smaller pieces with the same statements | yes |
| `export/replacements.txt`, `export/ConeMods6.lean` | the export: which proofs are replaced by which re-proofs; the driver (`#port_cone_modules`) | yes |
| `export/mod*/` | the exported modules (15 GB) | no |
| `chain/known_fail.txt`, `known_slow.txt`, `special.txt`, `run_chain.sh`, `status.py` | configuration of the chain of sessions over the exported modules, and the run script | yes |
| `chain/part*/`, `chain/ROOT`, logs | the generated sessions and the logs of the runs | no |
| `plans6/` | the records of the runs: what each module certified, what failed, plans | no |
| `cones/` | scripts to check single declarations in a cone of their own (`mk_retry.py`, `mk_split.py`, ...) | scripts only |
| `Final/` | the final session `GRH_Lean` (`ROOT.in`, `mk_root.sh`, `GRH_Lean.thy`) and the audit | yes |
| `New/`, `Lib/`, `GRH.thy`, `GRH_Statements.thy`, `PORTING.md`, `notes/` | an earlier attempt: a by-hand port of the statements, proofs sorried; not part of the route above | yes |

The directories `chain`, `export`, `plans6`, `cones`, `reproofs` refer to each other by relative
paths, as they did when they were inside the checkout of `grh-lean`.

## Sessions

```
HOL -> CIC_Base -> CIC_Model -> CIC_Port -> Lean_Init -> GRH_Chain_1 -> ... -> GRH_Chain_n -> GRH_Lean
                                                        (chain/ROOT, generated)             (Final/ROOT, generated)
GRH_Base -> GRH_Statement      (ROOT; loaded into GRH_Lean from sources)
```

## State (2026-12-07)

- The final theorem checks: `Final/GRH_Lean` builds on the chain with proofs (`chain_p`, last
  session `GRH_Chain_53`, every module checked, no failures recorded). Its theorems
  (`riemann_hypothesis`, `zeta_eq_zero_Re`, `dirichlet_L_nonvanishing` and the
  Dirichlet L-function statements of `src/Main.lean`) rest on the oracle
  `Code_Generator.holds_by_evaluation` alone, and on no axioms beyond Pure, HOL (`Nat`, `Set`,
  `Hilbert_Choice`), ZFC_in_HOL and the CIC model's universes (`CIC_Sets`, `CIC_W`): the two audits
  at the end of `GRH_Lean` check both, and fail on anything else.
- Build: the chain in the second Isabelle user home (`D:\isa_alt`), see `chain_p/README.md`; then
  `CHAIN_DIR=/d/Code/grh-lean/chain_p bash Final/mk_root.sh` and `Final/build_final.sh`.
- Not migrated yet: the working data (the exports `export/mod8`, the records `plans_p`, the chain's
  heaps and logs, `cones`) and the compiled tools are still in the old checkout `D:\Code\grh-lean`,
  and the scripts here still name that directory; `chain_p`, `cones`, `reproofs` and `export` here
  are copies of their working versions there. The move: move the checkout to `grh-lean/` here and
  add it as a submodule, move the working directories up to here, replace the absolute paths.
