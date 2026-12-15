# GRH in Isabelle/HOL, from the Lean proof

The goal: an Isabelle/HOL theorem that states the Riemann hypothesis and GRH for Dirichlet
L-functions with the AFP's `zeta` and `Dirichlet_L` (no reference to Lean), proved by checking
the Lean 4 proof (`grh-lean`) with the verified Lean kernel checker of `Leanabelle` and carrying
the checked statement over to HOL. The final theorem rests only on

- the axioms of HOL and the axiom of `ZFC_in_HOL` (AFP),
- the checker's axioms about its universes (`CIC_Sets`: `U`, closed under function spaces and
  dependent pairs; `CIC_W`: closed under W-types),
- the oracle of the code generator (the checker runs as generated code).

`Final/Axiom_Audit.thy` checks this at the end of the final session.

## Layout

| Path | What | Tracked |
|---|---|---|
| `Leanabelle/` | submodule: the checker (sessions `CIC_Base`, `CIC_Model`, `CIC_Port`, `Lean_Init`), the Lean export tools (`lean/`), the chain generator (`tools/make_chain.py`) | submodule |
| `grh-lean/` | submodule: the Lean proof (`grh-compact`), unchanged | submodule |
| `Statement/`, `ROOT` | session `GRH_Statement`: the statements in HOL, their derivations from one core statement, and the HOL side of the bridge ([BRIDGE.md](BRIDGE.md)); session `GRH_Base` (directory `Base/`, empty) is the library it builds on | yes |
| `reproofs/` | the Lean files that the export compiles on top of `grh-compact`: the bridge, `GRHBridge.lean` (the elementary form of the core statement, proved from `New.grh`) and `GRHPort.lean` (the same restated over monomorphic wrappers, which is what is ported); and proofs of the library that the checker cannot check as they are, proved again in smaller pieces with the same statements (`*Split.lean`, `SplitTools.lean`) | yes |
| `export/` | the export: `export8.sh` (it writes the driver `ConeMods8.lean` and runs it), `replacements.txt` (which proofs are replaced by which re-proofs) | yes |
| `export/mod*/` | the exported modules (15 GB) | no |
| `chain_p/` | the chain of sessions with proofs that the final session builds on: ROOT, the theory of each session, the build script ([chain_p/README.md](chain_p/README.md)) | yes |
| `cones/` | checking the declarations of a re-proof file in cones of their own, before a chain run (`run_split.sh`: `mk_split.py`, the export, `check_stable.sh`); `used.py`, `missing.py`: the constants a declaration of an export refers to, and those a cone lacks | scripts only |
| `tools/` | scripts for the chain and its exports ([tools/README.md](tools/README.md)) | yes |
| `Final/` | the final session `GRH_Lean`: `GRH_Lean.thy`, `Lean_Numbers.thy` (Lean's numbers as HOL types), `Axiom_Audit.thy`; `ROOT.in` and `mk_root.sh`, which write its ROOT; `build_final.sh` | yes |

The scripts refer to each other's directories by relative paths, as they did when they were
inside the checkout of `grh-lean`.

## Sessions

```
HOL -> CIC_Base -> CIC_Model -> CIC_Port -> Lean_Init -> GRH_Chain_1 -> ... -> GRH_Chain_53 -> GRH_Lean
                                                        (chain_p/ROOT)                       (Final/ROOT, generated)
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
  heaps and logs) and the compiled tools are still in the old checkout `D:\Code\grh-lean`, and the
  scripts here still name that directory; `chain_p`, `cones`, `reproofs` and `export` here are
  copies of their working versions there. The Lean proof itself is the submodule `grh-lean` (the
  same commit as that checkout). What remains: make the scripts work from this checkout, with the
  working data in it (untracked).
