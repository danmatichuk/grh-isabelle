# GRH in Isabelle/HOL, from the Lean proof

> **Note on AI use.** Nearly all of the code and documentation in this repository, including
> the proofs, was written by AI (Claude Code), working under human direction. For an overview
> of the trust base, see [What has to be trusted](#what-has-to-be-trusted) below.

This repository proves the Riemann hypothesis, and the generalized Riemann hypothesis for
Dirichlet L-functions, as theorems of Isabelle/HOL. It does so by checking an existing Lean 4
proof ([grh-lean](https://github.com/lsernau/grh-lean)) with a Lean kernel checker that is
defined in HOL and proved sound there
([Leanabelle](https://github.com/danmatichuk/Leanabelle)), and carrying the checked result over
to HOL.

The theorems are stated with the AFP's Riemann zeta function (`Zeta_Function`) and Dirichlet
L-functions (`Dirichlet_L`), and mention nothing of Lean. Unfolded, from `Final/GRH_Lean.thy`:

```isabelle
theorem GRH_unfolded:
  "zeta s = 0 ⟹ (∄n::nat. s = -2 * (of_nat n + 1)) ⟹ s ≠ 1 ⟹ Re s = 1 / 2"
  "dirichlet_character n χ ⟹ 1 / 2 < Re s ⟹ χ ≠ principal_dchar n ∨ s ≠ 1 ⟹
     Dirichlet_L n χ s ≠ 0"
  "dirichlet_character n χ ⟹ 0 < Re s ⟹ Re s < 1 ⟹ Dirichlet_L n χ s = 0 ⟹ Re s = 1 / 2"
  "primitive_dirichlet_character n χ ⟹ 0 < Re s ⟹ Re s < 1 ⟹ Dirichlet_L n χ s = 0 ⟹
     Re s = 1 / 2"
```

`dirichlet_character` and `primitive_dirichlet_character` (`Statement/Statement_Defs.thy`) are
the AFP's `dcharacter` and `primitive_dchar`, extended to modulus 1 as in Mathlib; the same file
compares every convention of the Lean statements with the AFP's.

## Approach

```
Lean: New.grh  (L(s, χ) ≠ 0 for Re s > 1/2, Mathlib's notions)
  │  1. restated elementarily                       reproofs/GRHBridge.lean, GRHPort.lean
  ▼
Lean: Port.GRHBridge.nonvanishingElementary
  │  2. exported with its whole proof cone          export/
  │  3. checked, module by module, by the checker   chain_p/  (62 sessions)
  ▼
HOL: the theorem, over the model's ℝ and ℂ          Final/Lean_Numbers.thy
  │  4. transferred to HOL's real and complex       Statement/Bridge_*.thy, Ordered_Field_Iso.thy
  ▼
HOL: Dirichlet_L n χ s ≠ 0 for Re s > 1/2          Final/GRH_Lean.thy
  │  5. the classical derivations                   Statement/Statement_Derivations.thy
  ▼
HOL: RH, and GRH for Dirichlet L-functions
```

1. **An elementary statement.** Mathlib's statement involves `MulChar (ZMod N) ℂ`,
   `hurwitzZeta`, `cpow` and Mathlib's topology, none of which has a counterpart that the
   checker could carry over. `GRHBridge.lean` proves, from the Lean proof's main theorem, an
   equivalent form over plain functions: any `F` that is the sum of the Dirichlet series of a
   character `χ` for `Re s > 1` and is complex-differentiable (written out with epsilons) does
   not vanish for `Re s > 1/2`. `GRHPort.lean` restates it over monomorphic wrappers of the
   operations of `ℕ`, `ℝ`, `ℂ` (no type classes, no universe parameters), with the facts about
   them that HOL will need: that `ℝ` is a complete Archimedean ordered field and `ℂ` a field
   with real and imaginary parts. [BRIDGE.md](BRIDGE.md) has the details.
2. **Export.** The Lean environment is exported with proofs: the cone of the five theorems of
   `Main.lean` and of `GRHPort`: about 5,200 modules of Lean's libraries beyond `Init`, Batteries,
   Mathlib and the project. Twelve proofs that the checker cannot check as they are were proved
   again in smaller pieces, with the same statements, and the export takes those instead
   (`reproofs/`, `export/replacements.txt`); the checker checks the replacements like any other
   proof.
3. **Checking.** The checker of Leanabelle checks the export as a chain of 62 Isabelle sessions,
   every proof included. It is defined in HOL and proved sound against a set-theoretic model of
   Lean's type theory (in `ZFC_in_HOL`), and it runs as code generated from its HOL definition.
   The result is a HOL theorem that the model of the checked environment is valid.
4. **Back to HOL.** In that model, Lean's `ℝ` and `ℂ` are sets, which become HOL types
   (`lreal`, `lcomplex`). The checked theorems about the wrappers make them a complete
   Archimedean ordered field and a field over it, so they are isomorphic to HOL's `real` and
   `complex`; the elementary statement transfers along the isomorphism. On `complex` it gives
   the non-vanishing of the AFP's `Dirichlet_L`, by the identity theorem for holomorphic
   functions.
5. **The statements.** RH and the zeros of Dirichlet L-functions on the critical line follow
   from the non-vanishing by the functional equation, proved in HOL from the AFP.

## What has to be trusted

The final session ends with an audit of what the theorems rest on (`Final/Axiom_Audit.thy`, a
short ML program). It fails the build if any theory has an axiom other than those listed below,
or if a theorem's proof uses any oracle other than the code generator's; skipped or trusted Lean
proofs would show as oracles. What remains to be trusted:

- **Isabelle**: its kernel, and the axioms of Pure and HOL.
- **`ZFC_in_HOL`** (AFP): its axiom, the type of sets.
- **The universes of the model**: two axioms of Leanabelle (`CIC_Sets`: a hierarchy of
  universes closed under dependent function spaces and dependent pairs; W-types need no axiom of
  their own). They say that there are inaccessible cardinals, which is the strength of Lean's own
  type theory.
- **The code generator and Poly/ML**: the checker runs as generated ML code, and its results enter
  the logic through the oracle `Code_Generator.holds_by_evaluation`.
- **The statement**: that the definitions in `Statement/Statement_Defs.thy` and the AFP's `zeta`
  and `Dirichlet_L` mean what they are meant to.

Not trusted, because everything they produce is checked or proved in HOL: Lean, its kernel and
Mathlib; the Lean proof; the export tools; the re-proofs; the generator of the chain and its
plans (which only choose what to load, and a module without one is loaded whole); the bridge from
the checked theorem to the HOL statement.

## Layout

| Path | What | Tracked |
|---|---|---|
| `Leanabelle/` | submodule: the checker (sessions `CIC_Base`, `CIC_Model`, `CIC_Port`, `Lean_Init`), the Lean export tools (`lean/`), the chain generator (`tools/make_chain.py`) | submodule |
| `grh-lean/` | submodule: the Lean proof (`grh-compact`), unchanged | submodule |
| `Statement/`, `ROOT` | session `GRH_Statement`: the statements in HOL, their derivations from one core statement, and the HOL side of the bridge ([BRIDGE.md](BRIDGE.md)); session `GRH_Base` (directory `Base/`, empty) is the library it builds on | yes |
| `reproofs/` | the Lean files that the export compiles on top of `grh-compact`: the bridge, `GRHBridge.lean` (the elementary form of the core statement, proved from `New.grh`) and `GRHPort.lean` (the same restated over monomorphic wrappers, which is what is ported); and proofs of the library that the checker cannot check as they are, proved again in smaller pieces with the same statements (`*Split.lean`, `SplitTools.lean`) | yes |
| `export/` | the export: `build_lean.sh` (compiles the export tools and the re-proofs into `build/`), `export8.sh` (writes the driver `ConeMods8.lean` and runs it), `replacements.txt` (which proofs are replaced by which re-proofs) | yes |
| `export/mod8/`, `build/`, `plans_p/` | working data: the exported modules (about 3 GB), the compiled tools and re-proofs, the chain's records of what each module certified and what failed (written by every run; read only with the option `lean_fast_forward`, an oracle the final audit rejects) | no |
| `chain_p/` | the chain of sessions with proofs that the final session builds on: ROOT, the theory of each session, the build script ([chain_p/README.md](chain_p/README.md)) | yes |
| `cones/` | checking the declarations of a re-proof file in cones of their own, before a chain run (`run_split.sh`: `mk_split.py`, the export, `check_stable.sh`); `used.py`, `missing.py`: the constants a declaration of an export refers to, and those a cone lacks | scripts only |
| `tools/` | scripts for the chain and its exports ([tools/README.md](tools/README.md)) | yes |
| `Final/` | the final session `GRH_Lean`: `GRH_Lean.thy`, `Lean_Numbers.thy` (Lean's numbers as HOL types), `Axiom_Audit.thy`; `ROOT.in` and `mk_root.sh`, which write its ROOT; `build_final.sh` | yes |

The scripts find everything by paths relative to the checkout; what is outside it comes from the
environment (see Build).

## Sessions

```
HOL -> CIC_Base -> CIC_Model -> CIC_Port -> Lean_Init -> GRH_Chain_1 -> ... -> GRH_Chain_53 -> GRH_Lean
                                                        (chain_p/ROOT)                       (Final/ROOT, generated)
GRH_Base -> GRH_Statement      (ROOT; loaded into GRH_Lean from sources)
```

## State (2026-12-07)

The final session `GRH_Lean` builds on the chain with proofs (`chain_p`, every module checked, no
failures recorded), and both audits at its end pass.

## Build

Needs: Isabelle with the AFP (for `ZFC_in_HOL`, `Dirichlet_L`, `Zeta_Function`, `Gauss_Sums`), Lean
through elan, and the submodules (`git submodule update --init`). The scripts read:

- `AFP`: the `thys` directory of the AFP (required by the Isabelle builds);
- `ISABELLE`: the `isabelle` executable (default: `isabelle` on the `PATH`);
- `USER_HOME`: Isabelle's, to build in a user home of its own (its heaps, its heap cap);
- `THREADS`: threads per build (default 12).

The checker's options come from its component, registered once in the Isabelle user home:
`isabelle components -u <checkout>/Leanabelle/isabelle-component`.

On Windows, run the Lean steps in Git Bash and the Isabelle steps in Isabelle's Cygwin.

1. The Lean project: `cd grh-lean/grh-compact && lake exe cache get && lake build`.
2. The tools and re-proofs: `bash export/build_lean.sh` (into `build/`).
3. The modules of Lean's `Init`, which session `Lean_Init` loads: in `Leanabelle/lean`,
   `LEAN_PATH=../../build/tools lean Export.lean` (into `Leanabelle/export/mod/`).
4. The export: `bash export/export8.sh` (into `export/mod8/`).
5. The chain: `bash chain_p/build_chain.sh` (see [chain_p/README.md](chain_p/README.md): it needs a heap
   cap of 50G, `--maxheap 50G` in `ML_OPTIONS` and `ML_OPTIONS64` of the Isabelle user home's
   `etc/settings`, and fewer threads for some sessions; on Windows, about 56 GB of free commit).
6. The final session: `bash Final/mk_root.sh`, then `bash Final/build_final.sh` (output in
   `Final/build_final.out`; the audits are at its end).

`bash build_all.sh` runs these steps in order, stopping at the first that fails; `--from STEP`
starts at one (`lean`, `tools`, `init`, `export`, `chain`, `final`). On Windows, run it in Git
Bash with `ISABELLE_BASH` set to the bash of Isabelle's Cygwin (e.g. `C:/cygwin64/bin/bash.exe`),
where it runs the Isabelle steps.

`bash build_all.sh --skip-proofs` checks the chain without the proofs of the Lean theorems: the
definitions and statements are checked, the theorems are taken on the word of the checker's oracle
`lean_skip_proofs`. It is much faster, but the result rests on that oracle, and is not the theorem
described above. To build it, the script changes `chain_p/ROOT` (the sessions' option
`lean_skip_proofs`) and the oracle audit of `Final/GRH_Lean.thy` (which then allows that oracle) in
the worktree, and leaves them changed; a build with proofs refuses to start until they are undone
(`git checkout -- chain_p/ROOT Final/GRH_Lean.thy`). Its heaps go to `build/heaps_skip`.

## License

BSD 3-Clause ([LICENSE](LICENSE)), except as listed in [NOTICE](NOTICE). The files in `reproofs/`, which re-prove theorems of grh-lean, are under the Apache License,
Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)), as grh-lean is.
