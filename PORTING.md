# Porting conventions (Lean `grh-compact` → Isabelle/HOL)

Source: `D:\Code\grh-lean\grh-compact\src` (Lean 4 + Mathlib). Target: this repository, session `GRH`
(see `ROOT`). Current phase: **formal statements only**. Every proof is `sorry`.

## Layout
- The directory tree mirrors the Lean one: `src/New/Endgame/PrimeError.lean` → `New/Endgame/Prime_Error.thy`.
- Theory names are Lean file names in `Snake_Case` with capitals. They must be unique in the whole
  session: prefix generic names with the folder (`Selmer_Basic`, not `Basic`).
- Each theory starts with a comment naming the Lean file it ports.
- Imports inside the session use relative paths (`"../Endgame/Prime_Error"`); library imports are
  session-qualified (`"HOL-Library.Log_Nat"`).
- `ROOT` already lists every `New/<Folder>` and `Lib/<Folder>` directory (one level deep; keep theories
  flat inside those folders, no deeper subfolders). Do not edit `ROOT`.
- For each folder you own, write an aggregator theory `<Folder>_All.thy` in it (e.g.
  `New/Selmer/Selmer_All.thy`) that imports all theories of that folder, so the build can reach them.

## Names
- Lean `camelCase` → `snake_case`: `primeError` → `prime_error`, `IsPolar` → `is_polar`,
  `Data.remainder` → `remainder` inside locale `grh_data`. Keep Greek letters and subscripts
  (`N\<^sub>0`, `M\<omega>`). Each definition and lemma gets a `text` comment that names its Lean original
  and carries over the Lean docstring's mathematical content.
- Keep every Lean declaration (def, lemma, theorem, structure, instance with mathematical content), in
  the Lean order, one Isabelle counterpart each. Do not drop hypotheses; do not strengthen or weaken.

## What already exists (read these first)
- `GRH_Statements.thy` (re-exports `Statement/Statement_Defs.thy` of session `GRH_Statement`, see
  `BRIDGE.md`): `dirichlet_character n \<chi>` (covers modulus 1, unlike the AFP's `dcharacter`),
  `dirichlet_characters n`, the top-level statements. Characters are functions `nat \<Rightarrow> complex`
  (AFP `Dirichlet_L`), the modulus is always an explicit argument. L-functions: `Dirichlet_L n \<chi> s`,
  `zeta s` (both are 0 at the pole, by AFP convention).
- `Lib/General/Quad_Twist.thy`: `chiK`, `quad_twist`, `entire_L`, `log_deriv`, `chowla_selberg_const`.
- `Lib/Analytic/Polar.thy`: `is_polar`.
- `New/Endgame/Prime_Error.thy`, `New/Endgame/One_Sided_Criterion.thy`.
- `New/Data/Parameters.thy`: locale `grh_parameters` (Lean `Parameters`), `tower_deg`, `N\<^sub>1`, `M\<omega>`.
- `New/Data/Admissible_Data.thy`: locale `grh_data` (Lean `Data P`). Lean lemmas of the form
  `{P} {D : Data P} : …` become `lemma (in grh_data) …`.
- `New/New_Main.thy`, `GRH.thy`: the top of the proof.

## Locale constants shadow variable names
Inside `context grh_data` (and `grh_parameters`) the short names `n m r s k t a b f g h w x c d`,
`N\<^sub>0`, `N\<^sub>1`, `thick`, `tops`, … are constants of the locale. A Lean bound variable called `n` must get
another name there (`e`, `j`, `n'`): `definition foo n = …` or a free `n` in a lemma silently refers to
`Data.n` and fails with a type clash (or, worse, typechecks with the wrong meaning). Likewise `\<sqinter>`,
`\<squnion>`, `\<otimes>`, `\<oplus>`, `\<one>`, `\<zero>` are HOL-Algebra structure syntax once HOL-Algebra is imported: write
`inf`, `sup` etc. for the lattice operations.

## Translating Mathlib
- `ℝ`/`ℂ` → `real`/`complex`; `x ^ (y:ℝ)` → `x powr y`; `Real.log` → `ln`; `⌊y⌋₊` → `nat ⌊y⌋`;
  `∀ᶠ x in atTop` → `\<forall>\<^sub>F x in at_top`; `𝓝[≠] a` → `at a`; `𝓝[>] a` → `at_right a`;
  `∫ v in S, f v` → `LINT v:S|lborel. f v`; `Measurable` → `\<in> borel_measurable borel`;
  `AnalyticOnNhd ℂ f S` → `f analytic_on S`; `Meromorphic f` → `f meromorphic_on UNIV`;
  `Nat.Coprime` → `coprime`; `a ≡ b [MOD n]` and equality in `ZMod n` → `[a = b] (mod n)`;
  `φ` → `totient`; `Λ` → `mangoldt`; `legendreSym d n` → `Legendre n d`.
- Check junk values: Lean and Isabelle totalise differently (division by zero, `Nat.log`, integrals of
  non-integrable functions, values at poles). Make the Isabelle statement mean the same thing, and add
  hypotheses only where the Lean statement has them implicitly (type classes like `[NeZero M]`,
  `[Fact p.Prime]` become explicit assumptions).
- Dependent types, structures and type classes → locales, records, sets with predicates, or explicit
  carrier sets (HOL-Algebra style), whichever keeps the statement readable.
- Search the Isabelle distribution and the AFP (`C:\Users\user\Documents\Code\afp\thys`) before
  defining a standard notion. If it is in an AFP entry that the base session lacks, say so in your
  report instead of importing it silently when the import is heavy.

## Notions with no Isabelle counterpart
There is no Isabelle library for the arithmetic of general number fields (rings of integers, ideal
class groups, places, discriminants, adeles) or for Galois representations. There ARE partial building
blocks; check them before declaring a placeholder:
- HOL-Algebra: `Finite_Extensions`, `Algebraic_Closure`, `Generated_Fields`, `Ideal`, `QuotRing`,
  `UnivPoly`, `Sylow`, `Galois_Connection` (carrier-set style rings, fields, field extensions).
- HOL / HOL-Computational_Algebra: `algebraic`, `algebraic_int`, polynomials, `Legendre`.
- AFP: `Algebraic_Numbers`, `Gaussian_Integers`, `Valuation` (valuations on fields),
  `Padic_Ints`, `Padic_Field`, `Computational_pAdics`, `Finite_Fields`, `Perfect_Fields`,
  `Minkowskis_Theorem`, `LLL_Basis_Reduction`, `Jordan_Normal_Form` (matrices), `Topological_Groups`,
  `Lie_Groups`, `Modular_Forms`, `Elliptic_Functions`, `Grothendieck_Schemes`, `Fourier`,
  `Hilbert_Space_Tensor_Product`, `Riesz_Representation`.
Most are not in the base session `GRH_Base`: name the entry in your notes rather than importing a heavy
one silently. Rules:
1. If the notion can be defined concretely in HOL with moderate effort, define it properly.
2. Otherwise declare it as a **placeholder**: `typedecl` / `consts` (never `axiomatization` with
   assumptions, never a made-up definition that only looks right), in a section headed
   `section \<open>Placeholders\<close>` of your theory or in a `<Folder>_Prereqs.thy`, each with a comment giving the
   Lean/Mathlib name, its Lean type, and one line of meaning. Statements may then mention it.
3. If the notion belongs to a Lean file that another agent is porting (see the assignment in your
   brief), still declare a local placeholder with the **same snake_case name the owner would use**
   and mark it `(* DUPLICATE-OF: <Lean file> *)`, so a later pass can unify them.
4. List every placeholder in `notes/<your-component>.md`, with what would be needed to define it.

## Checking
- Use the running PIDE session `grh` (base `GRH_Base`); do not start or stop sessions.
- Every theory you write must check without errors (sorries are expected). Check each file with
  `get_state` as you go; do not leave a failed theory behind. If a statement cannot be made to
  typecheck, leave it in a `(* TODO … *)` comment with the Lean text and the reason.
- Do not edit theories owned by others. If you need a change there, note it in your report.
- When unsure what a Lean term elaborates to, use the Lean MCP (`lean_hover_info`, `lean_goal`,
  `lean_file_outline`) on the file in `D:\Code\grh-lean\grh-compact\src`.
- Do not commit.

## Report
End with: files written, counts of declarations ported / left as TODO, placeholders introduced, and
any statement whose faithfulness you are unsure about (with the reason).
