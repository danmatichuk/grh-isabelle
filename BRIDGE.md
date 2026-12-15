# From the Lean proof to the Isabelle statement: the bridge

## 1. Overview

Session `GRH_Statement` (directory `Statement/`, on `GRH_Base`) states the Riemann hypothesis and
GRH for Dirichlet L-functions with the AFP's `zeta` and `Dirichlet_L` only, and derives them from
one core statement: non-vanishing of all Dirichlet L-functions in `Re s > 1/2`. It has no sorry;
the core statement itself is proved in session `GRH_Lean` (`Final/GRH_Lean.thy`) from the Lean
proof, as checked by the CIC checker.

| Theory | Content |
|---|---|
| `Statement_Defs` | characters of every modulus (`dirichlet_character`, `primitive_dirichlet_character`), `Dirichlet_L_1`, the four statements of `src/Statements.lean`, the conventions compared with Mathlib |
| `L_Zero_Symmetry` | reduction of a character to the primitive one that induces it (Euler factors); `Gamma(s)^-1 L(1-s, chi) = c * L(s, conj chi)` for primitive `chi` (Hurwitz functional equation and separable Gauss sums); zeros in the strip reflect to zeros |
| `Statement_Derivations` | non-vanishing in `Re s > 1/2`  <->  zeros on the line  <->  zeros on the line for primitive characters; zeros on the line  ->  RH |
| `Bridge_Uniqueness` | uniqueness of `hurwitz_zeta`, `zeta`, `Dirichlet_L` among holomorphic functions with the right Dirichlet series; series and holomorphy of `Dirichlet_L` for every modulus |
| `Ordered_Field_Iso` | a complete (for sequences) Archimedean ordered field is isomorphic to `real`, uniquely (`complete_archimedean_field_iso`, `ordered_ring_hom_eq_cut_real`); a field with real and imaginary parts in it is isomorphic to `complex` (locale `complex_structure`, `complex_iso`) |
| `Bridge_Elementary` | the vocabulary of the Lean bridge statement, defined for any field with `re`, `im` (`nsq`, `psum`, `elem_sums`, `elem_differentiable_at`, `elem_character`, `non_principal`, `elem_power`, `nonvanishing_elementary`); on `complex` these are HOL's notions; `nonvanishing_if_elementary`: the elementary statement on `complex` gives the core statement |
| `Bridge_Port` | locale `lean_numbers`: exactly what the port must provide about the types for Lean's `ℝ`, `ℂ`; inside it, transfer of the elementary statement to `complex` and `nonvanishing_if_ported`: the ported statement gives the core statement. HOL's own `real`/`complex` interpret the locale (consistency check) |

On the Lean side, `reproofs/GRHBridge.lean` (compiled against `grh-compact`) states and proves `GRHBridge.nonvanishingElementary` from
`LFunction_ne_zero_of_half_lt_re` (that is, `New.grh`), on the axioms `propext`,
`Classical.choice`, `Quot.sound` only.

The route:

```
GRHBridge.nonvanishingElementary            (Lean, proved from New.grh)
  -- restated over monomorphic wrappers (reproofs/GRHPort.lean)
  -- exported with its proof cone, checked by the CIC checker (chain_p, GRH_Chain_1..53)
  -- ported to HOL over the types lreal, lcomplex (Final/Lean_Numbers.thy)
  -->  nonvanishing_elementary L_cre L_cim          (Final/GRH_Lean.thy: ported)
  -- lean_numbers.nonvanishing_if_ported  (transfer through Ordered_Field_Iso)
  -->  nonvanishing_elementary Re Im
  -- nonvanishing_if_elementary  (Bridge_Uniqueness: identity theorem, AFP)
  -->  dirichlet_L_nonvanishing_right_of_half       (Final/GRH_Lean.thy)
  -->  the five theorems                              (Statement_Derivations)
```

## 2. Conventions checked (Mathlib vs AFP)

| Point | Mathlib | AFP / here | Effect |
|---|---|---|---|
| Characters | `DirichletCharacter ℂ N = MulChar (ZMod N) ℂ`, used on `ℕ` as `χ (k : ZMod N)` | `dcharacter n χ` on `nat => complex`, `n > 1` | same functions for `N > 1` |
| Modulus 1 | allowed; the one character is `1`, which is `λk. 1` on `ℕ` (even at 0) | `dcharacter` excludes it; `dirichlet_character 1 χ <-> χ = principal_dchar 1 = (λ_. 1)` | covered |
| `χ = 1` | the unit of the character group: 1 on units, 0 elsewhere | `principal_dchar N` | same |
| Primitive | `conductor χ = N`, conductor = least `d ∣ N` that `χ` factors through | `primitive_dchar`: no induced modulus `d < N`; for `N = 1` the trivial character, by definition | same moduli; mod 1 primitive in both |
| L-function | `N^(-s) Σ_{j : ZMod N} χ j ζ(j/N, s)` | `N powr -s * Σ_{k=1..N} χ k * hurwitz_zeta (k/N) s` (`s ≠ 1`) | same analytic continuation |
| At `s = 1` | `riemannZeta 1 = (γ - log 4π)/2`; `LFunction 1 1` junk | `zeta 1 = 0`, `Dirichlet_L N χ0 1 = 0` | every statement excludes `s = 1` exactly where Lean does |
| Non-principal at `s = 1` | true value (differentiable there) | `eval_fds (fds χ) 1`, the true value, holomorphic on ℂ | matters in non-vanishing; agrees |
| Trivial zeros | `¬∃ n : ℕ, s = -2 * (n + 1)` | the same | |
| `NeZero N` | instance | `N > 0` (part of `dirichlet_character`) | |

## 3. The statement that is ported

Porting `DirichletLNonvanishingRightOfHalf` literally would need HOL counterparts of
`MulChar (ZMod N) ℂ` (a family of types depending on `N`, which a HOL type cannot be), `ZMod`,
`UnitAddCircle`, `hurwitzZeta`, `cpow`, and Mathlib's topology. The ported statement instead
quantifies over the character, the L-function and the powers as plain functions
(`reproofs/GRHBridge.lean`, mirrored definition by definition in `Bridge_Elementary.thy`):

```lean
def nsq (z : ℂ) : ℝ := z.re * z.re + z.im * z.im
def psum (f : ℕ → ℂ) : ℕ → ℂ | 0 => 0 | m + 1 => psum f m + f m
def ElemSums (f : ℕ → ℂ) (l : ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → nsq (psum f m - l) < e
def ElemDifferentiableAt (F : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ D : ℂ, ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
    ∀ h : ℂ, nsq h < d → nsq (F (z + h) - F z - D * h) ≤ e * nsq h
def ElemCharacter (n : ℕ) (χ : ℕ → ℂ) : Prop :=
  0 < n ∧ χ 1 = 1 ∧ (∀ a b, χ (a * b) = χ a * χ b) ∧ (∀ a, χ (a + n) = χ a) ∧
    (∀ a, χ a = 0 ↔ ¬ Nat.Coprime a n)
def NonPrincipal (n : ℕ) (χ : ℕ → ℂ) : Prop := ∃ k, Nat.Coprime k n ∧ χ k ≠ 1
def ElemPower (P : ℕ → ℂ → ℂ) : Prop :=
  (∀ k s t, P k (s + t) = P k s * P k t) ∧ (∀ k : ℕ, P k 1 = k) ∧
    (∀ k s, s.im = 0 → (P k s).im = 0) ∧ (∀ k, ElemDifferentiableAt (P k) 0)
def NonvanishingElementary : Prop :=
  ∀ P : ℕ → ℂ → ℂ, ElemPower P →
  ∀ (n : ℕ) (χ : ℕ → ℂ) (F : ℂ → ℂ), ElemCharacter n χ →
    (∀ s : ℂ, 1 < s.re → ElemSums (fun k => χ k * P k (-s)) (F s)) →
    (∀ s : ℂ, NonPrincipal n χ ∨ s ≠ 1 → ElemDifferentiableAt F s) →
    ∀ s : ℂ, 1 < s.re + s.re → NonPrincipal n χ ∨ s ≠ 1 → F s ≠ 0

theorem nonvanishingElementary : NonvanishingElementary
```

Constants left in the statement: `ℕ` with `+`, `*`, `≤`, `Nat.Coprime` (via `Nat.gcd`); `ℝ` with
`0`, `1`, `+`, `*`, `<`, `≤`; `ℂ` with `0`, `1`, `+`, binary and unary `-`, `*`, `re`, `im`, the
cast from `ℕ`; `∀ ∃ ∧ ∨ ¬ ↔ → =` and `≠`. No division, no `if`, no `Finset`, no `1/2`
(`1/2 < re s` is `1 < re s + re s`), no `exp`/`log`/`cpow`: `P` stands for `k ^ s`, and the
Lean proof shows that `ElemPower` forces `P k s = (k : ℂ) ^ s` for `k ≥ 1` and `P 0 = 0`
(a homomorphism differentiable at 0 is `exp (D s)`; real on the real axis makes `D` real;
`P k 1 = k` makes `D = log k`). Characters as functions `ℕ → ℂ` (`ElemCharacter`) replace
`MulChar (ZMod N) ℂ`; non-principality is `∃ k coprime, χ k ≠ 1`.

How the Lean proof goes (`reproofs/GRHBridge.lean`, about 290 lines with the definitions): from
`χ` it builds `ψ : DirichletCharacter ℂ n` with `ψ k = χ k` and `ψ = 1 ↔ ¬ NonPrincipal n χ`;
`ElemSums` gives the limit of the partial sums, which equals `LSeries ψ s = LFunction ψ s` for
`re s > 1`; `ElemDifferentiableAt` gives `HasDerivAt` (`hasDerivAt_iff_isLittleO_nhds_zero`); both
`F` and `LFunction ψ` are analytic on the open connected set `{s | NonPrincipal ∨ s ≠ 1}` and
agree near `2`, so they agree there (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`); then
`LFunction_ne_zero_of_half_lt_re`.

On the HOL side, `nonvanishing_if_elementary` instantiates `P := λk s. of_nat k powr s`
(`elem_power_powr`), `χ` by `elem_character_iff` (modulus 1 included), `F := Dirichlet_L n χ`
(series and holomorphy from the AFP), with `elem_sums_complex_iff` and
`elem_differentiable_complex_iff` identifying the elementary notions with `sums` and
`field_differentiable`.

## 4. What the port must deliver (locale `lean_numbers`)

The locale fixes `re im :: 'c::field ⇒ 'r::archimedean_field` with the assumptions of
`complex_structure`:

| Assumption | Lean / Mathlib source |
|---|---|
| `'r :: archimedean_field`: field axioms, linear order compatible with `+`, `*`, `∃z::int. x ≤ of_int z` | `Real.instField`, `Real.instLinearOrder`, `Real.instIsStrictOrderedRing`, `Archimedean ℝ` |
| `seq_complete TYPE('r)`: a Cauchy sequence `ℕ → 'r` (epsilons, `¦·¦`) converges | `CauchySeq.tendsto_limUnder` / `Real.instCompleteSpace`, restated with epsilons |
| `'c :: field` | `Complex.instField` |
| `re z = re w ⟹ im z = im w ⟹ z = w` | `Complex.ext` |
| `∃z. re z = a ∧ im z = b` | `Complex.mk` |
| `re (z + w) = re z + re w`, same for `im` | `Complex.add_re`, `Complex.add_im` |
| `re (z * w) = re z * re w - im z * im w`, `im (z * w) = re z * im w + im z * re w` | `Complex.mul_re`, `Complex.mul_im` |
| `re 1 = 1`, `im 1 = 0` | `Complex.one_re`, `Complex.one_im` |

and, besides the locale, the ported theorem in the form `nonvanishing_elementary re im`. Inside
the locale, `cut_real :: 'r ⇒ real` (rational cuts) and
`to_complex z = Complex (cut_real (re z)) (cut_real (im z))` are bijective and preserve the
operations and the order, so transfer relations `RR`, `RC` are bi-unique and bi-total with
transfer rules for every constant of the statement; `transfer_prover` then shows
`nonvanishing_elementary re im = nonvanishing_elementary Re Im`. Completeness is taken for
sequences because the port cannot carry statements that quantify over predicates.

## 5. How the port delivers it

**Lean side** (`reproofs/GRHPort.lean`). The checker ports only statements without type
classes, universe parameters, `¬`/`≠` (written `→ False`) and numerals (written with
`Nat.succ`, `Nat.zero`). The file wraps the operations of `ℕ`, `ℝ`, `ℂ` in monomorphic constants
(`GRHPort.nadd`, `radd`, `cmul`, `cre`, ...), states one theorem for each fact of section 4 over
the wrappers, and restates the bridge theorem over them as
`Port.GRHBridge.nonvanishingElementary` (by definitional equality). `psum` is a constant with two
`rfl` equations, since the port cannot define by compiled recursion.

**Export and check.** `export/export8.sh` exports the cone of the five theorems of `Main.lean` and
of every theorem of `GRHPort`, with proofs; proofs that the checker cannot check as they are, are
replaced by re-proofs of the same statements (`reproofs/`, listed in `export/replacements.txt`).
The chain of sessions `chain_p` (`GRH_Chain_1` to `GRH_Chain_53`, see `chain_p/README.md`) checks
every module of the export with `lean_skip_proofs = false`.

**HOL side** (`Final/Lean_Numbers.thy`, on the last theory of the chain). The model of the chain's
environment is a choice term, so everything known about Lean's constants comes from ported
theorems. The sets that `Real` and `Complex` denote in the model become the types `lreal` and
`lcomplex` (`typedef`), whose representation functions are registered as the bridge's type
embeddings (`[lean_emb]`); the constants and theorems of `GRHPort` are ported (`L_radd`,
`L_cmul`, ...); the ported theorems make `lreal` an Archimedean ordered field in which Cauchy
sequences converge and `lcomplex` a field with real and imaginary parts `L_cre`, `L_cim`; and the
ported bridge theorem is stated with these operations (`lean_nonvanishing_elementary`).

**The final theorem** (`Final/GRH_Lean.thy`):

```isabelle
interpretation L: lean_numbers L_cre L_cim
theorem ported: "nonvanishing_elementary L_cre L_cim"
theorem dirichlet_L_nonvanishing: dirichlet_L_nonvanishing_right_of_half
  by (rule L.nonvanishing_if_ported[OF ported])
```

then the five theorems of `src/Main.lean`, and the audit of their axioms and oracles
(`Final/Axiom_Audit.thy`; see the README).

## 6. Files

- `reproofs/GRHBridge.lean`, `reproofs/GRHPort.lean`: the Lean side, outside `src/` of
  `grh-compact`; the export compiles them with the re-proofs (`export/export8.sh`).
- `Statement/`: session `GRH_Statement` (section 1).
- `Final/Lean_Numbers.thy`, `Final/GRH_Lean.thy`, `Final/Axiom_Audit.thy`: session `GRH_Lean`.
