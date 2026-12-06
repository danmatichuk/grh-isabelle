# Lib/Analytic and the analytic part of Lib/General/NumberTheory/QuadField.lean

Theories: `Lib/General/Quad_Twist_Lemmas.thy`, `Lib/Analytic/Polya_Vinogradov_Lib.thy`,
`Mellin_Theta.thy`, `Polar_Landau.thy`, `Auxiliary_Primes.thy`, `Zero_Free_Twist.thy`.
All check in session `grh`; every proof is `sorry` except `chiK_eq_legendre_sym` (true by definition).

## Placeholders
None. No `typedecl`/`consts` were needed.

AFP / distribution check for the four notions defined below instead (grep of
`C:\Users\user\Documents\Code\afp\thys`):
- `mellin`: AFP checked: none (no Mellin transform in the AFP or HOL-Analysis).
- `Gamma_R`: AFP checked: none (only `Gamma` itself, HOL-Analysis, which is used).
- `l_series`: candidate `Dirichlet_Series.eval_fds` (in the base session) rejected: it is a
  conditionally convergent `suminf` on formal Dirichlet series with unspecified value outside
  convergence, not Mathlib's unconditional `tsum`.
- `jacobi_sym`: candidate `Probabilistic_Prime_Tests.Jacobi_Symbol.Jacobi :: int ⇒ int ⇒ int`
  (not in `GRH_Base`); it equals `jacobi_sym a b` for `b > 0` but is 0 at `b = 0` where Mathlib has 1.
  Could replace `jacobi_sym` if that entry is added to the base session and the `b = 0` case is
  guarded (all statements here use `b ≥ 1`).
- The theta series `gaussian_theta` (Lean's own definition, not a placeholder): the AFP entry
  `Theta_Functions` has Jacobi theta functions, but not the character-twisted series with
  coefficients `c`, so it was not used.

## Mathlib notions defined here (real definitions)
| Isabelle | Mathlib | Where | Remark |
|---|---|---|---|
| `mellin` | `mellin` | Mellin_Theta | Integral over `{0<..}` w.r.t. `lebesgue`, not `lborel`: Mathlib's integral only needs a.e. measurability and `mellin_differentiableOn_and_bounded` has an `AEStronglyMeasurable` hypothesis (rendered `f ∈ borel_measurable lebesgue`). |
| `Gamma_R` | `Complex.Gammaℝ` | Mellin_Theta | `π powr (-s/2) * Gamma (s/2)`. |
| `l_series` | `LSeries` | Mellin_Theta | `infsum` (unconditional, 0 if not summable) as Mathlib's `tsum`. The AFP's `eval_fds` uses `suminf` and was avoided. |
| `jacobi_sym` | `jacobiSym` | Zero_Free_Twist | Product of `Legendre a p` over `prime_factorization b`; value 1 at `b = 0` as in Mathlib. The AFP has `Jacobi` in `Probabilistic_Prime_Tests.Jacobi_Symbol` (not in the base session, and 0 at `n = 0`). If another component needs the Jacobi symbol, this definition should move to a shared theory. |

## Translation choices
- `j : Fin 2` → `j :: nat`, with the hypothesis `j < 2` in every lemma (the definitions take any `j`).
- `∑' n : ℕ+, …` → `∑⇩∞ n∈{0<..}. …`; `HasSum f S` → `(f has_sum S) UNIV`; `Summable` → `summable_on`.
- `χ (-1)` → `χ (q - 1)`.
- Functions on `ZMod q` (`two_mul_gaussianTheta`) → `q`-periodic functions `int ⇒ complex`, the
  periodicity being an explicit hypothesis.
- `𝓕⁻ χ` (inverse DFT) is written out: `λn. (∑a<q. unity_root q (int (a * n)) * χ a) / of_nat q`.
- `gaussSum χ stdAddChar` is written out: `∑a<q. χ a * unity_root q (int a)` (the AFP's
  `dcharacter.gauss_sum` lives in a locale that excludes modulus 1).
- `χ.LFunction` → `Dirichlet_L q χ`, only used for `χ ≠ 1`, where the two agree everywhere.
- `analyticOrderNatAt (entireL χ) s` → `zorder (entire_L N χ) s` (int), as in `Prime_Error.thy`.
- `IsSquare m` → `∃r. m = r * r`.
- `f =O[atTop] g` → `f ∈ O(g)`.
- `DifferentiableOn ℂ f {z | 0 < z.re}` → `f holomorphic_on {z. 0 < Re z}`.

## Doubts
1. **Lean MCP was unusable** (`lake setup-file` fails: `git` not found), so elaborated types were
   read off the sources by hand. Two inferred binder types are not machine-checked:
   - `eventually_mul_norm_deriv_entireL_lt A …`: `A` taken to be a natural number (docstring: "A
     natural"; `η ^ A`), so `η ^ A` is a monoid power.
   - `poisson_summation_gaussianMonomial a …`: `a` and `S` taken to be real, `S` coerced to `ℂ` in
     the second sum.
2. `theta_tail_integral` uses `sqrt t`; for `t < 0` Mathlib's `√t` is 0 and Isabelle's is negative.
   The definitions agree for `r ≥ 0`, the only case occurring in the statements (`r = 0`, `r = 1/T`,
   `T > 0`), but not as functions of an arbitrary `r`.
3. `norm_mul_moebius_le_one` is stated in Lean without `[NeZero N]`, so it covers `N = 0`
   (characters of `ℤ`). The hypothesis is `dirichlet_character N ξ ∨ N = 0 ∧ ξ = (λn. if n = 1 then 1 else 0)`:
   both characters of `ZMod 0 = ℤ` restrict to the indicator of 1 on the naturals.
4. `quadTwist_apply` is about an integer argument; with characters on the naturals it reads
   `quad_twist χ d (nat (n mod int (N * d))) = χ (nat (n mod int N)) * of_int (Legendre n (int d))`.
5. `mellin` uses `lebesgue` while `theta_tail_integral` and the integrals of `Polar_Landau` use
   `lborel` (PORTING.md convention). The integrands there are Borel measurable (or assumed so), so
   there is no difference in value.
6. `tendsto_sub_mul_logDeriv_entireL`, `analyticAt_entireL`, `entireL_ne_zero` depend on `entire_L`
   in `Quad_Twist.thy` (not mine) really being Mathlib's `LFunctionTrivChar₁` for the principal
   character; I did not re-verify that definition beyond reading it.
