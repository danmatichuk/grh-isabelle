import New.RealPlace.ComplexShells
import SplitTools

/-! Re-proof of `IsCutBessel.norm_floorForm_le` (src/New/RealPlace/ComplexShells.lean) in which the
arithmetic step that `lia` proved by reflection (`IsCutBessel.norm_floorForm_le._proof_1_37`) is
proved by explicit lemma applications. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

noncomputable section

open MeasureTheory Size Fintype Real Level Shape ENNReal Finset Gauge RealPlaceSizes
variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] (F : C(𝔰.G₁, EuclideanSpace ℂ I))
  {p q : ℕ → ℂˣ} {ρ L t ε b : ℝ} {rep F₀ n W}

namespace Split

/-- The arithmetic step that `lia` proved by reflection in `IsCutBessel.norm_floorForm_le`
(its auxiliary `_proof_1_37`), by explicit lemma applications: with m = 10⁸ + w + 1,
10⁹ = 10⁸·10 ≤ 10⁸·10⁸ ≤ m², so 10⁹·m⁴ ≤ m²·m⁴ = m⁶. -/
theorem floorForm_arith (w : ℕ) : 10 ^ 9 * (10 ^ 8 + w + 1) ^ 4 ≤ (10 ^ 8 + w + 1) ^ 6 := by
  have h1 : 10 ^ 8 ≤ 10 ^ 8 + w + 1 := Nat.le_succ_of_le (Nat.le_add_right _ _)
  have h10 : 10 ≤ 10 ^ 8 := Nat.le_self_pow (Nat.succ_ne_zero 7) 10
  have h2 : 10 ^ 9 ≤ (10 ^ 8 + w + 1) ^ 2 :=
    calc 10 ^ 9 = 10 ^ 8 * 10 := Nat.pow_succ 10 8
      _ ≤ 10 ^ 8 * 10 ^ 8 := Nat.mul_le_mul_left _ h10
      _ ≤ (10 ^ 8 + w + 1) * (10 ^ 8 + w + 1) := Nat.mul_le_mul h1 h1
      _ = (10 ^ 8 + w + 1) ^ 2 := (Nat.pow_two _).symm
  calc 10 ^ 9 * (10 ^ 8 + w + 1) ^ 4 ≤ (10 ^ 8 + w + 1) ^ 2 * (10 ^ 8 + w + 1) ^ 4 :=
        Nat.mul_le_mul_right _ h2
    _ = (10 ^ 8 + w + 1) ^ 6 := (Nat.pow_add _ 2 4).symm

variable {F} (hF : IsCutBessel F rep ρ s b F₀ n) (hj : j ≤ 𝔰.ϱ)
include hj
lemma norm_floorForm_le [Nonempty I]
    (y : ℂˣ) {ω} (hω : ∀ x, ‖ω x‖ ≤ 1) (h : ∀ Γ : Gauge hF.complexLevel,
  Γ.IsHead j p → ∀ {x}, hF.complexLevel.formModulus j p q F x ω ^ 2 ≤
  (complexPlace.c / complexPlace.md y) ^ card {i // i ≠ 𝔰.k₀} * Γ.selfNormProduct j p q F F x) :
  ‖hF.formConst * hF.complexLevel.floorForm j p q F ω‖ ≤ 𝔰.bandConst * b ^ (2000 * 𝔰.n ^ 9) *
  dampedPower (𝔰.k - 𝔰.n ^ 7) ‖y.1‖⁻¹ * (headWeight (𝔰.n ^ 6) j p * headWeight (𝔰.n ^ 6) j q) := by
  obtain ⟨⟨_, _, hp, hq, Z⟩, c, _, _, _, ⟨_, N⟩, K, k⟩ := hF.exists_gauge_isHead j p q (𝔰.n ^ 6),
    hF.isCut_complexLevel, hF.ten_le, y.norm_pos, hF.two_le_b,
    exists_add_of_le hF.ten_pow_le_varrho, exists_add_of_le hF.pow_seven_le_k
  grw [← ofReal_le_ofReal_iff, ofReal_norm, enorm_mul, enorm_floorForm_le]
  obtain z | Z := not_or_of_imp (Z (ρ ^ (9 * 𝔰.n)) (by bound))
  have := (formMajorant_sq_le _ c c.1 hj hp (x := ·) ⟨⟩ (σ := 0) (by tauto) le_top
    c.isNear_of_ne_zero fun _ _ _ u v ↦ z.elim fun l m ↦ ⟨minors_mem_ofSize hF.gauge.hasMatSize_box
    hj u (c.isNear_of_ne_zero (by aesop)).choose_spec l m, minors_mem_ofSize hF.gauge.hasMatSize_box
    hj v (c.isNear_of_ne_zero (by aesop)).choose_spec l m⟩)
  simp_all [hF.volumeExponent_eq, hF.mul_cube_lt_s.ne_zero,
    (c.formModulus_le_formMajorant _).antisymm]
  let t := 1 ⊔ ρ ^ 24 * ‖y.1‖
  grw [hF.formConst_mul_lintegral_le hj c.1 (by simp [hF.lintegral_sq_cut_le]) zero_le_one hp hq
    c.isNear_of_ne_zero le_sup_left (fun _ ↦ c.formModulus_le_formMajorant hω) fun m ↦ ?_,
    (?_ : _ * _ ≤ 𝔰.n ^ 6), Z, ← (?_ : 9900000 * 𝔰.n ^ 3 + (K + 6) ≤ s), hj, dampedPower, k,
    ← (by simp [field, t] : ρ ^ 24 / t ≤ _⁻¹), ← (by simp [field, t]; bound : t⁻¹ ≤ 1 ⊓ _)]
  gcongr 1; simp [field, pow_add, div_pow, hF.rho_eq]; ring_nf
  simp [mul_assoc, ← pow_add]; gcongr
  any_goals first | clear Z; delta headWeight dampedPower bandConst volU; positivity
                  | (rw [hF.k_eq, Shape.n, N] at *; exact floorForm_arith _)
                  | rw [hF.k_eq, Shape.n, N] at *; lia | bound
  grw [h _ hp, hF.volumeExponent_eq.ge.trans tsub_le_self, max_eq_right (by grind)]
  gcongr 1
  simp (disch := finiteness) [← ofReal_norm, ← toReal_le_toReal, div_pow, field]
  ring_nf; repeat bound [two_le_pi]

end Split

run_cmd ktime `IsCutBessel.norm_floorForm_le
run_cmd ktime `IsCutBessel.norm_floorForm_le._proof_1_37
run_cmd ktime `Split.floorForm_arith
run_cmd ktime `Split.norm_floorForm_le

example : @Split.norm_floorForm_le = @IsCutBessel.norm_floorForm_le := rfl

-- Constants of `Split.floorForm_arith`'s proof term: no `Nat.Linear`, `Lean.Grind`, `Lean.Omega`,
-- `Decidable.decide` or `of_decide_eq_true`.
open Lean Elab Command in
run_cmd do
  let some ci := (← getEnv).find? `Split.floorForm_arith | throwError "missing"
  let cs := (ci.value? (allowOpaque := true)).get!.getUsedConstants
  logInfo m!"{cs.toList}"
  let bad := cs.filter fun c => [`Nat.Linear, `Nat.Internal, `Int.Internal, `Lean.Grind, `Lean.Omega,
    `Decidable.decide, `of_decide_eq_true, `Nat.ble, `Nat.decLe].any (·.isPrefixOf c)
  logInfo m!"reflection constants: {bad.toList}"

-- Which auxiliary proofs of the new theorem still use `lia`'s reflection (`Lean.Grind`), and
-- whether the new theorem uses `Split.floorForm_arith` (directly or through an auxiliary proof).
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut usesArith := false
  for (n, ci) in env.constants.map₂.toList do
    unless (`Split.norm_floorForm_le).isPrefixOf n do continue
    let cs := (ci.value? (allowOpaque := true)).get!.getUsedConstants
    if cs.contains `Split.floorForm_arith then usesArith := true
    if cs.any (`Lean.Grind).isPrefixOf then logInfo m!"{n} (lia): {ci.type}"
  logInfo m!"uses Split.floorForm_arith: {usesArith}"

#print axioms IsCutBessel.norm_floorForm_le
#print axioms Split.norm_floorForm_le
#print axioms Split.floorForm_arith

