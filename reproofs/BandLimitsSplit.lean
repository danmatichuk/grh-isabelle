import New.RealPlace.BandLimits
import SplitTools

/-! Re-proof of `hasBandLimits_of_isCutBessel` (src/New/RealPlace/BandLimits.lean) in which the final
arithmetic step, proved by `lia` by reflection (`hasBandLimits_of_isCutBessel._proof_1_55`), is
proved by explicit lemma applications and `ring` rewriting. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

namespace Split

/-- The arithmetic step that `lia` proved by reflection at the end of
`hasBandLimits_of_isCutBessel` (its auxiliary `_proof_1_55`, with r = ϱ): with a = r + 1,
Q ≥ 10⁹a³ + 1 and X ≥ Q, the terms 11 + (6a+2)10⁹a⁴ + (6a+2)·24Q are at most 10⁹a³Q ≤ Q² ≤ X². -/
theorem bandLimits_arith (r w : ℕ) :
    11 + 4 * (r + ((10 ^ 9 * (r + 1) ^ 3).succ + w + 3 * (r + 1) + 2 + 1 + r)) ^ 2 +
        (6 * (r + 1) + 2) * (1000000000 * (r + 1) ^ 4) +
      (6 * (r + 1) + 2) * (24 * ((10 ^ 9 * (r + 1) ^ 3).succ + w + 3 * (r + 1) + 2)) ≤
    5 * (r + ((10 ^ 9 * (r + 1) ^ 3).succ + w + 3 * (r + 1) + 2 + 1 + r)) ^ 2 := by
  generalize hQ : (10 ^ 9 * (r + 1) ^ 3).succ + w + 3 * (r + 1) + 2 = Q
  have hP : 10 ^ 9 * (r + 1) ^ 3 + 1 ≤ Q := by
    rw [← hQ]; exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
  generalize hX : r + (Q + 1 + r) = X
  have hXQ : Q ≤ X := by
    rw [← hX]; exact Nat.le_add_left_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
  generalize ha : r + 1 = a at hP ⊢
  have ha1 : 1 ≤ a := by rw [← ha]; exact Nat.le_add_left 1 r
  rw [show (10 : ℕ) ^ 9 = 1000000000 by norm_num] at hP
  have h1 : Q * Q ≤ X ^ 2 := (Nat.pow_two X).symm ▸ Nat.mul_le_mul hXQ hXQ
  have h2 : (1000000000 * a ^ 3 + 1) * Q ≤ Q * Q := Nat.mul_le_mul_right Q hP
  have h3 : a ^ 3 * (1000000000 * a ^ 3 + 1) ≤ a ^ 3 * Q := Nat.mul_le_mul_left _ hP
  have h4 : a * Q ≤ a ^ 3 * Q := Nat.mul_le_mul_right Q (Nat.le_self_pow (Nat.succ_ne_zero 2) a)
  have h5 : 1 * Q ≤ a ^ 3 * Q := Nat.mul_le_mul_right Q (Nat.one_le_pow _ _ ha1)
  have h6 : a ^ 5 ≤ a ^ 6 := Nat.pow_le_pow_right ha1 (Nat.le_succ 5)
  have h7 : a ^ 4 ≤ a ^ 6 := Nat.pow_le_pow_right ha1 (Nat.le_succ_of_le (Nat.le_succ 4))
  have h8 : 1 ≤ a ^ 6 := Nat.one_le_pow _ _ ha1
  have h3' : 1000000000 * a ^ 6 ≤ a ^ 3 * Q :=
    calc 1000000000 * a ^ 6 ≤ 1000000000 * a ^ 6 + a ^ 3 := Nat.le_add_right _ _
      _ = a ^ 3 * (1000000000 * a ^ 3 + 1) := by ring
      _ ≤ a ^ 3 * Q := h3
  have h11 : 11 ≤ 11 * a ^ 6 := Nat.le_mul_of_pos_right 11 h8
  have key : 11 + (6 * a + 2) * (1000000000 * a ^ 4) + (6 * a + 2) * (24 * Q) ≤ X ^ 2 :=
    calc 11 + (6 * a + 2) * (1000000000 * a ^ 4) + (6 * a + 2) * (24 * Q)
        = 11 + 6000000000 * a ^ 5 + 2000000000 * a ^ 4 + 144 * (a * Q) + 48 * (1 * Q) := by ring
      _ ≤ 11 * a ^ 6 + 6000000000 * a ^ 6 + 2000000000 * a ^ 6 + 144 * (a ^ 3 * Q) +
          48 * (a ^ 3 * Q) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h11
          (Nat.mul_le_mul_left _ h6)) (Nat.mul_le_mul_left _ h7)) (Nat.mul_le_mul_left _ h4))
          (Nat.mul_le_mul_left _ h5)
      _ = 8000000011 * a ^ 6 + 192 * (a ^ 3 * Q) := by ring
      _ ≤ (999999808 * 1000000000) * a ^ 6 + 192 * (a ^ 3 * Q) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by norm_num)) _
      _ = 999999808 * (1000000000 * a ^ 6) + 192 * (a ^ 3 * Q) := by ring
      _ ≤ 999999808 * (a ^ 3 * Q) + 192 * (a ^ 3 * Q) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h3') _
      _ = 1000000000 * (a ^ 3 * Q) := by ring
      _ ≤ 1000000000 * (a ^ 3 * Q) + Q := Nat.le_add_right _ _
      _ = (1000000000 * a ^ 3 + 1) * Q := by ring
      _ ≤ Q * Q := h2
      _ ≤ X ^ 2 := h1
  calc 11 + 4 * X ^ 2 + (6 * a + 2) * (1000000000 * a ^ 4) + (6 * a + 2) * (24 * Q)
      = 4 * X ^ 2 + (11 + (6 * a + 2) * (1000000000 * a ^ 4) + (6 * a + 2) * (24 * Q)) := by ring
    _ ≤ 4 * X ^ 2 + X ^ 2 := Nat.add_le_add_left key _
    _ = 5 * X ^ 2 := by ring

open Matrix MeasureTheory Measure Fintype Real ENNReal InnerProductSpace Finset IsCutBessel Function
  Norms.L2Operator Level Gauge
variable {𝔰 : Shape} {s I} [Fintype I] {rep ρ b n} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}
  (hF : IsCutBessel F rep ρ s b W n) {p}

include hF
attribute [local simp] weylRatio ContinuousLinearMap.inner_map_map_of_mem_unitary upperPairing
  Unitary.map_mem cellDensity sqrt_eq_zero' abs_of_pos normCorrelation embedH_mem_floorGroup
  cellChart_mem weylElem_mul_left_comm

lemma hasBandLimits_of_isCutBessel [Nonempty I]
    {deg} (hd : 0 < deg) (hS : SchurLe W (.ofReal deg⁻¹ * card I))
  (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) : ∃ J, HasBandLimits b F deg J := by
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  obtain ⟨c, Γ, ⟨_, _, a⟩, ⟨_, _, d⟩, hW, b2, _, B, _, v, H, l⟩ := hF.isCut_complexLevel, hF.gauge,
    hF.isCut_complexLevel.1.1, (hF.isBesselFunction .full).1, hF.isBesselFunction .full,
    hF.two_le_b, hF.k_eq, hF.isBesselFunction .cut, hF.haarRatio_spec
  choose _ _ x y _ using (hF.exists_gauge_isHead 𝔰.ϱ · · 0)
  refine ⟨fun i p q ↦ ite (i ≤ 𝔰.ϱ) (hF.formConst * hF.complexLevel.floorForm i p q
    F 1) ⟪sieveVector F p, sieveVector F q⟫_ℂ, ⟨by simp [wave], fun i p q ξ hi ↦
    .imp_right (fun e ↦ ⟨(e.trans <| by simp [·, hi, Pi.one_def]), ((congrArg _ e).trans_le <|
    hF.norm_floorForm_le hi ·.unit (by simp) (·.formModulus_sq_le_of_char c hi · ⟨⟩
    fun _ _ ↦ rfl))⟩) ?_, fun _ _ _ ↦ by simpa using! posSemidef_gram .., by
    simpa using! hF.continuous_sieveVector.fst'.inner hF.continuous_sieveVector.snd', fun p q ↦ ?_,
    fun i p q h y ↦ ite_eq_left h ▸ hF.norm_floorForm_le h y.unit (by simp)
    (·.formModulus_sq_le_of_heads c h · ⟨⟩ rfl (by simp))⟩, fun σ h p q e f ↦ by
    -- the isometry clause
    by_cases! t : ‖(p 𝔰.ϱ).1‖ ≤ 1
    simp [sieveVector, *]
    obtain ⟨k, k', rfl⟩ := cartan_decomposition h e t
    simp [sieveVector, *, inner_besselCorrelation _ c F.2 (x p q)]
    nth_rw 2 [← integral_mul_left_eq_self _ (embedH k, embedH k)]; simp [mul_assoc, ← map_inv _ k',
      -map_inv, B.3, weylElem_mul_left_comm]⟩
  obtain h | rfl := hi.lt_or_eq
  simpa [h] using Γ.integral_floorForm_succ c ⟨i, h⟩ _ ξ (hF.lintegral_formMajorant_ne_top hi)
  -- the top floor is the integral of the products of two vectors with one last entry
  refine integral_succ_floor_eq Γ c 𝔰.top ξ (hF.lintegral_formMajorant_ne_top hi)
    (hF.complexLevel.measureH_spec.1.mono unitriGroup_inf_floorGroup_last.ge) (by simp)
    ((ite_eq_right (by simp)).trans (ite_eq_left rfl)) (Place.ae_isUnit.mono fun
      | _, ⟨z, rfl⟩ => ?_)
  by_cases! hl : ‖z.1‖ ≤ 1; simp [sieveVector, *]
  erw [← stackMeasure_top, (by simp [descConv_add] : _ ∗ₘ _ = hF.complexLevel.groupMeasure), v]
  simp [sieveVector, inner_besselCorrelation _ c F.2 (x p q) (y p q), prod_smul_left,
    prod_smul_right, realFrameGram_cellChart hl,
    mul_left_comm _ (wave _), ← mul_assoc _ _ (integral ..)]
  rw [← (measurePreserving_prod_mul_swap ..).hasLaw.integral_comp (by fun_prop)]
  norm_cast; congr 3
  simp [headDensity, prod_range, ne_of_lt, ← toReal_rpow, ← one_div,
    ← sqrt_eq_rpow, mul_pow, posPart_def]; rw [toReal_ofReal (by positivity)]
  grind [formConst, toReal_ne_zero, Shape.openCellConst, 𝔰.openCellConst_pos, pow_right_comm]
  simp (disch := fun_prop) [formIntegrandOne, descConv, integral_map]
  simp [mul_assoc, weylElem_mul_left_comm, B.3]
  -- the energy
  have K {B} h := by simpa using Γ.isPairingKernel_translatePairing (W' := B) c h 0 1 1
  obtain ⟨k, k', V⟩ := K c.1, @K W ⟨hW.1, by simpa using hW.2⟩, (⟨⟨by fun_prop, _,
    (norm_sub_le_of_le (a _) <| d ·)⟩, by simp_all [hW.2, B.2, smul_sub]⟩ :
    Place.IsBessel (⇑F - ⇑W) 1)
  grw [ite_eq_left, add_div, one_div, ← ofReal_le_ofReal_iff, ofReal_add, ← (?_ : 2 * _ ≤ _ / deg),
    ofReal_mul, ← hF.formConst_mul_lintegral_le zero_le V hF.lintegral_sq_sub_le _ _ _ (fun {y} _ ↦
    ⟨y⁻¹, by simp [hF.ten_le.trans']⟩) le_rfl le_rfl, ofReal_norm, enorm_mul, enorm_floorForm_le,
    lintegral_mono fun x ↦ (?_ : _ ≤ ‖δ x‖ₑ ^ 2 + 2 * hF.complexLevel.formMajorant 0 p q F (F - W)
    x), lintegral_add_left, lintegral_const_mul', headDensity, prod_range_zero, one_mul, mul_add,
    mul_left_comm _ 2, v, lintegral_smul_measure, lintegral_le_of_forall_fin_meas_le
    (hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I)) fun s hs h ↦ ?_, show _ * _ ≤
    .ofReal deg⁻¹ by simpa [← toReal_le_toReal, field, formConst, mul_eq_top, le_of_lt, *] using l]
  any_goals first | finiteness | fun_prop | simp [Size.IsHead, Size.zero_one_mem_ofSize]
  obtain ⟨⟨D, d, f⟩, _⟩ := k'.exists_lintegral_le 0, Fact.mk h.lt_top; let β := s.indicator (star δ)
  have m q : MemLp β q := (memLp_indicator_iff_restrict hs.nullMeasurableSet).2
    (.star (.of_enorm_bound
    (by fun_prop) d.ne (.of_forall ((enorm_integral_le_lintegral_enorm _).trans <|
    f 1 ·)))); have i := memLp_one_iff_integrable.1 (m 1); have e := lintegral_enorm_sq i (m ⊤)
  grw [setLIntegral_mono' hs (g := (‖β ·‖ₑ ^ 2)) (by simp +contextual [β]), restrict_le_self,
    ← ENNReal.mul_div_cancel_right' id (e.trans_ne coe_ne_top).elim, div_le_of_le_mul]
  grw [← sq, mul_assoc, mul_assoc, ← hS _ i, ← hF.lintegral_sq_cut_le, ← sq_lintegral_le
    (by fun_prop) (Measurable.aemeasurable (by fun_prop)) fun z ↦ (mul_pow ..).le, ← mul_pow, ← H _
    (by fun_prop) (by simp +contextual [B.enorm_besselS_mul (mem_unitriGroup_of_mem_besselU _),
    hW.enorm_integral_besselS_mul (mem_unitriGroup_of_mem_besselU _)]), e,
    ofReal_le_enorm, ← Complex.ofRealLI.enorm_map, ← LinearIsometry.integral_comp_comm,
    integral_congr_ae (.of_forall fun x ↦ .trans (b := β x * δ x) (by by_cases x ∈ s <;> simp [β, *,
    RCLike.conj_mul]) (integral_const_mul ..).symm), integral_integral_swap ⟨by fun_prop,
    (lintegral_prod_le _).trans_lt ?_⟩, enorm_integral_le_lintegral_enorm]
  gcongr; simp [← inner_smul_right, integral_inner, hW.integrable_smul i, enorm, ← ENNReal.coe_mul,
    nnnorm_inner_le_nnnorm]
  simp_rw [uncurry, enorm_mul, lintegral_const_mul' _ _ enorm_ne_top]
  grw [f, lintegral_mul_const'] <;> finiteness [i.2]
  simp [formModulus, formMajorant, descConv, ← formIntegrandOne_eq Γ c]
  grw [← k.enorm_upperPairing_le, ← (K V).enorm_upperPairing_le, Eq.trans (a := δ x) (by simp [δ])
    (integral_sub (k.integrable_upperMeasure 0 1 x) ((K V).integrable_upperMeasure 0 1 x)),
    ← toReal_le_toReal, toReal_add] <;> simp [formIntegrandOne, mul_ne_top]
  grw [← abs_norm_sub_norm_le, sq_abs, sub_sq]; nlinarith
  grw [(le_div_iff₀' hd).2 hD, b2]; simp [hF.rho_eq, field, ← pow_mul, ← pow_add, *]
  gcongr; any_goals bound [hF.ten_le]
  clear * - hF; obtain ⟨_, rfl⟩ := hF.mul_cube_lt_s.dest; exact bandLimits_arith 𝔰.ϱ _

end Split

run_cmd ktime `hasBandLimits_of_isCutBessel
run_cmd ktime `hasBandLimits_of_isCutBessel._proof_1_55
run_cmd ktime `Split.bandLimits_arith
run_cmd ktime `Split.hasBandLimits_of_isCutBessel

example : @Split.hasBandLimits_of_isCutBessel = @hasBandLimits_of_isCutBessel := rfl

-- Constants of `Split.bandLimits_arith`'s proof term that would mean proof by reflection.
open Lean Elab Command in
run_cmd do
  let some ci := (← getEnv).find? `Split.bandLimits_arith | throwError "missing"
  let cs := (ci.value? (allowOpaque := true)).get!.getUsedConstants
  let bad := cs.filter fun c => [`Nat.Linear, `Nat.Internal, `Int.Internal, `Lean.Grind, `Lean.Omega,
    `Decidable.decide, `of_decide_eq_true, `Nat.decLe, `Nat.decEq].any (·.isPrefixOf c)
  logInfo m!"reflection constants in Split.bandLimits_arith: {bad.toList}"

-- Auxiliary proofs of the new theorem that still use `lia` (`Lean.Grind`), with their statements.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut usesArith := false
  for (n, ci) in env.constants.map₂.toList do
    unless (`Split.hasBandLimits_of_isCutBessel).isPrefixOf n do continue
    let cs := (ci.value? (allowOpaque := true)).get!.getUsedConstants
    if cs.contains `Split.bandLimits_arith then usesArith := true
    if cs.any (`Lean.Grind).isPrefixOf then logInfo m!"{n} (lia): {ci.type}"
  logInfo m!"uses Split.bandLimits_arith: {usesArith}"

#print axioms hasBandLimits_of_isCutBessel
#print axioms Split.hasBandLimits_of_isCutBessel
#print axioms Split.bandLimits_arith

