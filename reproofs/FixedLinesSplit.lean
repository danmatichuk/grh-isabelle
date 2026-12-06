import New.Filling.FixedLines
import SplitTools

/-! Re-proof of `Filling.IsFillingLevel.exists_intermediateGroup_one_prime`
(src/New/Filling/FixedLines.lean) in which the arithmetic step that `lia` proved by reflection
(`Filling.IsFillingLevel.exists_intermediateGroup_one_prime._proof_1_9`) is proved by explicit lemma
applications. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

open Pi Subgroup Classical ENNReal Finset Fintype Matrix MeasureTheory IntegralPlace

namespace Filling

namespace Split

open _root_.Filling.IsFillingLevel

/-- The arithmetic step that `lia` proved by reflection in
`Filling.IsFillingLevel.exists_intermediateGroup_one_prime` (its auxiliary `_proof_1_9`): k ≥ n⁷ > 0
and 10¹⁰n⁴ > 0 (n = ϱ + 1, k = |κ|), so k − 10¹⁰n⁴ + 1 < k + 1 ≤ ϱ + (k + 1 + ϱ). -/
theorem fixedLines_arith {𝔰 : Shape}
    (c : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧ 3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k) :
    Fintype.card 𝔰.κ - 10000000000 * (𝔰.ϱ + 1) ^ 4 + 1 < 𝔰.ϱ + (Fintype.card 𝔰.κ + 1 + 𝔰.ϱ) := by
  have hK : 0 < Fintype.card 𝔰.κ := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos 𝔰.ϱ)) c.2.2
  have hX : 0 < 10000000000 * (𝔰.ϱ + 1) ^ 4 :=
    Nat.mul_pos (Nat.succ_pos 9999999999) (Nat.pow_pos (Nat.succ_pos 𝔰.ϱ))
  calc Fintype.card 𝔰.κ - 10000000000 * (𝔰.ϱ + 1) ^ 4 + 1 < Fintype.card 𝔰.κ + 1 :=
        Nat.succ_lt_succ (Nat.sub_lt hK hX)
    _ ≤ Fintype.card 𝔰.κ + 1 + 𝔰.ϱ := Nat.le_add_right _ _
    _ ≤ 𝔰.ϱ + (Fintype.card 𝔰.κ + 1 + 𝔰.ϱ) := Nat.le_add_left _ _

variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} [S.IsAdmissible] {T T₀ :
  Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)] {F} [h :
  S.IsFillingLevel T F] (Sg : Finset (S.chosenPlaces 0))

/-- Let 1/g be integral off T₀, and T = T₀ ∩ {w, w̄} if o is a place w ∈ Sg. Some K(g) ≤ Z ≤ K
over T contains k_T for all k reducing into `Filling.fixingSet` Sg d, and kk(Z)·M(K)·c ≤
kk(K)·M(Z), where c = b^(6|κ|), or 1 if o is empty; kk = `Level.floorZeroForm`,
M = `Level.groupMeasure`. -/
lemma IsFillingLevel.exists_intermediateGroup_one_prime (o : Option Sg) d (hT :
  ↑S.gIdele⁻¹ ∈ integralOff T₀) (f : ∀ w ∈ o, ∀ j, j ∈ T ↔ j ∈ T₀ ∧ (j = w
  ∨ star j = w)) : ∃ Z : F.IntermediateGroup,
  (∀ k, S.reduction k ∈ S.fixingSet Sg d → S.toPlaces T k ∈ Z.1) ∧ let K := unitaryLevel R 1 _
  F.floorZeroForm Z * F.groupMeasure K * o.elim 1 (fun _ ↦ .ofReal (S.b ^ (6 * 𝔰.k))) ≤
    F.floorZeroForm K * F.groupMeasure Z := by
  let p := (S.toPlaces T).comp S.latStabilizer.subtype
  have r : p.range = unitaryLevel R 1 _ :=
    ext (exists_toPlaces_eq · |>.elim (by simp [p, mem_latStabilizer_iff (T := T)]; aesop))
  obtain _ | ⟨w, m⟩ := o
  use ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩; simp [← r, p]
  obtain ⟨c, o, B⟩ := S.pow_chain, S.one_le_b, S.volume_nonunits_le (by aesop_cat : T ⊆ _)
  let H := (vectorFixer w (d w)).comap S.reduction
  have z r := by simpa [-reduceAt_eq_zero, ← mul_smul_comm, idem_mul_mem_Ô, reduceAboveG] using
    ((S.inv_gIdele_smul_mem_iff (⟨_, idem_mem_Ô {w.1}⟩ * r)).1 · (⟨0, w⟩, false))
  have q : F.congGroup.comap p ≤ H :=
    fun k e ↦ by simp [H, vectorFixer, show S.reduction k .. = 1 from intGL.map_eq_one.2 fun i j ↦
    z _ (by simpa [h.g_eq, apply_ite, ite_apply] using! e.2 i j ⟨w, by_contra
    fun _ ↦ by simpa [Units.smul_def, (mem_integralOff _).1 hT w (by aesop)] using z 1⟩ ⟨⟩)]
  let Z : F.IntermediateGroup := ⟨H.map p, by grw [← q,
    map_comap_eq_self (r ▸ unitaryLevel_le_unitaryLevel_one)], r ▸ H.map_le_range _⟩
  use Z, (⟨·, ·.1 w m, rfl⟩)
  intro K
  -- Z and the non-units are rare, so the form is small against that of K
  nth_grw 1 [Option.elim, pow_le_pow_right₀ o (?_ : _ ≤ 9 * _), pow_mul, ofReal_pow (by bound),
  h.floorZeroForm_le_main_term Z (𝔰.k - 10 ^ 10 * 𝔰.n ^ 4) (by omega), B.2,
    h.inv_two_pow_le_groupMeasure B, mul_right_comm, mul_assoc _ (_ + _),
    (?_ : (_ + _) * _ ≤ F.groupMeasure K), Level.floorZeroForm, ← setLIntegral_le_lintegral,
    h.floorZeroForm_on_congGroup ⟨K, unitaryLevel_le_unitaryLevel_one, le_rfl⟩]
  ring; rfl
  grw [← ENNReal.mul_le_mul_iff_left two_ne_zero (by simp), mul_two (F.groupMeasure K), B.1,
    mul_assoc, ← pow_succ, add_mul, mul_comm, (?_ : _ * _ ≤ F.groupMeasure K), mul_right_comm,
    ← mul_pow, ENNReal.inv_mul_le_one, one_pow, one_mul]
  grw [← relIndex_mul_measure_inf unitaryLevel_open_compact.2 Z.isOpen, inf_of_le_left Z.2.2, ← (r ▸
    index_comap _ p :), comap_map_eq_self (q.trans' (p.ker_le_comap _)), index_comap_of_surjective _
    IsAdmissible.reduction_surjective, vectorFixer, index_comap_of_surjective _ fun g ↦ ⟨mulSingle 0
    (mulSingle w ((S.idOrInvAdjoint (d w).1).symm g)), by simp⟩, index_stabilizer_GL_vector
    (by simpa using (inclMatrix_mulVecLin_injective ⟨_, besselFrame_injective⟩ _).ne (d w).2.2),
    card_resField_eq_levelPrime, Nat.le_succ 9, le_levelPrime]; gcongr
  exact_mod_cast
    (pow_lt_pow_right₀ (S.levelPrime_prime 0).1.one_lt (by simp; clear * - c; exact fixedLines_arith c)).le_pred
  omega

end Split

end Filling

run_cmd ktime `Filling.IsFillingLevel.exists_intermediateGroup_one_prime
run_cmd ktime `Filling.IsFillingLevel.exists_intermediateGroup_one_prime._proof_1_9
run_cmd ktime `Filling.Split.fixedLines_arith
run_cmd ktime `Filling.Split.IsFillingLevel.exists_intermediateGroup_one_prime

example : @Filling.Split.IsFillingLevel.exists_intermediateGroup_one_prime =
    @Filling.IsFillingLevel.exists_intermediateGroup_one_prime := rfl

-- Constants of `Filling.Split.fixedLines_arith`'s proof term that would mean proof by reflection.
open Lean Elab Command in
run_cmd do
  let some ci := (← getEnv).find? `Filling.Split.fixedLines_arith | throwError "missing"
  let cs := (ci.value? (allowOpaque := true)).get!.getUsedConstants
  logInfo m!"{cs.toList}"
  let bad := cs.filter fun c => [`Nat.Linear, `Nat.Internal, `Int.Internal, `Lean.Grind, `Lean.Omega,
    `Decidable.decide, `of_decide_eq_true, `Nat.decLe, `Nat.decEq].any (·.isPrefixOf c)
  logInfo m!"reflection constants in Filling.Split.fixedLines_arith: {bad.toList}"

-- Auxiliary proofs of the new theorem that still use `lia`/`grind`/`omega`, with their statements.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut usesArith := false
  for (n, ci) in env.constants.map₂.toList do
    unless (`Filling.Split.IsFillingLevel.exists_intermediateGroup_one_prime).isPrefixOf n do continue
    let cs := (ci.value? (allowOpaque := true)).get!.getUsedConstants
    if cs.contains `Filling.Split.fixedLines_arith then usesArith := true
    if cs.any fun c => (`Lean.Grind).isPrefixOf c || (`Lean.Omega).isPrefixOf c then
      logInfo m!"{n} (reflection): {ci.type}"
  logInfo m!"uses Filling.Split.fixedLines_arith: {usesArith}"

#print axioms Filling.IsFillingLevel.exists_intermediateGroup_one_prime
#print axioms Filling.Split.IsFillingLevel.exists_intermediateGroup_one_prime
#print axioms Filling.Split.fixedLines_arith

