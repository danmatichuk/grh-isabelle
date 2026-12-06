import Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology
import SplitTools

/-! Re-proof of `ellAdicCohom.congruence_relation`
(src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean) split into smaller
declarations. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

namespace ellAdicCohom

namespace Split

open CategoryTheory AlgebraicGeometry CommRingCat ellAdicPull Comparison
variable {ℓ} [ThePrime ℓ] {R : CommRingCat} [Algebra R Ω] {Γ} [Group Γ] [MulSemiringAction Γ
  Ω] [SMulCommClass Γ R Ω] {A : ClosurePlace} (hR : ∀ r, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom] {n p f : ℕ} [Fact p.Prime] (hp :
  A.valuation p < 1) {U : PointFunctor} (hX : ∀ B, U B → (p : B) = 0) (j)

include hR hℓ hp

/-- Congruence relation in ℓ-adic cohomology. Let W, Y be proper over R, Y as in `IsCharted`,
A ⊂ Ω a valuation ring over R of residue characteristic p ≠ ℓ, g a p^f-Frobenius at A. The
congruence relation `CongruenceRelation` above A gives ∑ mᵢ uᵢ^* g^(−eᵢ) = 0 on V^n(Y).

Known result: Smooth proper reduction: unramified ℓ-adic cohomology; Frobenius relations pass to
it. -/
lemma congruence_relation [IsProper W.hom] {g} (hg : IsFrob A (p ^ f) g) {I : Type} [Fintype I] (u :
  I → (W ⟶ Y)) (e : I → ℕ) m (h : CongruenceRelation m (algebraMap R Ω ⁻¹' A.nonunits) p (e · * f)
  u) x : ∑ i, m i • (ellAdicCohom ..).map (u i).op (galoisAction R Ω Γ Y n (g⁻¹ ^ e i) x) = 0 := by
  algebraize [RingHom.codRestrict _ A hR]
  extract_as cp_generic
    obtain ⟨y, rfl⟩ := (isCohomEquiv_generic_fibre hp hℓ Y).bijective_ellAdicPull.2 x
    extract_as cp_sigma
      let σ i := (MulSemiringAction.toRingHom ..).restrict A A (mem_decompGroup_iff.1
        (pow_mem (inv_mem hg.1) (e i)) · |>.2)
      let mv i : baseChangeOf .. ⟶ (geomPoints ..) Y := (geomPoints ..).2 (u i) ≫ baseChangeTransition _
        (ofHom (σ i)) (by extract_as mv_compat (ext r; exact smul_algebraMap _ r))
      let F i := frobEnd (fun _ x ↦ by extract_as frob_char simpa using x.2 p hp) (e i * f) ≫
        (zeroPoints (fibreProd.snd ..) (A · < 1)).ι ≫ mv i
      extract_as cp_conv
        conv_lhs => enter [2, i]; erw [comp, ← freeAb.4, comp, ← freeAb.4, freeAb.4 (mapOnTests
          (baseChangeTransition _ (ofHom A.subtype) rfl)) (mapOnTests (mv i)), ← comp, ← map_zsmul]
        have := by
          simpa [← comp] using congr(ellAdicPull n $(relationLocus_sum_eq_zero m (mapOnTests <| F ·)) y)
        extract_as cp_refine
          have E1 : Components ⟨ZMod ℓ⟩ (zeroPoints (fibreProd.snd (pointsToBase W.hom)
              (reprMap (CommRingCat.ofHom (algebraMap R A)))) (A.valuation · < 1)).ι := by
            extract_as proper_equiv
              exact Set.ext A.valuation_lt_one_iff ▸
                ((isProperOver_pointsToBase _).baseChange _).proper_base_change hℓ
          refine (map_sum ..).symm.trans ((congrArg _ ?h1).trans (map_zero _))
          case h1 =>
          extract_as inj_step
            refine (E1 : IsCohomEquiv ..).bijective_ellAdicPull.1 ?h2
            case h2 =>
            extract_as dense_step
              refine ((((isProperOver_pointsToBase _).baseChange
                _).isCohomDense_of_coincidences F fun z B x H ↦ ?_ :
                IsCohomDense _ (relationLocus m fun x ↦ mapOnTests (F x))).isCohomEquiv.bijective_ellAdicPull.1
                (by extract_as pulled_relation simpa [F, ← comp, ellAdicPull_frobEnd]))
              extract_as coincidence
                have hP i a := z.2 (a - σ i a ^ _) (by simpa [σ] using! (hg.pow (e i)).2 (σ i a) (by simp))
                exact (@h _ _ (.of_eq_zero Fact.out (by simpa using z.2 p hp)) _ (congr($(z.1.2).1.1 ·).trans <|
                  z.2 _ ·)).mono fun i j h ↦ H (baseChangeOf.ext congr(⟨$h⟩) fun a ↦ by
                  simpa [← pow_mul'] using! (hP i a).trans (hP j a).symm)

end Split

end ellAdicCohom

run_cmd ktime `ellAdicCohom.congruence_relation
run_cmd ktimeAll `ellAdicCohom.Split

example : @ellAdicCohom.Split.congruence_relation = @ellAdicCohom.congruence_relation := rfl

#print axioms ellAdicCohom.congruence_relation
#print axioms ellAdicCohom.Split.congruence_relation

