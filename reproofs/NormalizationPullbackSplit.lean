import Lib.Cohomology.ProjectiveLine.NormalizationPullback
import SplitTools

/-! Re-proof of `CutsOutLocus.IsNoetherNormalization.pullback_injective`
(src/Lib/Cohomology/ProjectiveLine/NormalizationPullback.lean) split into smaller declarations. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section

open MvPolynomial CategoryTheory Ideal Function MonoidalCategory CartesianMonoidalCategory

namespace Split
open _root_.CutsOutLocus _root_.CutsOutLocus.IsNoetherNormalization

/-- The functor W of the proof (pairs of points over the Galois closure and maps from B). -/
def transferW {p : ℕ} {k ι : Type} [Field k] [EmbeddedInQpBar p k] {R} [Algebra R.1 k] {d Y}
    (L : LineBundle (Y : Over (AlgebraicGeometry.Spec R)).left ι) [Fact (L.IsProjEmbedding Y.hom)] (G : GrpCat.{0}) (B : CommAlgCat.{0} k)
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (b : G → ι → B) :=
  genericOver (p := p) ⋙ .mk (fun A ↦ {x : (G → PointsIn Y A) × (B ⟶ A) // (∀ σ,
    IsUnimodCoords L (x.1 σ) (x.2 ∘ b σ)) ∧ span (.range (x.2 ∘ f ∘ X)) = ⊤}) fun φ ↦ ↾fun x ↦
    ⟨(_, _ ≫ φ), (x.2.1 · |>.comp φ), unimodular.2 φ (a := ⟨_⟩) x.2.2⟩

/-- The maps t σ of the proof. -/
def transferT {p : ℕ} {k ι : Type} [Field k] [EmbeddedInQpBar p k] {R} [Algebra R.1 k] {K : Type} [CommRing K]
    [Algebra k K] {g : ι → K} {d : ℕ} {Y : Over (AlgebraicGeometry.Spec R)}
    {Λ : Fin (d + 1) → homogeneousSubmodule ι k 1} {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O : Subfunctor Γ.toFunctor}
    (E : ∀ {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} {h}, IsHomogSolution k g v →
      IsUnimodCoords L x v → ∃ a, ⟨(x, projSpace.mk (evalForms Λ v) h), a⟩ ∈ O A)
    {G : GrpCat.{0}} {B : CommAlgCat.{0} k} {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {b : G → ι → B}
    (N : ∀ σ, IsHomogSolution k g (b σ) ∧ evalForms Λ (b σ) = f ∘ X) (σ : G) :
    transferW (p := p) L G B f b ⟶ genericOver ⋙ O.toFunctor :=
  .mk fun _ ↦ ↾fun x ↦ ⟨_, show ∃ a, ⟨(x.1.1 σ,
    projSpace.mk _ x.2.2), a⟩ ∈ _ by convert E ((N _).1.map _) (x.2.1 σ) <;> simp [*, x.2].2⟩

lemma CutsOutLocus.IsNoetherNormalization.pullback_injective {p k ι F} [Field k] [EmbeddedInQpBar p
  k] [Field F] {R} [Algebra R.1 k] [Finite ι] [Algebra k F] {g d n Y Λ} {L : LineBundle _ ι}
  [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (.of k F)} (hξ : IsUnimodCoords L ξ g) (h :
  IsNoetherNormalization (k := k) Λ g) {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O :
  Subfunctor _} (E : ∀ {A x v h}, IsHomogSolution k g v → IsUnimodCoords L x v → ∃ a,
  ⟨(x, projSpace.mk (evalForms Λ v) h), a⟩ ∈ O A) :
  Injective (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map (O.ι ≫ Γ.ι ≫ snd ..))) n) := by
  choose G B _ f b N i₁ i₂ M using h.exists_galois_closure
  let W := transferW (p := p) L G B f b
  let t σ : W ⟶ genericOver ⋙ O.toFunctor := transferT E N σ
  let π := genericOver.whiskerLeft (O.ι ≫ Γ.ι ≫ snd ..)
  have hT : ∀ i, t i ≫ π = t 1 ≫ π := by extract_as pullback_injective_hT tauto
  choose _ _ _ _ _ _ e D using exists_transfer_map hT
  refine .of_comp ((funext (congr($(e ▸ map_nsmul (H.mapHom ..) ..) ·).symm.trans (H.map_comp
    ..))).subst (((HasUniqueDiv.of_isTorsionFree k _).1 (by simp)).comp (D _ ?_ ?_ n).1))
  · extract_as pullback_injective_dense_range
      refine hasZariskiDescent_genericOver (𝟭 _) (hasPartitions_periodAlg _
        exists_periodAlg_iso_genericAlg.choose) fun c x (m : Ideal (genericOver c)) hm ↦ ?_
      have I : IsTest (genericOver c) := c.isTest.localization
      choose _ _ _ _ _ O i _ using I.exists_valuationSubring_atPrime m
      algebraize [(O.subtype.comp i.2).comp (algebraMap k _)]
      let κ : _ →ₐ[k] _ := ⟨O.subtype.comp i.2, fun _ ↦ rfl⟩
      have P {σ} [Finite σ] {r s : σ → _} (h : ∀ i, κ (r i) = κ (s i)) := (IsLocalizedModule.pi
        m.primeCompl fun _ ↦ Algebra.linearMap ..).3 (funext (Subtype.ext <| h ·))
      obtain ⟨⟨w⟩, hw⟩ := x
      obtain ⟨⟨_, π, S, s, hs⟩, φ, E⟩ := RingHom.FinitePresentation.of_finiteType.1 i₁.finiteType,
        exists_algHom_comp_eq_of_integral f (κ.comp (aeval w)) i₁.to_isIntegral
        (comap_bot_le_of_injective _ i₂)
      algebraize [f.1]
      rw [aeval_unique π] at *
      choose r H using fun i ↦ I.mem_range_of_isIntegralElem (.of_comp
        (congr(($E).IsIntegralElem _).mp ((i₁.to_isIntegral _).map _)))
      obtain ⟨⟨g, n⟩, e⟩ := @P s _ _ 0 fun x ↦ ((hom_eval₂ ..).trans (eval₂Hom_congr congr($E.symm.1)
        (funext H) rfl)).trans ((hom_eval₂ ..).symm.trans (congr(φ $(hs.le (subset_span x.2))).trans
        (by simp)))
      let H {A : CommAlg k} (ψ : _ →ₐ[k] A) (h : IsUnit (ψ g)) : {v : B ⟶ A // v ∘ f ∘ X = ψ ∘ w} :=
        ⟨_, by
        ext; simpa using! (aevalTower f _).liftOfSurjective_apply S (ψ.comp (aevalTower (aeval w) r))
         (hs ▸ span_le.2 (by simpa [h.mul_right_eq_zero, funext_iff] using! congr(ψ ∘ $e))) (C (X _))⟩
      let v := @H (.of k m.ResidueField) (IsScalarTower.toAlgHom ..) (by simpa)
      choose i hi using fun σ ↦ ne_iff.1 fun H : v.1 ∘ b σ = 0 ↦ hm.ne_top (eq_top_mono (span_le.2 (by
        simpa [funext_iff, ← H, N, v.2] using evalForms_smul Λ (u := v.1 0) (v := 0))) hw)
      choose _ _ _ _ _ _ _ S using (hξ.exists_universal_chart ((N _).1.map _) <| hi ·)
      extract_as pullback_injective_dense_range_tail
        refine ⟨_, mul_mem n (prod_mem (t := ⊤) fun σ _ ↦
          hi σ ∘ algebraMap_residueField_eq_zero.2), fun _ φ h ↦ ?_⟩
        simp at h; let v := H _ h.1
        use ⟨(_, v), (S · ((N _).1.map v.1.1) (h.2 _)),
          v.2.substr (unimodular.2 _ hw)⟩, congr(projSpace.mk $(v.2) _)
  · extract_as pullback_injective_dense_cech
      refine hasZariskiDescent_genericOver (𝟭 _) (hasPartitions_periodAlg _
        exists_periodAlg_iso_genericAlg.choose) fun c x (m : Ideal (genericOver c)) hm ↦ ?_
      have I : IsTest (genericOver c) := c.isTest.localization
      choose _ _ _ _ _ O i _ using I.exists_valuationSubring_atPrime m
      algebraize [(O.subtype.comp i.2).comp (algebraMap k _)]
      let κ : _ →ₐ[k] _ := ⟨O.subtype.comp i.2, fun _ ↦ rfl⟩
      have P {σ} [Finite σ] {r s : σ → _} (h : ∀ i, κ (r i) = κ (s i)) := (IsLocalizedModule.pi
        m.primeCompl fun _ ↦ Algebra.linearMap ..).3 (funext (Subtype.ext <| h ·))
      choose u e using projSpace.mk_eq_mk_iff_exists_unit.1 (x.2 0 1)
      choose τ q using M (κ.comp _) (κ.comp _) _ (by simpa [funext_iff, u.smul_def] using congr(κ ∘ $e))
      obtain ⟨⟨g, n⟩, e⟩ := P fun l : G × ι ↦ congr($(q l.1) l.2).trans (map_mul ..).symm
      extract_as pullback_injective_dense_cech_tail
        use g, n, fun _ f h ↦ ⟨.mulLeft τ, fun ρ ↦ congr(⟨⟨($(IsUnimodCoords.ext ((funext fun l ↦
          h.mul_left_cancel (by simpa using! congr(genericOver.map f ($e (ρ, l))))).subst (((x.1 1).2.1
          ρ).comp _)) (((x.1 0).2.1 _).map_unit_smul _ (u.map _))), $(((cech ..).map f x).2 ..)), _⟩, _⟩)⟩

end Split

run_cmd ktime `CutsOutLocus.IsNoetherNormalization.pullback_injective
run_cmd ktimeAll `Split

/-- The re-proved theorem has literally the original statement (both sides are proofs of the
same proposition, so this `rfl` only typechecks if the statements agree). -/
example : @Split.CutsOutLocus.IsNoetherNormalization.pullback_injective =
    @CutsOutLocus.IsNoetherNormalization.pullback_injective := rfl

#print axioms CutsOutLocus.IsNoetherNormalization.pullback_injective
#print axioms Split.CutsOutLocus.IsNoetherNormalization.pullback_injective

