import Lib.Cohomology.PointClass.GaloisRep
import SplitTools

/-! Re-proof of `linearIndepOn_hodgeTateMap_pointClass` (src/Lib/Cohomology/PointClass/GaloisRep.lean)
split into smaller declarations. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

open CategoryTheory Function CommAlgCat CutsOutLocus IsUnimodCoords projSpace MvPolynomial Finset
  RingHom Fin CommAlg IsLocalization Away Field Submodule Algebra Ideal EtaleChart
  CartesianMonoidalCategory MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

namespace Split

section Generic
/-! Statements about subfunctors of a product and charts, over arbitrary functors: checking them
compares only variables, and the proofs below rewrite with them instead of relying on
definitional unfolding of the concrete functors. -/

variable {k : Type} [Field k] {X₁ X₂ : CommAlg k ⥤ Type 1} {Γ : Subfunctor (X₁ ⊗ X₂)}
  {O : Subfunctor Γ.toFunctor} {A K : CommAlg k}

lemma gen_fst_app (y : O.toFunctor.obj A) :
    (O.ι ≫ Γ.ι ≫ SemiCartesianMonoidalCategory.fst X₁ X₂).app A y =
      ((y : Γ.toFunctor.obj A) : (X₁ ⊗ X₂).obj A).1 := rfl

lemma gen_snd_app (y : O.toFunctor.obj A) :
    (O.ι ≫ Γ.ι ≫ SemiCartesianMonoidalCategory.snd X₁ X₂).app A y =
      ((y : Γ.toFunctor.obj A) : (X₁ ⊗ X₂).obj A).2 := rfl

lemma gen_map_fst (x : Γ.toFunctor.obj A) (φ : A ⟶ K) :
    ((Γ.toFunctor.map φ x : Γ.toFunctor.obj K) : (X₁ ⊗ X₂).obj K).1 =
      X₁.map φ ((x : (X₁ ⊗ X₂).obj A).1) := rfl

lemma gen_map_snd (x : Γ.toFunctor.obj A) (φ : A ⟶ K) :
    ((Γ.toFunctor.map φ x : Γ.toFunctor.obj K) : (X₁ ⊗ X₂).obj K).2 =
      X₂.map φ ((x : (X₁ ⊗ X₂).obj A).2) := rfl

lemma gen_map_coe (y : O.toFunctor.obj A) (φ : A ⟶ K) :
    ((O.toFunctor.map φ y : O.toFunctor.obj K) : Γ.toFunctor.obj K) =
      Γ.toFunctor.map φ (y : Γ.toFunctor.obj A) := rfl

lemma gen_constMap_app {W : CommAlg k ⥤ Type 1} (Q : X₂.obj (of k k)) (w : W.obj A) :
    (constMap Q : W ⟶ X₂).app A w = X₂.map structureMap Q := rfl

lemma gen_comap_locus {d : ℕ} {X Y : CommAlg k ⥤ Type 1} (a : EtaleChart d X) (u : Y ⟶ X) [Mono u]
    (y : Y.obj a.R) (h : u.app a.R y = a.point) :
    (a.comap u y h).locus = Subfunctor.range (pointMap y) := rfl

lemma gen_pointMap_app {X : CommAlg k ⥤ Type 1} (p : X.obj A) (f : A ⟶ K) :
    (pointMap p).app K ⟨f⟩ = X.map f p := rfl

lemma gen_pointMap_app' {F : CommAlg k ⥤ Type 1} (p : F.obj A) (ζ : (reprBy A).obj K) :
    (pointMap p).app K ζ = F.map (X := A) (Y := K) ζ.down p := rfl

lemma gen_nat_apply {F G : CommAlg k ⥤ Type 1} (η : F ⟶ G) (φ : A ⟶ K) (x : F.obj A) :
    η.app K (F.map φ x) = G.map φ (η.app A x) := NatTrans.naturality_apply η φ x

lemma gen_fst_app' (x : Γ.toFunctor.obj A) :
    (Γ.ι ≫ SemiCartesianMonoidalCategory.fst X₁ X₂).app A x = (x : (X₁ ⊗ X₂).obj A).1 := rfl

lemma gen_map_structureMap_self {X : CommAlg k ⥤ Type 1} (z : X.obj (of k k)) :
    X.map structureMap z = z := by
  rw [show (structureMap : of k k ⟶ of k k) = 𝟙 _ from CommAlgCat.hom_ext (Subsingleton.elim _ _),
    X.map_id]; rfl

lemma gen_mem_fieldLocus {X : CommAlg k ⥤ Type 1} {P : ∀ K, X.obj K → Prop} {x : X.obj A} :
    x ∈ (fieldLocus P).obj A ↔ ∀ K (φ : A ⟶ K), IsField K.1 → P K (X.map φ x) := Iff.rfl

lemma gen_mem_inf_right {S T : Subfunctor Γ.toFunctor} (y : (S ⊓ T).toFunctor.obj A) :
    (y : Γ.toFunctor.obj A) ∈ T.obj A := y.2.2

lemma gen_mem_inf_left {S T : Subfunctor Γ.toFunctor} (y : (S ⊓ T).toFunctor.obj A) :
    (y : Γ.toFunctor.obj A) ∈ S.obj A := y.2.1

end Generic

/-- The chart `a` with its étale coordinates replaced by `v`, possibly of another number d'
(the chart U of the proof). -/
def chartWithCoordinate {k : Type} [CommRing k] {d d' : ℕ} {X : CommAlg k ⥤ Type 1}
    (a : EtaleChart d X) (v : Fin d' → a.R) (h : (MvPolynomial.aeval (R := k) v).1.Etale) :
    EtaleChart d' X :=
  { a with coordinate := v, etale := h }

/-- The chart U of the proof: the chart a localised at γ·Λ₀(w₀) and then at δ, with the étale
coordinates (Λ_{i+1}(w))_i. -/
noncomputable def chartU {k : Type} [Field k] {X : CommAlg k ⥤ Type 1} {d n : ℕ} {ι : Type}
    (a : EtaleChart d X) (γ : a.R) (w₀ : ι → a.R) (Λ : Fin (n + 1) → homogeneousSubmodule ι k 1)
    (w : ι → (a.away (γ * evalForms Λ w₀ 0)).R) (δ : (a.away (γ * evalForms Λ w₀ 0)).R)
    (h : (MvPolynomial.aeval (R := k) (fun i ↦ (toAway δ).hom' ((evalForms Λ w ∘ succ) i))).1.Etale) :
    EtaleChart n X :=
  chartWithCoordinate ((a.away (γ * evalForms Λ w₀ 0)).away δ)
    (fun i ↦ (toAway δ).hom' ((evalForms Λ w ∘ succ) i)) h

/-- The subfunctor Γ of the proof: pairs (x, [Λ(v)]) for unimodular coordinates v of x. -/
noncomputable abbrev graphSub {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat} [Algebra R.1 k]
    {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1) :
    Subfunctor (algPointsOf k R Y ⊗ projSpace k d) :=
  ⟨fun _ x ↦ ∃ v h, IsUnimodCoords L x.1 v ∧ x.2 = projSpace.mk (evalForms Λ v) h,
    fun φ _ ⟨v, _, a, e⟩ ↦ ⟨φ ∘ v, evalForms_map Λ φ.1 _ ▸ ⟨_, a.comp φ, congrArg _ e⟩⟩⟩

/-- The subfunctor O of the proof: points of Γ off the points t whose field points over the
point Q lie in the locus of the chart U. -/
noncomputable abbrev offGraph {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat} [Algebra R.1 k]
    {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) : Subfunctor (graphSub (p := p) L Λ).toFunctor :=
  (offPoints t).preimage ((graphSub L Λ).ι ≫ fst ..) ⊓ fieldLocus fun K x ↦ constMap Q K x = x.1.2 →
    x.1.1 ∈ U.locus K

/-- The map j : O → Y_k of the proof (O ⊆ Γ, then the first projection). -/
noncomputable def offGraphMap {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) :
    (offGraph (p := p) L Λ t Q U).toFunctor ⟶ algPointsOf k R Y :=
  (offGraph L Λ t Q U).ι ≫ (graphSub L Λ).ι ≫ fst ..

/-- The projection π : Γ → Y_k of the proof is a monomorphism. -/
instance graphSub_mono {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1) :
    Mono ((graphSub (p := p) L Λ).ι ≫ fst (algPointsOf k R Y) (projSpace k d)) :=
  mono_of_app_injective (by
    rintro _ ⟨⟨⟩, _, _, a, ⟨⟩⟩ ⟨⟨⟩, _, _, a', ⟨⟩⟩ ⟨⟩
    congrm ⟨(_, $(mk_eq_mk_iff_exists_unit.2 ((a.exists_unit_smul_eq a').imp fun _ ↦
      (· ▸ (evalForms_smul _).symm)))), _⟩)

instance offGraphMap_mono {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) : Mono (offGraphMap (p := p) L Λ t Q U) := by
  unfold offGraphMap; infer_instance

/-- j is the first coordinate. -/
lemma offGraphMap_app {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) {A : CommAlg k} (y : (offGraph (p := p) L Λ t Q U).toFunctor.obj A) :
    (offGraphMap L Λ t Q U).app A y =
      (((y : (graphSub (p := p) L Λ).toFunctor.obj A)) : (algPointsOf k R Y ⊗ projSpace k d).obj A).1 :=
  gen_fst_app y

/-- The point (U.point, [Λ(v)]) of O over the ring of U. -/
noncomputable def chartPoint {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) (v : ι → U.R) (hv : IsUnimodCoords L U.point v)
    (h1 : IsUnit (evalForms Λ v 0)) (hoff : U.point ∈ (offPoints (t : Set _)).obj U.R) :
    (offGraph (p := p) L Λ t Q U).toFunctor.obj U.R :=
  ⟨⟨(U.point, projSpace.mk (evalForms Λ v) (span_eq_top_of_isUnit 0 h1)), v, _, hv, rfl⟩, hoff,
    fun _ _ _ _ ↦ ⟨_, rfl⟩⟩

/-- The map j sends the point of C to the point of U. -/
lemma offGraphMap_chartPoint {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) (v : ι → U.R) (hv : IsUnimodCoords L U.point v)
    (h1 : IsUnit (evalForms Λ v 0)) (hoff : U.point ∈ (offPoints (t : Set _)).obj U.R) :
    (offGraphMap (p := p) L Λ t Q U).app U.R (chartPoint L Λ t Q U v hv h1 hoff) = U.point := rfl

/-- The chart C of the proof: the chart U pulled back along j, at the point (U.point, [Λ(v)]). -/
noncomputable def chartC {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) (v : ι → U.R) (hv : IsUnimodCoords L U.point v)
    (h1 : IsUnit (evalForms Λ v 0)) (hoff : U.point ∈ (offPoints (t : Set _)).obj U.R) :
    EtaleChart d (offGraph (p := p) L Λ t Q U).toFunctor :=
  U.comap (offGraphMap L Λ t Q U) (chartPoint L Λ t Q U v hv h1 hoff)
    (offGraphMap_chartPoint L Λ t Q U v hv h1 hoff)

/-- The points of O over Q lie in the image of the point of C (P in the proof), the hypothesis
stated as the coincidence of j' = (O ⊆ Γ, second projection) with the constant map Q. -/
lemma chartC_mem_range {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) (v : ι → U.R) (hv : IsUnimodCoords L U.point v)
    (h1 : IsUnit (evalForms Λ v 0)) (hoff : U.point ∈ (offPoints (t : Set _)).obj U.R)
    ⦃A : CommAlg k⦄ ⦃y : (offGraph (p := p) L Λ t Q U).toFunctor.obj A⦄
    (b : ((offGraph (p := p) L Λ t Q U).ι ≫ (graphSub L Λ).ι ≫
        SemiCartesianMonoidalCategory.snd (algPointsOf k R Y) (projSpace k d)).app A y =
      (constMap Q).app A y) :
    y ∈ (Subfunctor.range (pointMap (chartPoint L Λ t Q U v hv h1 hoff))).obj A := by
  rw [U.locus_comap (offGraphMap L Λ t Q U) (offGraphMap_chartPoint L Λ t Q U v hv h1 hoff),
    Subfunctor.preimage_obj, Set.mem_preimage]
  apply U.isOpenSub.fieldLocus_le
  intro K φ hK
  rw [← NatTrans.naturality_apply, offGraphMap, gen_fst_app, gen_map_coe]
  have hy := gen_mem_inf_right y
  rw [gen_mem_fieldLocus] at hy
  refine hy K φ hK ?_
  rw [gen_constMap_app, gen_map_snd, ← gen_snd_app, b, gen_constMap_app, map_map_structureMap]

/-- The points of O over Q lie in the locus of C (P in the proof). -/
lemma chartC_mem {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {R : CommRingCat}
    [Algebra R.1 k] {Y : Over (AlgebraicGeometry.Spec R)} {ι : Type} (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
    (t : Finset ((algPointsOf k R Y).obj (of k k))) (Q : (projSpace k d).obj (of k k))
    (U : EtaleChart d (algPointsOf k R Y)) (v : ι → U.R) (hv : IsUnimodCoords L U.point v)
    (h1 : IsUnit (evalForms Λ v 0)) (hoff : U.point ∈ (offPoints (t : Set _)).obj U.R)
    ⦃A : CommAlg k⦄ ⦃y : (offGraph (p := p) L Λ t Q U).toFunctor.obj A⦄
    (b : ((offGraph (p := p) L Λ t Q U).ι ≫ (graphSub L Λ).ι ≫
        SemiCartesianMonoidalCategory.snd (algPointsOf k R Y) (projSpace k d)).app A y =
      (constMap Q).app A y) :
    y ∈ (chartC L Λ t Q U v hv h1 hoff).locus.obj A := by
  rw [chartC, gen_comap_locus]
  exact chartC_mem_range L Λ t Q U v hv h1 hoff b

/-- Let k be an algebraically closed field mapping to Q̄_p, and Y projective over R with Y_k
having an atlas of dimension d. Then the images under λ_d of the distinct classes cl(z), z
in Y(k), form a k-linearly independent family.

Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles. -/
lemma linearIndepOn_hodgeTateMap_pointClass {p k} [Field k] [EmbeddedInQpBar p k] [IsAlgClosed k]
  {R} [Algebra R.1 k] {Y d} [hX : HasAtlas d (algPointsOf k R Y)] (hE : HasProjEmbedding Y.hom) :
  LinearIndepOn k (hodgeTateMap d) (.range (pointClass
  (X := algPointsOf k R Y) d)) := hE.rec @fun _ L _ hL ↦ by
  simp_rw [linearIndepOn_iff_notMem_span, ← Set.image_compl_preimage, Set.image_image,
    mem_span_image_iff_exists_fun]
  rintro _ ⟨z, rfl⟩ ⟨t, ht, n, H⟩
  have := Fact.mk hL
  choose a ζ w₀ ez hw₀ using exists_chart_coords L z (toIsField _)
  obtain ⟨_, _, q, m, hζ⟩ := isReduced_of_etale a.etale, FiniteType.isNoetherianRing k a.R,
    @exists_minimalPrimes_le _ _ (.colon ⊥ {(1 : a.R)}) _ (ker_isPrime ζ.1) (by aesop_cat)
  obtain ⟨_, γ, hψ⟩ := m.1.1, exists_eq_colon_of_mem_minimalPrimes m
  have ⟨ψ, V⟩ : ∃ ψ, ker ψ = q := ⟨algHom k .., q.ker_algebraMap_residueField⟩
  simp [← V, Ideal.ext_iff] at *
  choose n Λ e h using
    exists_isNoetherNormalization (k := k) (ne_iff.2 (hw₀.2.imp fun _ h ↦ (h.map ψ).ne_zero))
  let β := γ * evalForms Λ w₀ 0; let c := a.away β
  obtain ⟨⟨κ, ⟨⟩⟩, w, hw, w₁⟩ := (exists_toAway_comp_iff β (ofHom ψ)).2 (by
    simpa [β, comp_aeval_apply, *, ← sq] using hψ 1), (⟨_, hw₀.map_unit_smul (toAway β)
    (isUnit_of_dvd β (dvd_mul_left ..)).unit⁻¹, by simp [Units.smul_def]; rfl⟩ : ∃ w,
    IsUnimodCoords L _ w ∧ evalForms Λ w 0 = 1)
  extract_as cp1_units
    obtain ⟨I, hg, u, E⟩ := injective_of_map_algebraMap_zero (M := .powers β) _ κ.1.1 fun r e ↦
      (isUnit_of_dvd β ⟨_, rfl⟩).mul_right_cancel (by simp [← map_mul, (hψ r).1 e]),
      hw.comp κ, (hw.comp κ).exists_unit_smul_eq ((hw₀.comp _).comp κ)
    obtain ⟨_, h, _, m, B⟩ := I.isDomain, eq_inv_smul_iff.2 E ▸ h _,
      hg.exists_mem_open_of_isUnit c.isOpenSub ⟨_, rfl⟩
    extract_as cp2_alg
      let y := aeval (R := k) (evalForms Λ w ∘ succ)
      algebraize [y.1, (κ.hom.comp y).1, κ.1.1, κ.1.1.comp y.1]
      let S := MvPolynomial (Fin n) k
      let M := IntermediateField.mk (.restrictScalars k (.algebraicClosure S q.ResidueField))
        (by extract_as M_inv exact fun _ ↦ .inv)
      obtain ⟨⟨_, ⟨⟨φ⟩, ⟨⟩⟩, e⟩, _⟩ := @B (of k M) (⟨_, IsIntegral.isAlgebraic <| h.2 _ (cons 1 X) _
        .refl (funext (by simp [forall_fin_succ, y, *])) ·⟩) (.of_ker M.val 1 (by simp) .refl) (by
        simpa [← M.val.injective.ne_iff]), (faithfulSMul_iff_algebraMap_injective
        ..).2 (.of_ker y fun a _ ↦ by
        choose G c D using exists_homogenization (isHomogeneous_X _ 0) (a.rename succ) .refl
        simpa [D, comp_def, S, bind₁_rename] using h.1.map (aeval (cons (1 : S) X)) c (by
          erw [evalForms_map, ← comp_aeval]; simp [aeval_rename, y, *]))
      extract_as cp3_algebraic
        have G := IsAlgebraic.mk fun r ↦ (isAlgebraic_algebraMap_iff I).1
          (congr($(c.eq_comp_of_map_point_eq _ ((e.comp (ofHom M.val)).ext hg).symm) r ∈ M).mpr (φ.1 r).2)
        have ⟨δ, hδ, et⟩ := @exists_etale_of_isEtaleAt _ _ _ _ y.1.toAlgebra
          (.of_restrict_scalars_finitePresentation k ..) ⊥ _ (by
          delta IsEtaleAt Localization.AtPrime; rw [primeCompl_bot]; exact .comp _ (FractionRing S) _)
        let U := chartU a γ w₀ Λ w δ
          (by extract_as U_etale
                exact congr($(comp_aeval (evalForms Λ w ∘ succ) (toAway δ).1).1.Etale).mp
                  (etale_algebraMap.2 et))
        extract_as cp4_locus
          have e₃ := (c.mem_locus_away δ κ).2 (by simpa using! I.ne hδ)
          have o {A x v} (h : IsUnimodCoords L x v) h' ⦃T⦄ (b : T ⊆ (pointClass d ⁻¹' {pointClass d z})ᶜ) :
            x ∈ offPoints T A := fun K φ I ⟨y, m, e⟩ ↦ let := I.toField
            b m (pointClass_eq_of_functions_eq (hg.exists_function_const · |>.elim fun _ H ↦
              ez ▸ H (hw₀.comp ζ) (.of_ker _ _ hζ (E ▸ .smul
            (.id ..) _ .refl)) ▸ structureMap.1.injective (by simpa [e] using! H (h.comp φ) (.map _ h'))))
          extract_as cp5_open
            choose b _ _ B T using hg.exists_mem_open_of_isUnit U.isOpenSub e₃
            extract_as cp6_nonzero
              obtain ⟨_, oU, F, q, r⟩ := e₃.choose.1.1.domain_nontrivial,
                o hw (.of_ker κ.1 1 (by simp [← I.eq_iff]) .refl),
                (G.1 (aeval w b)).exists_nonzero_coeff_and_aeval_eq_zero (by simpa [← I.ne_iff])
              extract_as cp7_homog
                have hnd : d = n := by
                  extract_as dim_eq
                    exact equiv_iff_eq.1 ⟨(c.away δ).nonempty_basis_kaehler.some.indexEquiv
                      U.nonempty_basis_kaehler.some⟩
                obtain ⟨⟨q, m⟩, _, f, D⟩ := not_forall.1 (funext.mt q),
                  exists_homogenization (Λ 0).2 (F.eval₂ (bind₁ (Λ ·.succ)).1 b) .refl
                extract_as cp8_subst
                  clear * - hnd hX hE L z t ht H this a w₀ γ b w Λ κ hw w₁ hg h δ et o B T oU F r q m f D
                  subst hnd
                  extract_as after_choice
                    let Q := projSpace.affinePoint (A := of k k) 0 q
                    let Γ : Subfunctor (_ ⊗ projSpace k d) := graphSub L Λ
                    let π := Γ.ι ≫ fst ..
                    have : Mono π := graphSub_mono L Λ
                    let O := offGraph L Λ t Q U
                    let j := offGraphMap L Λ t Q U
                    have hj {A} := injective_of_mono (j A)
                    have h1u : IsUnit (evalForms Λ (⇑(ConcreteCategory.hom (toAway δ)) ∘ w) 0) := by
                      extract_as h1_unit
                        rw [congrFun (evalForms_map Λ _ w) 0, Function.comp_apply, w₁, map_one]
                        exact isUnit_one
                    have hoffu := ((offPoints (t : Set _)).2 (toAway δ) (oU ht) :)
                    let C := chartC L Λ t Q U _ (hw.comp (toAway δ)) h1u hoffu
                    have P : ∀ ⦃A : CommAlg k⦄ ⦃y : O.toFunctor.obj A⦄,
                        (O.ι ≫ Γ.ι ≫ snd (algPointsOf k R Y) (projSpace k d)).app A y =
                          (constMap Q).app A y → y ∈ C.locus.obj A :=
                      chartC_mem L Λ t Q U _ _ _ _
                    have P' : ∀ ⦃A : CommAlg k⦄ ⦃y : O.toFunctor.obj A⦄,
                        (O.ι ≫ Γ.ι ≫ snd (algPointsOf k R Y) (projSpace k d)).app A y =
                          (constMap Q).app A y →
                        y ∈ (Subfunctor.range (pointMap (chartPoint L Λ t Q U _ (hw.comp (toAway δ))
                          h1u hoffu))).obj A :=
                      chartC_mem_range L Λ t Q U _ _ _ _
                    extract_as after_C
                      extract_as covered
                        obtain ⟨hV, s, hs⟩ := IsChartCovered.comap O.ι (h := ⟨fun K hK ↦ let := hK.toField
                          by extract_as' cover_field
                               rintro ⟨⟨x⟩, _, H, ⟨a⟩⟩
                               obtain ⟨c, κ, w, ⟨⟩, a'⟩ := exists_chart_coords L x hK
                               obtain ⟨⟨u, ⟨⟩⟩, j, e⟩ := (a'.comp κ).exists_unit_smul_eq a, exists_isUnit_of_span_eq_top H
                               exact ⟨(c.away _).comap π ⟨(_, _), _, span_eq_top_of_isUnit j
                                 (by simpa using (c.mem_locus_away ..).1 (point_mem_locus _)), a'.comp _, rfl⟩ rfl,
                                 (locus_comap _ π rfl).ge _ ((c.mem_locus_away ..).2 (by simpa [u.smul_def] using e))⟩⟩)
                          (by extract_as' O_open
                            exact O.range_ι.substr (.inf (isOpenSub_offPoints.preimage _) (isOpenSub_fieldLocus fun _ _ ↦
                          (IsSepFunctor.exists_ideal ..).elim fun _ h ↦
                          (U.isOpenSub ..).imp' _ fun _ g _ φ f ↦ let := f.toField
                          by extract_as' open_field (erw [← map_map_structureMap φ Q, h, g,
                            ← isAtom_top.ne_bot_iff_eq le_top, Ne, map_eq_bot_iff_le_ker, sup_le_iff, not_and])))),
                          exists_isCoincidenceSet (constMap Q) (O.ι ≫ Γ.ι ≫ snd ..) (fun y b ↦ by
                          extract_as coincide
                           obtain ⟨⟨(ψ : U.R ⟶ _)⟩, ⟨⟩⟩ := P' b
                           rw [gen_snd_app, gen_constMap_app, gen_pointMap_app, gen_map_coe,
                             gen_map_snd] at b
                           rw [gen_pointMap_app, ← Functor.map_comp_apply, (U.lift_unique (π :=
                             SqZeroExt.fst) fst_surjective_and_kerIdeal_sq ?_ fun j ↦ ?_ : _ ≫ _ = ψ)] <;> try rfl
                           have := mk_eq_mk_iff_cross_mul (v := ψ ∘ _).1 b j.succ 0
                           have e2 i : evalForms Λ (⇑(algebraMap (Localization.Away β) (Localization.Away δ)) ∘ w) i =
                               algebraMap (Localization.Away β) (Localization.Away δ) (evalForms Λ w i) := by
                             first | exact MvPolynomial.aeval_algebraMap_apply w _ | simp [MvPolynomial.aeval_algebraMap_apply]
                           simp [w₁] at this ⊢
                           erw [e2, e2] at this
                           simp only [w₁, map_one, mul_one] at this
                           erw [map_one, mul_one] at this
                           erw [this]; rfl) ![C] fun _ _ _ ↦ (⟨0, P ·⟩)
                        extract_as covered_E
                          have E {X} [HasAtlas d X] x := @(exists_diagonal_pointClass (X := X).choose_spec x).2.2 _
                            (by extract_as' O_sep
                                exact ⟨fun A a b ↦ (hX.exists_ideal A (j.app A a) (j.app A b)).imp fun _ h B φ ↦
                                  hj.eq_iff.symm.trans (by rw [gen_nat_apply, gen_nat_apply]; exact h B φ)⟩) hV
                          have J x t a := E x j t (by extract_as' J_coinc
                            exact ⟨fun _ e ↦ hj (by rw [gen_nat_apply, e, gen_constMap_app, map_map_structureMap]), a⟩)
                          extract_as final
                            exact (IsChartCovered.pairRestrictBijective.exists_hodgeTateMap_eq ..).elim fun η l ↦
                              hodgeTateMap_pointClass_ne_zero Q (l ▸ by simp [Γ, π, (h.pullback_injective
                              hg (O := O) (fun V a ↦ by extract_as' pullback_mem exact ⟨⟨_, _, a, rfl⟩, o a V ht, fun K φ I e ↦ let := I.toField
                              (mk_eq_mk_iff_exists_unit.1 e.symm).rec fun u e ↦ ((T ..).ext (a.map_unit_smul φ u) ▸ B (V.smul
                                ..) (.mk0 _ fun H ↦ m (by simpa [aeval_bind₁ _, *, congrFun (((evalForms_smul _).trans
                                (congrArg _ _)).trans e), ← comp_def, aeval_algebraMap_apply, F.eval₂_eq_sum_range,
                                sum_range_succ'] using V.smul φ.hom u f (IsHomogSolution.refl.map _ f
                                (by simpa [*, F.aeval_def, F.eval₂_eq_sum_range, aeval_bind₁ w]
                                using! r)))) :)⟩) (hV.pairRestrictBijective.injective_restrictToPairs (by
                              extract_as' restrict_zero
                                simp_rw [restrictToPairs_map, ← l, ← hodgeTateMap_map, E _ _ _ hs, map_zero, map_sum]
                                exact sum_eq_zero fun y h ↦ (P' (hs.2.1 _ h)).elim fun ζ a ↦ by
                                  extract_as' restrict_term
                                    rw [← sum_singleton (pointClass d), ← J (j.app _ y) {y} (by extract_as' single_coinc
                                      exact ⟨fun _ h ↦ by
                                      cases mem_singleton.1 h; rw [gen_constMap_app, gen_map_structureMap_self], fun K _ x e ↦
                                      ⟨y, mem_singleton_self y, hj (e.trans ((gen_constMap_app _ x).trans
                                        (gen_nat_apply j _ y).symm))⟩⟩),
                                      not_ne_iff.1
                                      (oU .rfl _ (_ ≫ ζ.1) (toIsField _) ⟨_, ·, by
                                        have hjp : (j.app U.R) (chartPoint L Λ t Q U _ (hw.comp (toAway δ))
                                            h1u hoffu) = U.point := offGraphMap_chartPoint L Λ t Q U _ _ h1u hoffu
                                        rw [← a, gen_pointMap_app', gen_nat_apply, hjp,
                                          gen_map_structureMap_self, Functor.map_comp_apply]; rfl⟩)]
                                    have J0 (i : t) := (J i ∅ (by extract_as' empty_coinc
                                      exact ⟨nofun, fun K hK x e ↦ by
                                        have hx := gen_mem_inf_left x
                                        rw [Subfunctor.preimage_obj, Set.mem_preimage, gen_fst_app'] at hx
                                        rw [offGraphMap_app, gen_constMap_app] at e
                                        exact ((mem_offPoints_iff hK).1 hx ⟨_, i.2, e⟩).elim⟩)).trans sum_empty
                                    simpa [← hodgeTateMap_map, J0] using congr(PairH.map (freeAb.map j) $H).symm)) :
                                    η = 0)])

end Split

run_cmd ktime `linearIndepOn_hodgeTateMap_pointClass
run_cmd ktimeAll `Split

example : @Split.linearIndepOn_hodgeTateMap_pointClass = @linearIndepOn_hodgeTateMap_pointClass := rfl

#print axioms linearIndepOn_hodgeTateMap_pointClass
#print axioms Split.linearIndepOn_hodgeTateMap_pointClass

