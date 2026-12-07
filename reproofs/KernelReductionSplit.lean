import Lib.Shimura.CongruenceRelation.KernelReduction
import SplitTools

/-! Re-proofs of `exists_lie_line` and `exists_ker_parameter`
(src/Lib/Shimura/CongruenceRelation/KernelReduction.lean) split into smaller declarations. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

open CategoryTheory AlgebraicGeometry TrivSqZeroExt DualNumber Algebra TensorProduct specOver Over
  Module

attribute [-simp] TensorProduct.algebraMap_apply

attribute [local simp] lift_apply_apply algebraMap_eq_inl' map_comp_assoc Commute.all

namespace Split

open Ideal CharP RingHom Pointwise CartesianMonoidalCategory NumberField Category Submodule
  CommRingCat Finset AddMonObj Fint Matrix

variable {E} [Field E] [CMBase E] {D : PEL E} {V : ValuationSubring ℂ} {k} [Field k] {φ : V →+* k}
  {Z τ} {X : ThetaFamily D Z τ} {x : ThetaObject X _} (hw : D.IsGoodAt (ker x.baseHom)) {y :
  ThetaObject X _} (e : y.FullStructure) (ho : x.IsPullbackAlong (specMap φ) y) {C C'} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (G : C →ₐ[k] C')

attribute [local simp ←] Spec.map_comp Spec.map_comp_assoc map_smul Algebra.smul_def

attribute [local simp] algebraMap_eq_inl' cancel_mono Spec.map_inj CommRingCat.hom_ext_iff
  RingHom.ext_iff TrivSqZeroExt.ext_iff entrywise fst_sum snd_sum sub_eq_zero_of_eq vecMulVec
  Function.Embedding.punit specMap

/-- Morphisms a : A₁ → B, b : A₂ → B over S into a group object vanish together when, after
identifications X ≅ A₁.left, X ≅ A₂.left, their underlying morphisms agree with one c : X → B. -/
lemma zero_iff_of_left_eq {S X : Scheme} {A₁ A₂ B : Over S} [AddObj B] (a : A₁ ⟶ B) (b : A₂ ⟶ B)
    (e₁ : X ≅ A₁.left) (e₂ : X ≅ A₂.left) (c : X ⟶ B.left) (ha : e₁.hom ≫ a.left = c)
    (hb : e₂.hom ≫ b.left = c) : a = 0 ↔ b = 0 := by
  have key {A : Over S} (f : A ⟶ B) (e : X ≅ A.left) :
      f = 0 ↔ e.hom ≫ f.left = e.hom ≫ A.hom ≫ ζ[B].left := by
    rw [cancel_epi]
    constructor
    · rintro rfl; simp [Hom.zero_def]
    · intro h; ext; simp [Hom.zero_def, h]
  have w : e₁.hom ≫ A₁.hom = e₂.hom ≫ A₂.hom := by
    rw [← Over.w a, ← Over.w b, ← assoc, ha, ← assoc, hb]
  rw [key a e₁, key b e₂, ha, hb, ← assoc, ← assoc, w]

/-- The underlying morphism of the map to the terminal object of Over S, as a rewrite rule. -/
lemma toUnit_left_eq {S : Scheme} (T : Over S) : (toUnit T).left = T.hom := rfl

/-- The underlying morphism of `specOver.map`, as a rewrite rule. -/
lemma specOver_map_left {R C D : Type} [CommRing R] [CommRing C] [CommRing D] [Algebra R C]
    [Algebra R D] (f : C →ₐ[R] D) : (specOver.map f).left = Spec.map (ofHom (f : C →+* D)) := rfl

/-- Spec of the identity algebra map is the identity, as a rewrite rule. -/
lemma spec_algebraMap_self_comp {R : Type} [CommRing R] {Y : Scheme} (g : Spec (of R) ⟶ Y) :
    Spec.map (ofHom (algebraMap R R)) ≫ g = g := by
  rw [Algebra.algebraMap_self, ofHom_id, Spec.map_id, Category.id_comp]

/-- Let x be an object over a local ring R, and ρ: O_E → R → k kill β − b. The tangent vectors
at 0 of A_x over k contain a line on which O_E acts through ρ, and β̄ − b maps all tangent
vectors into it. -/
lemma exists_lie_line {R} [CommRing R] [IsLocalRing R] [Algebra R k] (x : ThetaObject X _) {ρ} (hρ :
    ρ = (algebraMap R k).comp x.baseHom) {b : ℤ} (hb :
  ρ (D.β - b) = 0) : let r := specOver.map (fstHom R k k)
  ∃ Z : k →+ (_ ⟶ x.groupScheme), Z 1 ≠ 0 ∧ (∀ m, r ≫ Z m = 0) ∧ (∀ a m, a • Z m = Z (ρ a * m)) ∧
    (∀ m, specOver.map ((TrivSqZeroExt.map (m • .id)).restrictScalars R) ≫ Z 1 = Z m) ∧ ∀ v,
    r ≫ v = 0 → ∃ m,
    (star D.β - b) • v = Z m := (X.signature b x).rec fun V ⟨z, m, ⟨J, M⟩, Y, ξ, l, u, E₁, E₂⟩ ↦ by
  intro r
  let p := x.isGroupBaseChange.pointEquiv (T := specOver R k[ε])
  have T {v} : IsInfinitesimal (ofHom (fstHom k k k).1) (p v) ↔ r ≫ v = 0 := by
    extract_as infinitesimal_iff
      have ef : ((fstHom R k k : k[ε] →ₐ[R] k) : k[ε] →+* k) = (fstHom k k k).toRingHom :=
        RingHom.ext fun _ ↦ rfl
      rw [IsInfinitesimal]
      refine (zero_iff_of_left_eq (X := Spec (of k)) _ (x.isGroupBaseChange.pointEquiv
        ((Over.homMk (U := Over.mk (Spec.map (ofHom (fstHom k k k).toRingHom) ≫
          (specOver R k[ε]).hom)) (V := specOver R k[ε]) (Spec.map (ofHom (fstHom k k k).toRingHom))
          rfl) ≫ v))
        (Iso.refl _) (Iso.refl _) (@CategoryStruct.comp Scheme _ (Spec (of k)) (Spec (of k[ε])) _
          (Spec.map (ofHom (fstHom k k k).toRingHom)) (v.left ≫ x.toFamily.left)) ?h1 ?h2).trans
        ((LinearEquiv.map_eq_zero_iff _).trans (zero_iff_of_left_eq (X := Spec (of k)) _ (r ≫ v) (Iso.refl _) (Iso.refl _)
          (@CategoryStruct.comp Scheme _ (Spec (of k)) (Spec (of k[ε])) _
            (Spec.map (ofHom (fstHom k k k).toRingHom)) v.left) ?h3 ?h4))
      case h1 =>
        simp only [Iso.refl_hom, Category.id_comp, Over.comp_left, Over.homMk_left, p,
          IsGroupBaseChange.pointEquiv_apply, Over.map_map_left]
      case h2 =>
        simp only [Iso.refl_hom, Category.id_comp, Over.comp_left, Over.homMk_left,
          IsGroupBaseChange.pointEquiv_apply, Over.map_map_left, Category.assoc]
      case h3 =>
        simp only [Iso.refl_hom, Category.id_comp, Over.comp_left, Over.homMk_left]
      case h4 =>
        simp only [Iso.refl_hom, Category.id_comp, Over.comp_left, r, specOver.map, Over.homMk_left]
        rw [ef]
  obtain ⟨i, M⟩ : LandsIn (Hom.left 0) V ∧ ∀ ⦃y : Over.mk (Spec.map (ofHom (algebraMap R k[ε])) ≫ x) ⟶ X.A⦄,
      IsInfinitesimal (ofHom (fstHom k k k).toRingHom) y →
        (∀ (a : 𝓞 E), tangentCoords z (a • y) =
          (m a).map ⇑(ConcreteCategory.hom (ofHom (algebraMap R k[ε]))) *ᵥ tangentCoords z y) ∧
        ∀ (x_1 : Over.mk (Spec.map (ofHom (algebraMap R k[ε])) ≫ x) ⟶ X.A),
          IsInfinitesimal (ofHom (fstHom k k k).toRingHom) x_1 →
            tangentCoords z (y + x_1) = tangentCoords z y + tangentCoords z x_1 := by
    extract_as' chart_at
      exact (M (φ := ofHom (algebraMap R k[ε])) rfl).imp_right (@· _ _ isSqZeroExt_fstHom)
  have hZ : ∀ (a : k), ∃ x_1, r ≫ x_1 = 0 ∧
      (∀ (x_2 : Fin (abelianDim E D.Index)),
        TrivSqZeroExt.fst (tangentCoords z (p x_1) x_2) = TrivSqZeroExt.fst (Y x_2 • (inr a : k[ε])) ∧
        TrivSqZeroExt.snd (tangentCoords z (p x_1) x_2) = TrivSqZeroExt.snd (Y x_2 • (inr a : k[ε]))) ∧
      ∀ (y : specOver R k[ε] ⟶ x.groupScheme), r ≫ y = 0 →
        (∀ (x_2 : Fin (abelianDim E D.Index)),
          TrivSqZeroExt.fst (tangentCoords z (p y) x_2) = TrivSqZeroExt.fst (Y x_2 • (inr a : k[ε])) ∧
          TrivSqZeroExt.snd (tangentCoords z (p y) x_2) = TrivSqZeroExt.snd (Y x_2 • (inr a : k[ε]))) →
        y = x_1 := by
    extract_as tangent_lift
      have h := by simpa [↓T, ExistsUnique, funext_iff, and_assoc] using fun a ↦
        p.bijective.existsUnique_iff.1 (J.existsUnique_tangentCoords_eq i isSqZeroExt_fstHom
        (Y · • inr a) (by simp))
      exact h
  choose Z N e Q using hZ
  refine ⟨.mk' Z fun a c ↦ by extract_as hom_add (rw [← Q] <;> simp [*, ↓T]), ?_, N, ?_, ?_, ?_⟩
  · extract_as one_ne
      exact ne_of_apply_ne ((tangentCoords z · l) ∘ p) (by simp [e, u])
  · extract_as smul_eq
      intro c a
      apply Q; simp [*]
      simpa [*, -Q, ↓T, smul_smul, sum_smul, map_smul, mul_comm (Y _)] using! (congr($(E₁
        c) · • a))
  · extract_as map_one_eq
      intro a
      exact Q _ _ ((map_comp_assoc ..).trans (by convert N 1 <;> ext <;> simp))
        (by erw [J.tangentCoords_comp i (T.2 (N 1)) ((Over.map x).map (specOver.map _)) rfl]; simp [e])
  · extract_as tangent_eq
      intro v h
      exact ⟨∑ j, ξ j • snd (tangentCoords z (p v) j), by apply Q <;> simp [M, h, ↓T, map_smul,
        apply_ite, smul_sum, by simpa using J.map_tangentCoords_eq_zero i (T.2 h),
        eq_add_of_sub_eq E₂, by simpa [hρ, ThetaObject.baseHom] using hb]⟩

/-- The V-algebra map S → k of `exists_ker_parameter`: π ∘ γ, for γ : S → B compatible with the
structure maps. -/
def kerParamO {V S B k : Type} [CommRing V] [CommRing S] [CommRing B] [Field k] [Algebra V S]
    [Algebra V k] [Algebra k B] (π : B →ₐ[k] k) (γ : S →+* B)
    (h : ∀ r, ((π : B →+* k).comp γ) (algebraMap V S r) = algebraMap V k r) : S →ₐ[V] k :=
  ⟨(π : B →+* k).comp γ, h⟩

@[simp] lemma kerParamO_apply {V S B k : Type} [CommRing V] [CommRing S] [CommRing B] [Field k]
    [Algebra V S] [Algebra V k] [Algebra k B] (π : B →ₐ[k] k) (γ : S →+* B)
    (h : ∀ r, ((π : B →+* k).comp γ) (algebraMap V S r) = algebraMap V k r) (s : S) :
    kerParamO π γ h s = π (γ s) := rfl

include ho

attribute [local simp] OverMorphism.ext_iff sub_smul pow_succ' specOver.map in
/-- Let y be full over V, reducing along V → k above a prime w ∋ β − b with β − b coprime to β̄
− b, and z a (β − b)^M-torsion point over a local k-algebra B with k-point π. One τ in ker π
serves all isogenies ψ from A_y to abelian schemes, injective families c of w-torsion
sections and ring maps G: B → B', with e the number of c_i through π(z): if υu = z, υ times
each torsion section in ker ψ is a c_i, and ψ(u) vanishes along G, then G(τ)^e = 0; if all
c_i lie in ker ψ and G(τ)^e = 0, then ψ(z) vanishes along G. -/
lemma exists_ker_parameter {b : ℤ} (hb : x.baseHom (D.β - b) = 0) (co : IsCoprime (D.β - b) (star
  D.β - b)) M {B} [CommRing B] [IsLocalRing B] [Algebra k B] (z : _ ⟶ y.groupScheme) (hz : (D.β -
  b) ^ M • z = 0) (π : B →ₐ[k] k) : ∃ τ, π τ = 0 ∧ ∀ ⦃A⦄ [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A)
  [IsIsogeny ψ] ⦃C : Type⦄ (c : C ↪ torsionBySet (𝓞 E) _ (ker x.baseHom)) ⦃B'⦄ [CommRing B']
    (G : B →+* B') ⦃s :
  Spec ⟨B'⟩ ⟶ _⦄ (a : Over.mk s ⟶ (Over.map (specMap φ)).obj (specOver k B)),
    a.1 = specMap G → let t := G τ ^ Nat.card {s // toUnit _ ≫
    e.torsionPoint (c s).1 = (Over.map (specMap φ)).map (specOver.map π) ≫ z}; (∀ (υ : 𝓞 E) u,
    υ • u = z → (∀ s, e.torsionPoint s ≫ ψ = 0 → ∃ i, (c i).1 = υ • s) → (a ≫ u) ≫ ψ = 0 → t = 0) ∧
    ((∀ s, e.torsionPoint (c s).1 ≫ ψ = 0) → t = 0 → a ≫ z ≫ ψ = 0) := by
  algebraize [φ]
  extract_as k1_lie
    obtain ⟨F, ⟨Z, -, -, _, hs, H⟩, r, c, hc⟩ := y.finite_flat_surjective_smul
      (pow_ne_zero M.succ (co.ne_zero_or_ne_zero.rec _root_.id (by aesop))),
      _root_.exists_lie_line y ho.baseHom_eq_comp hb, co.pow_left (m := M.succ)
    extract_as k2_kernel
      choose S ι _ _ _ h₀ hι using exists_finite_kernel_ring F.2
      extract_as k3_lift
        obtain ⟨⟨z', rfl⟩, _⟩ := hι z (by simp [mul_smul, *]), @free_of_flat_of_isLocalRing V S
        extract_as k4_ring
          obtain ⟨γ, W, w⟩ := by simpa [Spec.map_surjective.exists] using homMk_surjective z'
          extract_as k5_o
            let o : S →ₐ[V] k := kerParamO π γ.hom (by extract_as o_commutes simp [W, algebraMap_toAlgebra])
            let p := specOver.map ((inlAlgHom V k k).comp o) ≫ ι
            have f T (v : T ⟶ _) := by simpa [-OverMorphism.ext_iff] using v ≫= h₀
            extract_as k6_v0
              choose v₀ hu using specOver.map_bijective.2.exists.1 (hι (Z 1 + p) (by simp [p, *]))
              extract_as k7_T
                choose T K using forall_imp_iff_exists_imp.1 (@_root_.id (∀ T, (v₀ T).snd = 0))
                let τ := algebraMap k _ (o T) - γ T
                use τ, by extract_as tau_zero simp +zetaDelta, fun A _ ψ _ C κ _ _ G s a ha ↦ ?_
                extract_as k8_points
                  have hk : ∀ s, (toUnit (specOver V V) ≫ e.torsionPoint (κ s)) ≫
                      ((D.β - b) ^ M.succ • 𝟙 y.groupScheme) = 0 := by
                    extract_as k8a_kill
                      intro s
                      clear * - κ hb
                      exact (κ s).rec (by simp_all)
                  choose x hx using fun s ↦ specOver.map_bijective.2.exists.1 (hι _ (hk s))
                  have Y : ∀ s, Spec.map (ofHom (x s : S →+* V)) ≫ ι.left = (e.torsionPoint (κ s)).left := by
                    extract_as k8b_left
                      intro s
                      clear * - hx
                      have h := congrArg Over.Hom.left (hx s)
                      rw [Over.comp_left, Over.comp_left, toUnit_left_eq, specOver_map_left] at h
                      exact @Eq.trans (Spec (of V) ⟶ _) _ _ _ h (spec_algebraMap_self_comp _)
                  clear hx hk
                  extract_as k9_inj
                    have hi : x.Injective := fun s t h ↦ κ.2 (Subtype.ext (e.injective (by simp [← Y, h])))
                    let ϖ j a := algebraMap V S (x j a) - a
                    have U a h := ((IsLocalHom.of_surjective π (⟨_, π.2 ·⟩)).1 (γ a) h).map G; let χ := G.comp γ.hom
                    extract_as k10_ideal
                      obtain ⟨⟨_, -, hJ⟩, _⟩ := exists_ideal_le_ker_iff_factors ζ[A].1 (ι ≫ ψ).1,
                        Finite.of_injective x hi, @IsClosedImmersion.spec_of_quotient_mk ⟨S⟩
                      extract_as k11_split
                        use fun υ u hz C' h ↦ ?_, ?_ <;> simp [← Y, w, ha, ↓eq_zero_iff_factors_zero_section]
                        · extract_as dvd_of_factor
                            choose c f using fun j ↦ show ∃ a, χ (ϖ j a) ∣ if ∀ a, φ (x j a) = o a then G τ else 1
                              by split; exacts [⟨T, by simp +zetaDelta [*]⟩, (not_forall.1 ‹_›).imp fun _ _ ↦
                              (U _ (by simpa [ϖ, W])).dvd]
                            simpa [prod_ite, Fintype.card_subtype, ← map_prod, show χ (∏ j, ϖ j (c j)) = 0 from
                              le_ker_iff_factors.2 ((ker_factors_of_torsionPoint e ψ (υ • 𝟙 _) (C' · · |>.rec fun i g ↦
                              ((le_ker_iff_factors (γ := x i)).1 (by simp [prod_eq_zero (mem_univ i), ϖ])).imp (by simp_all
                              [← assoc, map_smul])) _ h).imp fun _ h ↦ (cancel_mono ι.1).1 (by simpa [w, ha, hz, χ] using
                              h)) (Submodule.mem_span_singleton_self _)] using! univ.prod_dvd_prod_of_dvd _ _ (fun _ ↦ f ·)
                        extract_as zero_of_dvd
                          refine fun hC h0 ↦ (hJ χ).1 fun a ha ↦ zero_dvd_iff.1 (h0 ▸ univ.induction_on (motive := fun s ↦
                            ∀ a, (∀ j ∈ s, x j.1 a = 0) → _ ^ #s ∣ χ a) (by simp) (fun j s n ih a h ↦ ?_) a
                            fun j _ ↦ by exact (hJ _).2 (hC j) ha)
                          extract_as induction_step
                            choose ρ H u using by simpa [mem_colon, Ideal.mem_span_singleton] using
                              (exists_mem_colon_of_tangent
                              (o := o) (I := .span {ϖ j T}) (AlgHom.ext j.2) (by simp [ϖ]) fun v l n ↦ by
                              choose a h using H (c • (specOver.map v ≫ ι - p)) (by simp [p, l])
                              rw [← hs, smul_smul, mul_comm, eq_sub_of_add_eq' hc, ← add_left_inj, ← comp_add, ← hu] at h
                              simp [by simpa [mul_smul, smul_sub, f, p, sub_add] using h, ϖ] at n ⊢
                              tauto)
                            choose b e using H a (by simp [h])
                            erw [← (U ρ (by simpa)).dvd_mul_left, ← χ.map_mul, e]
                            simpa [n] using mul_dvd_mul (by simp +zetaDelta [j.2, W]) (ih b fun i f ↦ by_contra
                              fun hc ↦ n (j.ext (hi (by ext c; simpa [ϖ, h, f, hc, ne_zero_of_map (i.2 _ ▸ u)]
                              using (map_dvd (x i) (e ▸ mul_dvd_mul_right (H (ϖ j c) (by simp [ϖ])) b)))) ▸ f :))

end Split

run_cmd ktime `exists_lie_line
run_cmd ktime `exists_ker_parameter
run_cmd ktimeAll `Split

example : @Split.exists_lie_line = @exists_lie_line := rfl
example : @Split.exists_ker_parameter = @exists_ker_parameter := rfl

#print axioms exists_lie_line
#print axioms Split.exists_lie_line
#print axioms exists_ker_parameter
#print axioms Split.exists_ker_parameter

