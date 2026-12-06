import Main

/-!
# The bridge statement

`GRHBridge.nonvanishingElementary` restates `LFunction_ne_zero_of_half_lt_re` (`New.grh`, the
non-vanishing of Dirichlet L-functions in `Re s > 1/2`) with a minimal vocabulary, for porting to
Isabelle/HOL through the CIC checker. The statement quantifies over

* the character, as a function `χ : ℕ → ℂ` with the properties of a Dirichlet character
  (`ElemCharacter`), instead of `DirichletCharacter ℂ N = MulChar (ZMod N) ℂ`;
* the L-function, as any `F : ℂ → ℂ` that sums the Dirichlet series for `Re s > 1` and is
  differentiable where `LFunction` is, instead of naming `LFunction` (Mellin transforms);
* the powers `k ^ s`, as any `P : ℕ → ℂ → ℂ` with the properties that pin them down
  (`ElemPower`), instead of naming `cpow`, `exp`, `log`.

Convergence and differentiability are written with field operations, `re`, `im` and the order of
`ℝ` only (`ElemSums`, `ElemDifferentiableAt`): no topology, no division, no `if`, no `Finset`.
The constants left in the statement: `ℕ` with `+`, `*`, `≤`, `Nat.Coprime`; `ℝ` with `0`, `1`, `+`,
`*`, `<`, `≤`; `ℂ` with `0`, `1`, `+`, `-` (binary and unary), `*`, `re`, `im` and the cast from `ℕ`.

The Isabelle counterpart is `dirichlet_L_nonvanishing_elementary` in
`grh-isabelle/Statement/Bridge_Uniqueness.thy`.
-/

namespace GRHBridge

open Complex Filter Topology Asymptotics

/-- The squared modulus, `Complex.normSq` spelled out. -/
def nsq (z : ℂ) : ℝ := z.re * z.re + z.im * z.im

/-- Partial sums `∑_{k < m} f k`, by recursion. -/
def psum (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => psum f m + f m

/-- `f` sums to `l`. -/
def ElemSums (f : ℕ → ℂ) (l : ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → nsq (psum f m - l) < e

/-- `F` is complex differentiable at `z`. -/
def ElemDifferentiableAt (F : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ D : ℂ, ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
    ∀ h : ℂ, nsq h < d → nsq (F (z + h) - F z - D * h) ≤ e * nsq h

/-- `χ` is a Dirichlet character modulo `n` (as a function on `ℕ`). -/
def ElemCharacter (n : ℕ) (χ : ℕ → ℂ) : Prop :=
  0 < n ∧ χ 1 = 1 ∧ (∀ a b, χ (a * b) = χ a * χ b) ∧ (∀ a, χ (a + n) = χ a) ∧
    (∀ a, χ a = 0 ↔ ¬ Nat.Coprime a n)

/-- `χ` is not the principal character modulo `n`. -/
def NonPrincipal (n : ℕ) (χ : ℕ → ℂ) : Prop :=
  ∃ k, Nat.Coprime k n ∧ χ k ≠ 1

/-- `P k s` behaves as `k ^ s`: these properties determine it for `k ≥ 1` (`ElemPower.eq_cpow`),
and force `P 0 = 0`. -/
def ElemPower (P : ℕ → ℂ → ℂ) : Prop :=
  (∀ k s t, P k (s + t) = P k s * P k t) ∧ (∀ k : ℕ, P k 1 = k) ∧
    (∀ k s, s.im = 0 → (P k s).im = 0) ∧ (∀ k, ElemDifferentiableAt (P k) 0)

/-- The non-vanishing of Dirichlet L-functions in `Re s > 1/2`, in elementary form. -/
def NonvanishingElementary : Prop :=
  ∀ P : ℕ → ℂ → ℂ, ElemPower P →
  ∀ (n : ℕ) (χ : ℕ → ℂ) (F : ℂ → ℂ), ElemCharacter n χ →
    (∀ s : ℂ, 1 < s.re → ElemSums (fun k => χ k * P k (-s)) (F s)) →
    (∀ s : ℂ, NonPrincipal n χ ∨ s ≠ 1 → ElemDifferentiableAt F s) →
    ∀ s : ℂ, 1 < s.re + s.re → NonPrincipal n χ ∨ s ≠ 1 → F s ≠ 0

/-! ### The elementary notions and Mathlib's -/

lemma nsq_eq (z : ℂ) : nsq z = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, nsq]

lemma psum_eq (f : ℕ → ℂ) (m : ℕ) : psum f m = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp [psum]
  | succ m ih => simp [psum, Finset.sum_range_succ, ih]

lemma ElemSums.tendsto {f : ℕ → ℂ} {l : ℂ} (h : ElemSums f l) :
    Tendsto (fun m => ∑ k ∈ Finset.range m, f k) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have := hN m hm
  rw [nsq_eq, ← psum_eq] at *
  rw [dist_eq_norm]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 this

lemma ElemDifferentiableAt.hasDerivAt {F : ℂ → ℂ} {z : ℂ} (h : ElemDifferentiableAt F z) :
    ∃ D, HasDerivAt F D z := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D, hasDerivAt_iff_isLittleO_nhds_zero.2 (isLittleO_iff.2 fun c hc => ?_)⟩
  obtain ⟨d, hd, H⟩ := hD (c ^ 2) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.sqrt_pos.2 hd)] with h hh
  have h1 : nsq h < d := by
    rw [nsq_eq]
    rw [Metric.mem_ball, dist_zero_right] at hh
    calc ‖h‖ ^ 2 < Real.sqrt d ^ 2 := by gcongr
      _ = d := Real.sq_sqrt hd.le
  have h2 := H h h1
  rw [nsq_eq, nsq_eq, smul_eq_mul] at *
  rw [mul_comm h D]
  have : ‖F (z + h) - F z - D * h‖ ^ 2 ≤ (c * ‖h‖) ^ 2 := by rw [mul_pow]; exact h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

lemma ElemDifferentiableAt.differentiableAt {F : ℂ → ℂ} {z : ℂ} (h : ElemDifferentiableAt F z) :
    DifferentiableAt ℂ F z :=
  let ⟨_, hD⟩ := h.hasDerivAt; hD.differentiableAt

/-! ### `ElemPower` determines the powers -/

lemma ElemPower.zero {P : ℕ → ℂ → ℂ} (hP : ElemPower P) (s : ℂ) : P 0 s = 0 := by
  have := hP.1 0 (s - 1) 1
  rw [sub_add_cancel, hP.2.1 0, Nat.cast_zero, mul_zero] at this
  exact this

lemma ElemPower.eq_cpow {P : ℕ → ℂ → ℂ} (hP : ElemPower P) {k : ℕ} (hk : 0 < k) (s : ℂ) :
    P k s = (k : ℂ) ^ s := by
  obtain ⟨hmul, hone, hreal, hdiff⟩ := hP
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  -- `P k 0 = 1`
  have h0 : P k 0 = 1 := by
    have := hmul k 1 0
    rw [add_zero, hone k] at this
    exact (mul_eq_left₀ hk0).1 this.symm
  obtain ⟨D, hD⟩ := (hdiff k).hasDerivAt
  -- the derivative everywhere
  have hD' : ∀ w, HasDerivAt (P k) (P k w * D) w := by
    intro w
    have : HasDerivAt (fun v => P k (v - w)) D w := by
      have h' : HasDerivAt (P k) D (w - w) := by rwa [sub_self]
      exact h'.comp_sub_const w w
    convert this.const_mul (P k w) using 1
    funext v; rw [← hmul, add_sub_cancel]
  -- `P k w * exp (-(D * w))` is constant
  have hg : ∀ w, HasDerivAt (fun v => P k v * exp (-(D * v))) 0 w := by
    intro w
    have h1 : HasDerivAt (fun v => exp (-(D * v))) (exp (-(D * w)) * (-D)) w := by
      have := ((hasDerivAt_id w).const_mul D).neg.cexp
      simpa using this
    have := (hD' w).mul h1
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun w => (hg w).differentiableAt)
    (fun w => (hg w).deriv)
  have hexp : ∀ w, P k w = exp (D * w) := by
    intro w
    have := hconst w 0
    simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one, h0] at this
    calc P k w = P k w * exp (-(D * w)) * exp (D * w) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = exp (D * w) := by rw [this, one_mul]
  -- `D` is real
  have hDim : D.im = 0 := by
    by_contra hne
    have := hreal k (((Real.pi / 2) / D.im : ℝ) : ℂ) (Complex.ofReal_im _)
    rw [hexp, Complex.exp_im] at this
    have hi : (D * (((Real.pi / 2) / D.im : ℝ) : ℂ)).im = Real.pi / 2 := by
      simp [Complex.mul_im]; field_simp
    rw [hi, Real.sin_pi_div_two, mul_one] at this
    exact (Real.exp_pos _).ne' this
  have hDre : D = (Real.log k : ℂ) := by
    have h1 := hexp 1
    rw [hone, mul_one] at h1
    have hDeq : D = (D.re : ℂ) := Complex.ext rfl (by simp [hDim])
    rw [hDeq, ← Complex.ofReal_exp] at h1
    have h2 : Real.exp D.re = k := by exact_mod_cast h1.symm
    rw [hDeq, ← h2, Real.log_exp]
  rw [hexp, hDre, Complex.ofReal_log (Nat.cast_nonneg k), Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero hk0]

/-! ### The character -/

section Character

variable {n : ℕ} {χ : ℕ → ℂ}

lemma ElemCharacter.periodic (hχ : ElemCharacter n χ) (a q : ℕ) : χ (a + n * q) = χ a := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hχ.2.2.2.1, ih]

lemma ElemCharacter.mod (hχ : ElemCharacter n χ) (a : ℕ) : χ (a % n) = χ a := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  rw [hχ.periodic]

/-- The Dirichlet character that `χ` describes. -/
noncomputable def ElemCharacter.toDirichlet (hχ : ElemCharacter n χ) : DirichletCharacter ℂ n where
  toFun a := χ a.val
  map_one' := by
    have : NeZero n := ⟨hχ.1.ne'⟩
    rw [ZMod.val_one_eq_one_mod, hχ.mod, hχ.2.1]
  map_mul' a b := by
    rw [ZMod.val_mul, hχ.mod, hχ.2.2.1]
  map_nonunit' a ha := by
    have : NeZero n := ⟨hχ.1.ne'⟩
    rw [hχ.2.2.2.2]
    intro hc
    apply ha
    rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.isUnit_iff_coprime _ _).2 hc

lemma ElemCharacter.toDirichlet_natCast (hχ : ElemCharacter n χ) (k : ℕ) :
    hχ.toDirichlet (k : ZMod n) = χ k := by
  show χ (k : ZMod n).val = χ k
  rw [ZMod.val_natCast, hχ.mod]

lemma ElemCharacter.toDirichlet_eq_one_iff (hχ : ElemCharacter n χ) :
    hχ.toDirichlet = 1 ↔ ¬ NonPrincipal n χ := by
  have : NeZero n := ⟨hχ.1.ne'⟩
  rw [MulChar.eq_one_iff]
  constructor
  · rintro h ⟨k, hk, hne⟩
    apply hne
    have := h (ZMod.unitOfCoprime k hk)
    rwa [ZMod.coe_unitOfCoprime, hχ.toDirichlet_natCast] at this
  · intro h u
    have hc := ZMod.val_coe_unit_coprime u
    rw [← ZMod.natCast_zmod_val (u : ZMod n), hχ.toDirichlet_natCast]
    by_contra hne
    exact h ⟨_, hc, hne⟩

end Character

/-! ### The proof -/

theorem nonvanishingElementary : NonvanishingElementary := by
  intro P hP n χ F hχ hsum hdiff s hs hnp
  have : NeZero n := ⟨hχ.1.ne'⟩
  set ψ := hχ.toDirichlet with hψ
  have hψ1 : ψ ≠ 1 ↔ NonPrincipal n χ := by
    rw [Ne, hχ.toDirichlet_eq_one_iff, not_not]
  -- `F` is the L-function for `Re s > 1`
  have key : ∀ z : ℂ, 1 < z.re → F z = DirichletCharacter.LFunction ψ z := by
    intro z hz
    have hterm : (fun k => χ k * P k (-z)) = LSeries.term (fun k => ψ k) z := by
      funext k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hP.zero]
      · rw [LSeries.term_of_ne_zero hk.ne', hP.eq_cpow hk, Complex.cpow_neg,
          hχ.toDirichlet_natCast, div_eq_mul_inv]
    have h1 := (hsum z hz).tendsto
    rw [hterm] at h1
    have h2 := (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hz).LSeriesHasSum
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hz]
    exact tendsto_nhds_unique h1 h2.tendsto_sum_nat
  -- the identity theorem on `U`
  set U : Set ℂ := {z | NonPrincipal n χ ∨ z ≠ 1} with hU
  have hUo : IsOpen U := by
    by_cases h : NonPrincipal n χ
    · simp [hU, h]
    · have : U = {1}ᶜ := by ext z; simp [hU, h]
      rw [this]
      exact isOpen_compl_singleton
  have hUc : IsPreconnected U := by
    by_cases h : NonPrincipal n χ
    · simpa [hU, h] using isPreconnected_univ
    · have : U = {1}ᶜ := by ext z; simp [hU, h]
      rw [this]
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ _).isPreconnected
      rw [Complex.rank_real_complex]
      exact Nat.one_lt_ofNat
  have hF : AnalyticOnNhd ℂ F U :=
    (analyticOnNhd_iff_differentiableOn hUo).2 fun z hz =>
      (hdiff z hz).differentiableAt.differentiableWithinAt
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) U :=
    (analyticOnNhd_iff_differentiableOn hUo).2 fun z hz =>
      (DirichletCharacter.differentiableAt_LFunction ψ z
        (hz.symm.imp_right hψ1.2)).differentiableWithinAt
  have h2U : (2 : ℂ) ∈ U := Or.inr (by norm_num)
  have hev : F =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction ψ := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hL hUc h2U hev
  rw [heq hnp]
  exact LFunction_ne_zero_of_half_lt_re n ψ s (by linarith) (hnp.imp_left hψ1.2)

end GRHBridge

#print axioms GRHBridge.nonvanishingElementary
