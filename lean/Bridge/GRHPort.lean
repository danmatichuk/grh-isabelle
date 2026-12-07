import GRHBridge

/-!
# Monomorphic wrappers for porting `GRHBridge.nonvanishingElementary`

The CIC checker cannot handle type classes or universe-polymorphic constants in the statements
it ports. This file wraps the operations of `ℕ`, `ℝ` and `ℂ` used by
`GRHBridge.NonvanishingElementary` in monomorphic constants (`GRHPort.*`), states their basic
facts over the wrappers only, and restates the theorem over the wrappers
(`Port.GRHBridge.nonvanishingElementary`, proved by definitional equality).

The statements of all theorems here mention only the `GRHPort.*` constants and `Nat`, `Nat.zero`,
`Nat.succ`, `Real`, `Complex`, `Eq`, `And`, `Or`, `Iff`, `Exists`, `False`; this is checked at the
end of the file.
-/

namespace GRHPort

/-! ### ℕ -/

def nadd (n m : ℕ) : ℕ := n + m
def nmul (n m : ℕ) : ℕ := n * m
def nle (n m : ℕ) : Prop := n ≤ m
def nlt (n m : ℕ) : Prop := n < m
def ncoprime (a n : ℕ) : Prop := Nat.Coprime a n

theorem nadd_zero (n : ℕ) : nadd n Nat.zero = n := rfl
theorem nadd_succ (n m : ℕ) : nadd n (Nat.succ m) = Nat.succ (nadd n m) := rfl
theorem nmul_zero (n : ℕ) : nmul n Nat.zero = Nat.zero := rfl
theorem nmul_succ (n m : ℕ) : nmul n (Nat.succ m) = nadd (nmul n m) n := rfl
theorem nle_refl (n : ℕ) : nle n n := Nat.le_refl n
theorem nle_step (n m : ℕ) : nle n m → nle n (Nat.succ m) := Nat.le_succ_of_le
theorem nle_zero (n : ℕ) : nle n Nat.zero → n = Nat.zero := Nat.eq_zero_of_le_zero
theorem nle_succ (n m : ℕ) : nle n (Nat.succ m) → nle n m ∨ n = Nat.succ m :=
  Nat.le_or_eq_of_le_succ
theorem nlt_dest (n m : ℕ) : nlt n m → nle (Nat.succ n) m := id
theorem nlt_intro (n m : ℕ) : nle (Nat.succ n) m → nlt n m := id
theorem ncoprime_iff (a n : ℕ) : ncoprime a n ↔
    ∀ d : ℕ, (∃ c, a = nmul d c) → (∃ c, n = nmul d c) → d = Nat.succ Nat.zero :=
  ⟨fun h _ ha hn => Nat.dvd_one.mp (h ▸ Nat.dvd_gcd ha hn),
   fun h => h _ (Nat.gcd_dvd_left a n) (Nat.gcd_dvd_right a n)⟩

/-! ### ℝ -/

noncomputable def rzero : ℝ := 0
noncomputable def rone : ℝ := 1
noncomputable def radd (x y : ℝ) : ℝ := x + y
noncomputable def rmul (x y : ℝ) : ℝ := x * y
noncomputable def rneg (x : ℝ) : ℝ := -x
noncomputable def rinv (x : ℝ) : ℝ := x⁻¹
def rlt (x y : ℝ) : Prop := x < y
def rle (x y : ℝ) : Prop := x ≤ y
noncomputable def rofnat (n : ℕ) : ℝ := (n : ℝ)

theorem radd_assoc (a b c : ℝ) : radd (radd a b) c = radd a (radd b c) := add_assoc a b c
theorem radd_comm (a b : ℝ) : radd a b = radd b a := add_comm a b
theorem rzero_add (a : ℝ) : radd rzero a = a := zero_add a
theorem rneg_add (a : ℝ) : radd (rneg a) a = rzero := neg_add_cancel a
theorem rmul_assoc (a b c : ℝ) : rmul (rmul a b) c = rmul a (rmul b c) := mul_assoc a b c
theorem rmul_comm (a b : ℝ) : rmul a b = rmul b a := mul_comm a b
theorem rone_mul (a : ℝ) : rmul rone a = a := one_mul a
theorem radd_mul (a b c : ℝ) : rmul (radd a b) c = radd (rmul a c) (rmul b c) := add_mul a b c
theorem rzero_ne_one : rzero = rone → False := zero_ne_one
theorem rinv_mul (a : ℝ) : (a = rzero → False) → rmul (rinv a) a = rone :=
  fun h => inv_mul_cancel₀ h
theorem rinv_zero : rinv rzero = rzero := inv_zero
theorem rle_refl (a : ℝ) : rle a a := le_refl a
theorem rle_trans (a b c : ℝ) : rle a b → rle b c → rle a c := le_trans
theorem rle_antisymm (a b : ℝ) : rle a b → rle b a → a = b := le_antisymm
theorem rle_total (a b : ℝ) : rle a b ∨ rle b a := le_total a b
theorem rlt_iff (a b : ℝ) : rlt a b ↔ rle a b ∧ (rle b a → False) := lt_iff_le_not_ge
theorem radd_le_add (a b c : ℝ) : rle a b → rle (radd c a) (radd c b) :=
  fun h => add_le_add (le_refl c) h
theorem rmul_lt_mul (a b c : ℝ) : rlt a b → rlt rzero c → rlt (rmul c a) (rmul c b) :=
  fun h hc => mul_lt_mul_of_pos_left h hc
theorem rofnat_zero : rofnat Nat.zero = rzero := Nat.cast_zero
theorem rofnat_succ (n : ℕ) : rofnat (Nat.succ n) = radd (rofnat n) rone := Nat.cast_succ n
theorem rarch (x : ℝ) : ∃ n : ℕ, rle x (rofnat n) := exists_nat_ge x
theorem rseq_complete (f : ℕ → ℝ)
    (h : ∀ e : ℝ, rlt rzero e → ∃ N : ℕ, ∀ m : ℕ, nle N m → ∀ n : ℕ, nle N n →
      rlt (radd (f m) (rneg (f n))) e ∧ rlt (radd (f n) (rneg (f m))) e) :
    ∃ l : ℝ, ∀ e : ℝ, rlt rzero e → ∃ N : ℕ, ∀ n : ℕ, nle N n →
      rlt (radd (f n) (rneg l)) e ∧ rlt (radd l (rneg (f n))) e := by
  have hc : CauchySeq f := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff, sub_eq_add_neg, sub_eq_add_neg]
    exact hN m hm n hn
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [Real.dist_eq, abs_sub_lt_iff, sub_eq_add_neg, sub_eq_add_neg] at this
  exact this

/-! ### ℂ -/

noncomputable def czero : ℂ := 0
noncomputable def cone : ℂ := 1
noncomputable def cadd (z w : ℂ) : ℂ := z + w
noncomputable def cmul (z w : ℂ) : ℂ := z * w
noncomputable def cneg (z : ℂ) : ℂ := -z
noncomputable def csub (z w : ℂ) : ℂ := z - w
noncomputable def cinv (z : ℂ) : ℂ := z⁻¹
noncomputable def cre (z : ℂ) : ℝ := z.re
noncomputable def cim (z : ℂ) : ℝ := z.im
noncomputable def cofnat (n : ℕ) : ℂ := (n : ℂ)

theorem cadd_assoc (a b c : ℂ) : cadd (cadd a b) c = cadd a (cadd b c) := add_assoc a b c
theorem cadd_comm (a b : ℂ) : cadd a b = cadd b a := add_comm a b
theorem czero_add (a : ℂ) : cadd czero a = a := zero_add a
theorem cneg_add (a : ℂ) : cadd (cneg a) a = czero := neg_add_cancel a
theorem cmul_assoc (a b c : ℂ) : cmul (cmul a b) c = cmul a (cmul b c) := mul_assoc a b c
theorem cmul_comm (a b : ℂ) : cmul a b = cmul b a := mul_comm a b
theorem cone_mul (a : ℂ) : cmul cone a = a := one_mul a
theorem cadd_mul (a b c : ℂ) : cmul (cadd a b) c = cadd (cmul a c) (cmul b c) := add_mul a b c
theorem czero_ne_one : czero = cone → False := zero_ne_one
theorem cinv_mul (a : ℂ) : (a = czero → False) → cmul (cinv a) a = cone :=
  fun h => inv_mul_cancel₀ h
theorem cinv_zero : cinv czero = czero := inv_zero
theorem csub_eq (z w : ℂ) : csub z w = cadd z (cneg w) := sub_eq_add_neg z w
theorem cofnat_zero : cofnat Nat.zero = czero := Nat.cast_zero
theorem cofnat_succ (n : ℕ) : cofnat (Nat.succ n) = cadd (cofnat n) cone := Nat.cast_succ n
theorem cext (z w : ℂ) : cre z = cre w → cim z = cim w → z = w := Complex.ext
theorem cmk (a b : ℝ) : ∃ z : ℂ, cre z = a ∧ cim z = b := ⟨⟨a, b⟩, rfl, rfl⟩
theorem cadd_re (z w : ℂ) : cre (cadd z w) = radd (cre z) (cre w) := Complex.add_re z w
theorem cadd_im (z w : ℂ) : cim (cadd z w) = radd (cim z) (cim w) := Complex.add_im z w
theorem cmul_re (z w : ℂ) :
    cre (cmul z w) = radd (rmul (cre z) (cre w)) (rneg (rmul (cim z) (cim w))) :=
  (Complex.mul_re z w).trans (sub_eq_add_neg _ _)
theorem cmul_im (z w : ℂ) : cim (cmul z w) = radd (rmul (cre z) (cim w)) (rmul (cim z) (cre w)) :=
  Complex.mul_im z w
theorem cone_re : cre cone = rone := Complex.one_re
theorem cone_im : cim cone = rzero := Complex.one_im

/-! ### Partial sums -/

noncomputable def psum (f : ℕ → ℂ) (m : ℕ) : ℂ := GRHBridge.psum f m
theorem psum_zero (f : ℕ → ℂ) : psum f Nat.zero = czero := rfl
theorem psum_succ (f : ℕ → ℂ) (m : ℕ) : psum f (Nat.succ m) = cadd (psum f m) (f m) := rfl

end GRHPort

/-! ### The theorem over the wrappers -/

local notation "nsq'" z:max => GRHPort.radd (GRHPort.rmul (GRHPort.cre z) (GRHPort.cre z))
                                             (GRHPort.rmul (GRHPort.cim z) (GRHPort.cim z))
-- The operations of `ℕ` are written with their namespace: inside `Port.GRHBridge` a plain `nadd` would
-- be `Port.nadd` wherever the checker's `Ops.lean` is imported (as it is in a cone export).
open GRHPort in
theorem Port.GRHBridge.nonvanishingElementary :
    ∀ P : ℕ → ℂ → ℂ,
      ((∀ (k : ℕ) (s t : ℂ), P k (cadd s t) = cmul (P k s) (P k t)) ∧ (∀ k : ℕ, P k cone = cofnat k) ∧
       (∀ (k : ℕ) (s : ℂ), cim s = rzero → cim (P k s) = rzero) ∧
       (∀ k : ℕ, ∃ D : ℂ, ∀ e : ℝ, rlt rzero e → ∃ d : ℝ, rlt rzero d ∧ ∀ h : ℂ, rlt (nsq' h) d →
          rle (nsq' (csub (csub (P k (cadd czero h)) (P k czero)) (cmul D h))) (rmul e (nsq' h)))) →
    ∀ (n : ℕ) (χ : ℕ → ℂ) (F : ℂ → ℂ),
      (GRHPort.nlt Nat.zero n ∧ χ (Nat.succ Nat.zero) = cone ∧ (∀ a b : ℕ, χ (GRHPort.nmul a b) = cmul (χ a) (χ b)) ∧
       (∀ a : ℕ, χ (GRHPort.nadd a n) = χ a) ∧ (∀ a : ℕ, χ a = czero ↔ (ncoprime a n → False))) →
      (∀ s : ℂ, rlt rone (cre s) → ∀ e : ℝ, rlt rzero e → ∃ N : ℕ, ∀ m : ℕ, GRHPort.nle N m →
          rlt (nsq' (csub (psum (fun k => cmul (χ k) (P k (cneg s))) m) (F s))) e) →
      (∀ s : ℂ, (∃ k : ℕ, ncoprime k n ∧ (χ k = cone → False)) ∨ (s = cone → False) →
          ∃ D : ℂ, ∀ e : ℝ, rlt rzero e → ∃ d : ℝ, rlt rzero d ∧ ∀ h : ℂ, rlt (nsq' h) d →
            rle (nsq' (csub (csub (F (cadd s h)) (F s)) (cmul D h))) (rmul e (nsq' h))) →
      ∀ s : ℂ, rlt rone (radd (cre s) (cre s)) →
        (∃ k : ℕ, ncoprime k n ∧ (χ k = cone → False)) ∨ (s = cone → False) → F s = czero → False :=
  _root_.GRHBridge.nonvanishingElementary

/-! ### Insurance: the notions of `GRHBridge` over the wrappers -/

namespace GRHPort

/-- `GRHBridge.nsq` over the wrappers. -/
noncomputable def nsq (z : ℂ) : ℝ := radd (rmul (cre z) (cre z)) (rmul (cim z) (cim z))

/-- `GRHBridge.ElemSums` over the wrappers. -/
def ElemSums (f : ℕ → ℂ) (l : ℂ) : Prop :=
  ∀ e : ℝ, rlt rzero e → ∃ N : ℕ, ∀ m : ℕ, nle N m → rlt (nsq (csub (psum f m) l)) e

/-- `GRHBridge.ElemDifferentiableAt` over the wrappers. -/
def ElemDifferentiableAt (F : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ D : ℂ, ∀ e : ℝ, rlt rzero e → ∃ d : ℝ, rlt rzero d ∧
    ∀ h : ℂ, rlt (nsq h) d → rle (nsq (csub (csub (F (cadd z h)) (F z)) (cmul D h))) (rmul e (nsq h))

/-- `GRHBridge.ElemCharacter` over the wrappers. -/
def ElemCharacter (n : ℕ) (χ : ℕ → ℂ) : Prop :=
  nlt Nat.zero n ∧ χ (Nat.succ Nat.zero) = cone ∧ (∀ a b : ℕ, χ (nmul a b) = cmul (χ a) (χ b)) ∧
    (∀ a : ℕ, χ (nadd a n) = χ a) ∧ (∀ a : ℕ, χ a = czero ↔ (ncoprime a n → False))

/-- `GRHBridge.NonPrincipal` over the wrappers. -/
def NonPrincipal (n : ℕ) (χ : ℕ → ℂ) : Prop :=
  ∃ k : ℕ, ncoprime k n ∧ (χ k = cone → False)

/-- `GRHBridge.ElemPower` over the wrappers. -/
def ElemPower (P : ℕ → ℂ → ℂ) : Prop :=
  (∀ (k : ℕ) (s t : ℂ), P k (cadd s t) = cmul (P k s) (P k t)) ∧ (∀ k : ℕ, P k cone = cofnat k) ∧
    (∀ (k : ℕ) (s : ℂ), cim s = rzero → cim (P k s) = rzero) ∧
    (∀ k : ℕ, ElemDifferentiableAt (P k) czero)

/-- `GRHBridge.NonvanishingElementary` over the wrappers. -/
def NonvanishingElementary : Prop :=
  ∀ P : ℕ → ℂ → ℂ, ElemPower P →
  ∀ (n : ℕ) (χ : ℕ → ℂ) (F : ℂ → ℂ), ElemCharacter n χ →
    (∀ s : ℂ, rlt rone (cre s) → ElemSums (fun k => cmul (χ k) (P k (cneg s))) (F s)) →
    (∀ s : ℂ, NonPrincipal n χ ∨ (s = cone → False) → ElemDifferentiableAt F s) →
    ∀ s : ℂ, rlt rone (radd (cre s) (cre s)) → NonPrincipal n χ ∨ (s = cone → False) →
      F s = czero → False

theorem nsq_eq (z : ℂ) : nsq z = radd (rmul (cre z) (cre z)) (rmul (cim z) (cim z)) := rfl

theorem ElemSums_iff (f : ℕ → ℂ) (l : ℂ) : ElemSums f l ↔
    ∀ e : ℝ, rlt rzero e → ∃ N : ℕ, ∀ m : ℕ, nle N m → rlt (nsq (csub (psum f m) l)) e :=
  Iff.rfl

theorem ElemDifferentiableAt_iff (F : ℂ → ℂ) (z : ℂ) : ElemDifferentiableAt F z ↔
    ∃ D : ℂ, ∀ e : ℝ, rlt rzero e → ∃ d : ℝ, rlt rzero d ∧
      ∀ h : ℂ, rlt (nsq h) d →
        rle (nsq (csub (csub (F (cadd z h)) (F z)) (cmul D h))) (rmul e (nsq h)) :=
  Iff.rfl

theorem ElemCharacter_iff (n : ℕ) (χ : ℕ → ℂ) : ElemCharacter n χ ↔
    nlt Nat.zero n ∧ χ (Nat.succ Nat.zero) = cone ∧ (∀ a b : ℕ, χ (nmul a b) = cmul (χ a) (χ b)) ∧
      (∀ a : ℕ, χ (nadd a n) = χ a) ∧ (∀ a : ℕ, χ a = czero ↔ (ncoprime a n → False)) :=
  Iff.rfl

theorem NonPrincipal_iff (n : ℕ) (χ : ℕ → ℂ) : NonPrincipal n χ ↔
    ∃ k : ℕ, ncoprime k n ∧ (χ k = cone → False) :=
  Iff.rfl

theorem ElemPower_iff (P : ℕ → ℂ → ℂ) : ElemPower P ↔
    (∀ (k : ℕ) (s t : ℂ), P k (cadd s t) = cmul (P k s) (P k t)) ∧ (∀ k : ℕ, P k cone = cofnat k) ∧
      (∀ (k : ℕ) (s : ℂ), cim s = rzero → cim (P k s) = rzero) ∧
      (∀ k : ℕ, ElemDifferentiableAt (P k) czero) :=
  Iff.rfl

theorem NonvanishingElementary_iff : NonvanishingElementary ↔
    ∀ P : ℕ → ℂ → ℂ, ElemPower P →
    ∀ (n : ℕ) (χ : ℕ → ℂ) (F : ℂ → ℂ), ElemCharacter n χ →
      (∀ s : ℂ, rlt rone (cre s) → ElemSums (fun k => cmul (χ k) (P k (cneg s))) (F s)) →
      (∀ s : ℂ, NonPrincipal n χ ∨ (s = cone → False) → ElemDifferentiableAt F s) →
      ∀ s : ℂ, rlt rone (radd (cre s) (cre s)) → NonPrincipal n χ ∨ (s = cone → False) →
        F s = czero → False :=
  Iff.rfl

theorem nonvanishingElementary' : NonvanishingElementary :=
  _root_.GRHBridge.nonvanishingElementary

end GRHPort

/-! ### Checks -/

-- The statements mention only the allowed constants.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name :=
    [``Nat, ``Nat.zero, ``Nat.succ, ``Real, ``Complex, ``Eq, ``And, ``Or, ``Iff, ``Exists, ``False]
  let isOk (c : Name) : Bool := allowed.contains c || (`GRHPort).isPrefixOf c
  -- the theorems of this file in `GRHPort`, without generated equation lemmas
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₂.toList do
    if let .thmInfo _ := ci then
      let gen := match n with
        | .str _ s => s.startsWith "eq_" || s == "eq_def"
        | _ => true
      if (`GRHPort).isPrefixOf n && !n.isInternalDetail && !gen then
        names := names.push n
  names := names.qsort Name.lt |>.push `Port.GRHBridge.nonvanishingElementary
  let mut bad : Array (Name × Name) := #[]
  for n in names do
    let some ci := env.find? n | throwError "missing {n}"
    for c in ci.type.getUsedConstants do
      unless isOk c do bad := bad.push (n, c)
  logInfo m!"checked {names.size} theorems: {names.toList}"
  unless bad.isEmpty do
    throwError "disallowed constants in statements: {bad.toList}"

#print axioms Port.GRHBridge.nonvanishingElementary
#print axioms GRHPort.nonvanishingElementary'
