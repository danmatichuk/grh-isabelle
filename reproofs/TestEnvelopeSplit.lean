import Lib.Cohomology.Etale.TestEnvelope

/-! Re-proof of `Envelope.exists_functorial_test` (src/Lib/Cohomology/Etale/TestEnvelope.lean)
without the inductive type `Envelope.SolutionName`, whose recursive argument lies under a
dependent function. The formal names of solutions are built here on Mathlib's `WType`: a node
holds the non-recursive data (o, n, P) and its children are indexed by `Σ k, Fin (n k)`. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open CategoryTheory Classical CommRingCat MvPolynomial Ideal.Quotient

namespace Split.Envelope

open _root_.Envelope (IsSolution IsSolutionClosed IsSolutionClosed.isTest)

section names

variable (B : Type) [CommRing B]

/-- The non-recursive data of a formal solution name: an equation number o and, for every k,
a polynomial over B in n k variables. -/
structure SolutionNode where
  /-- the equation number -/
  o : ℕ
  /-- the number of variables of each coefficient -/
  n : ℕ → ℕ
  /-- the coefficients, as polynomials in the earlier names -/
  P : ∀ k, MvPolynomial (Fin (n k)) B

/-- Formal names for solutions over B (the counterpart of `Envelope.SolutionName`), as a W-type:
a node `SolutionNode` with one child for every variable `⟨k, i⟩` of its coefficients. -/
def SolutionName' : Type := WType fun a : SolutionNode B ↦ Σ k, Fin (a.n k)

variable {B}

/-- The constructor of `SolutionName'` (the counterpart of `Envelope.SolutionName.op`). -/
def op' (o : ℕ) (n : ℕ → ℕ) (P : ∀ k, MvPolynomial (Fin (n k)) B)
    (t : ∀ k, Fin (n k) → SolutionName' B) : SolutionName' B :=
  WType.mk ⟨o, n, P⟩ fun x ↦ t x.1 x.2

end names

variable {B V : Type} [CommRing B] [CommRing V]

/-- The value of a formal name under φ: B → V, a chosen solution (if any) of its equation, with
the coefficients evaluated at the values of the earlier names. -/
noncomputable def solValue (φ : B →+* V) : SolutionName' B → V :=
  WType.elim V fun x ↦ epsilon fun y ↦
    IsSolution (fun k ↦ (x.1.P k).eval₂ φ fun i ↦ x.2 ⟨k, i⟩) y x.1.o

lemma solValue_op' (φ : B →+* V) (o : ℕ) (n : ℕ → ℕ) (P : ∀ k, MvPolynomial (Fin (n k)) B)
    (t : ∀ k, Fin (n k) → SolutionName' B) :
    solValue φ (op' o n P t) =
      epsilon fun y ↦ IsSolution (fun k ↦ (P k).eval₂ φ fun i ↦ solValue φ (t k i)) y o :=
  rfl

/-- The counterpart of `Envelope.exists_isSolutionClosed` for `SolutionName'`: every ring map
φ: B → V extends to a ring map g from the polynomial ring over B on the formal names such that
the induced injection of its quotient by ker g into V satisfies `Envelope.IsSolutionClosed`. -/
lemma exists_isSolutionClosed' (φ : B →+* V) :
    ∃ g : MvPolynomial (SolutionName' B) B →+* V, g.comp C = φ ∧ IsSolutionClosed g.kerLift :=
  ⟨eval₂Hom φ (solValue φ), by simp, RingHom.kerLift_injective _,
    fun _ ↦ mk_surjective.comp_left.forall.2 fun a h ↦ by
    choose n t _ P e using (a · |>.exists_fin_rename)
    exact ⟨mk _ (X (op' _ n P t)), by
      simpa [e, eval₂_rename, Function.comp_def, solValue_op'] using epsilon_spec h⟩⟩

variable {J : Type}

/-- `Envelope.exists_functorial_test`, with the same statement, proved through
`Split.Envelope.exists_isSolutionClosed'`. -/
lemma exists_functorial_test (R : J → _) : ∃ E, ∃ θ : 𝟭 CommRingCat ⟶ E, (∀ A, IsTest (E A)) ∧
  ∀ o (A : TestRing) φ, ∃ ψ : _ ⟶ A.1, θ (R o) ≫ ψ =
  φ := let e {S} := Pi.evalRingHom fun x : Σ q : {q : Σ o, Ideal
    (MvPolynomial (SolutionName' (R o)) (R o)) // IsTest (_ ⧸ q.2)}, S ⟶ of (_ ⧸ q.1.2) ↦ _ ⧸ x.1.1.2
  ⟨.mk _ fun f ↦ ofHom (.pi (e ⟨_, f ≫ ·.2⟩)), .mk fun _ ↦ ofHom (.pi (·.2.1)),
        fun _ ↦ .pi (·.1.2), fun _ A φ ↦ (exists_isSolutionClosed' φ.1).elim fun g h ↦
    ⟨ofHom (g.kerLift.comp (e ⟨⟨⟨_, _⟩, h.2.isTest A.2⟩, ofHom (algebraMap ..)⟩)), hom_ext h.1⟩⟩

end Split.Envelope

namespace TestEnvelopeSplit.Aux

open Lean Elab Command

/-- Follows the constants used by the types and values of `roots`, through every constant
declared in the current file or in a module of `ownMods`, and fails if a constant reached has
`Envelope.SolutionName` as a name prefix or is in `forbidden`. -/
def checkNoSolutionName (roots : List Name) (ownMods : List Name) (forbidden : List Name) :
    CommandElabM Unit := do
  let env ← getEnv
  let isOwn (n : Name) : Bool :=
    env.constants.map₂.contains n ||
      match env.getModuleIdxFor? n with
      | some i => ownMods.contains (env.header.moduleNames[i.toNat]!)
      | none => false
  let isBad (n : Name) : Bool := (`Envelope.SolutionName).isPrefixOf n || forbidden.contains n
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots.toArray
  let mut own : Array Name := #[]
  let mut bad : Array Name := #[]
  let mut ext : Nat := 0
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if isBad n then bad := bad.push n
    if isOwn n then
      own := own.push n
      let some ci := env.find? n | throwError "{n}: not found"
      todo := todo ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    else ext := ext + 1
  logInfo m!"own constants followed: {own.size}, outside constants reached: {ext}\n\
    own: {own.qsort (·.toString < ·.toString)}"
  if bad.isEmpty then logInfo m!"OK: no Envelope.SolutionName* or forbidden constant reached"
  else throwError "FAIL: reached {bad}"

end TestEnvelopeSplit.Aux

-- The statement is literally the original's.
example : @Split.Envelope.exists_functorial_test = @Envelope.exists_functorial_test := rfl

#print axioms Envelope.exists_functorial_test
#print axioms Split.Envelope.exists_functorial_test

run_cmd (TestEnvelopeSplit.Aux.checkNoSolutionName [``Split.Envelope.exists_functorial_test]
  [`TestEnvelopeSplit] [``Envelope.exists_isSolutionClosed, ``Envelope.exists_functorial_test])

