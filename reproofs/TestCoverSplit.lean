import Lib.PadicComparison.Descent.TestCover
import TestEnvelopeSplit

/-! Re-proof of the instance `exists_padicTest_cover` (src/Lib/PadicComparison/Descent/TestCover.lean)
without `Envelope.SolutionName`. The original proof applies `Envelope.exists_isSolutionClosed`,
whose ring maps have source `MvPolynomial (Envelope.SolutionName _) _`, so the type occurs in the
chosen maps φ and in the ideals of the quotients built from them. Here the same proof uses
`Split.Envelope.exists_isSolutionClosed'` (formal names on a `WType`) instead. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Function Pi CategoryTheory CommAlgCat Envelope Filter Ideal IsLocalization Quot Ten PadicTest
  ValuationRing Limits ShortComplex Subfunctor Ideal.Quotient

attribute [-simp] Nat.cast_eq_zero isUnit_map_iff

variable {p} [ThePrime p] {C} [Category C] {A} [CommRing A] {ι : C ⥤ CommAlg A} [ι.Full]

attribute [local simp↓] smodEq_span_pow_iff_dvd

/-- `exists_padicTest_cover`, with the same statement, proved through
`Split.Envelope.exists_isSolutionClosed'`: an algebra with a point in some test has a point
through which every point factors. -/
theorem Split.exists_padicTest_cover : HasCoveringPoints algFunctor := .mk fun B c z ↦ by
  choose φ hφ k using fun d (z : B →+* ProdRing d) j ↦
    Split.Envelope.exists_isSolutionClosed' ((evalRingHom _ j).comp z)
  let i d z j : {q : Ideal _ // IsCell p (_ ⧸ q)} := ⟨_, have h := k d z j; have hV := d.isCell j
      by refine @.mk _ _ _ h.1.isDomain ((@iff_dvd_total _ _ (_)).2 ⟨?_⟩) {
        haus' := ?_, prec' f e := by simpa [IsSolution, ← h.map_dvd_iff] using h.2 1 (·.casesOn p f)
                                       (by simpa [IsSolution] using hV.prec' _ (by simp_all
          [← h.map_dvd_iff]))} (h.isTest isTest_of_preValuationRing).1 ?_ <;>
        simp_all [← h.1.eq_iff, ← h.map_dvd_iff, dvd_total, hV.haus, hV.5]⟩
  exact ⟨_, (@cellPoint _ _ _ _ ⟨i c z.1.1.1 c.nonempty.some⟩ _ _ (·.2) fun _ ↦ algebraMap ..).2,
    fun d
    ⟨z⟩ ↦ have e x := funext (congr($(hφ d z.1.1 ·) x)); ⟨⟨.pi fun j ↦ (φ d z.1.1 j).kerLift.comp
    (evalRingHom (_ ⧸ ·.1) (i ..)), (z.1.2 · ▸ e _)⟩, congr(⟨$(ConcreteCategory.ext_apply e)⟩)⟩⟩

-- The statement is literally the original's.
example : @Split.exists_padicTest_cover = @exists_padicTest_cover := rfl

#print axioms exists_padicTest_cover
#print axioms Split.exists_padicTest_cover

run_cmd (TestEnvelopeSplit.Aux.checkNoSolutionName [``Split.exists_padicTest_cover]
  [`TestEnvelopeSplit, `TestCoverSplit]
  [``Envelope.exists_isSolutionClosed, ``Envelope.exists_functorial_test, ``exists_padicTest_cover])

