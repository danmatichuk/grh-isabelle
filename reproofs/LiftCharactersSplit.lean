import New.Seesaw.LiftCharacters
import SplitTools

/-! Re-proof of `Data.fourierOp_mem_column` (src/New/Seesaw/LiftCharacters.lean) with each of the
side goals closed by `simp_all` proved as its own auxiliary theorem. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

open Finset Fintype Gf IsSplitLevel Matrix NeZero Valued WithZero Equiv

attribute [-simp] WithZero.inv_exp

namespace Split
open _root_.Data

variable {P} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

variable [PadicPlace D.N] [l : IsSplitLevel D.nonInducedPlaces D.N]

/-- The operator F = `IsSplitLevel.fourierOp` of the representation `Data.nonInducedRep` on smooth
forms of stage 0 sends columns to columns. -/
lemma Data.fourierOp_mem_column {φ} (r : φ ∈ D.Column) :
  fourierOp (D.nonInducedRep 0) φ ∈ D.Column := fun k ↦ have G := D.atPlaces_conj_mem_mirabolic k
  by refine (mirabolic_fix_fourierOp (π :=
    D.nonInducedRep 0) (smoothFormRep _ _ k) G fun a b e ↦ have := mul_mem e (inv_mem G)
    Iff.mpr ?_ ((fun B C o ↦ r (⟨D.conjEmbedGL 0 a * k * D.conjEmbedGL 0 b * k.1⁻¹,
      D.mem_columnLevel.2 ⟨D.mem_chosenLevel_of_supportedOn l.natCast_mem
      ⟨(mem_Kf_iff_of_supportedOn o).2 fun w h ↦ mem_intGL.2 ⟨(B w h).1, (C w h).1⟩, o⟩, fun w x ↦
      ((l.4 w).1 (D.isSplitLevel_piPlaces.natCast_mem _ x)).rec (B w · |>.2.2 x) fun y ↦
      star_star w ▸ (C _ y).2.1 (by simpa)⟩⟩ * k)) ((D.lastColDatum_conj_ne_zero_iff _).1
      (lastColDatum_ne_zero ?_)) ((D.lastColDatum_conj_ne_zero_iff (_ * _)⁻¹).1
      (lastColDatum_ne_zero (inv_mem_iff.1 ?_))) ?_)).trans ?_ <;> extract simp_all [conjEmbedGL,
    mem_supportedOn.1 (embedGL_mem_supportedOn _), mul_assoc]

end Split

run_cmd ktime `Data.fourierOp_mem_column
run_cmd ktimeAll `Split

example : @Split.Data.fourierOp_mem_column = @Data.fourierOp_mem_column := rfl

#print axioms Data.fourierOp_mem_column
#print axioms Split.Data.fourierOp_mem_column

