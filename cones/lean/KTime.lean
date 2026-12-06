import New.Seesaw.LiftCharacters
import Lib.Shimura.CongruenceRelation.KernelReduction
import Lib.Cohomology.ProjectiveLine.NormalizationPullback
import Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology
import Lib.Cohomology.PointClass.GaloisRep
import Lib.Shimura.ThetaGroup.RigidFibres
import New.Filling.FixedLines
import New.RealPlace.ComplexShells
import New.RealPlace.BandLimits
import New.Seesaw.UnfoldingStages
import New.Exchange.SteepParameters
import New.Exchange.GridParameters
open Lean Elab Command

/-- The time Lean's kernel takes to check the value of a declaration again. -/
def ktime (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? n | logInfo m!"{n}: not found"
  let some v := ci.value? (allowOpaque := true) | logInfo m!"{n}: no value"
  let t0 ← IO.monoMsNow
  let r := Lean.Kernel.check env {} v
  let ok := match r with | .ok _ => true | .error _ => false
  let t1 ← IO.monoMsNow
  logInfo m!"{n}: {t1 - t0} ms, ok = {ok}"

run_cmd ktime `CategoryTheory.Limits.colimitLimitToLimitColimit_surjective
run_cmd ktime `Data.fourierOp_mem_column
run_cmd ktime `exists_ker_parameter
run_cmd ktime `exists_lie_line
run_cmd ktime `CutsOutLocus.IsNoetherNormalization.pullback_injective
run_cmd ktime `ellAdicCohom.isCrystalline_and_linearFrob_rel
run_cmd ktime `ellAdicCohom.congruence_relation
run_cmd ktime `linearIndepOn_hodgeTateMap_pointClass
run_cmd ktime `ThetaObject.TorusModel.isRigid_pullback
run_cmd ktime `Data.isGeneric_unfoldStage._f
run_cmd ktime `Data.unfoldStage_even
run_cmd ktime `Filling.IsFillingLevel.exists_intermediateGroup_one_prime._proof_1_9
run_cmd ktime `IsCutBessel.norm_floorForm_le._proof_1_37
run_cmd ktime `hasBandLimits_of_isCutBessel._proof_1_55
run_cmd ktime `Data.exists_isSteep._proof_1_14
run_cmd ktime `Data.hasGap_gridParam._proof_1_6
run_cmd ktime `Data.gridParam_interlace._proof_1_9
