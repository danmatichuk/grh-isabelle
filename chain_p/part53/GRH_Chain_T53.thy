theory GRH_Chain_T53
  imports GRH_Chain_52.GRH_Chain_T52
begin

text \<open>Modules 5201 to 5227 of the cone of the GRH proof. A module with a plan
  takes what the plan lists; the others are searched, and all their declarations are kept: without
  proofs, a search would leave out what only the module's proofs refer to, which a later module's
  statements may need.\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_grh_chain.log", lean_search = false, lean_certify_futures = 0,
  lean_plan_dir = "../../plans_p",
  lean_timeout_fails = false, lean_decl_seconds = 300, lean_known_slow = "Split.Data.fourierOp_mem_column._part_1_3,Split.Data.fourierOp_mem_column._part_1_2,Split.Data.fourierOp_mem_column,Split.Data.fourierOp_mem_column._part_1_1,Split.Data.fourierOp_mem_column._part_1_4,AlgebraicGeometry.ProjectiveSpectrum.Proj.specStalkEquiv,Data.isGeneric_unfoldStage._f,Data.unfoldStage_even,ThetaObject.TorusModel.isRigid_pullback,CommAlgCat.instMonoidalCategory._proof_12,CommAlgCat.instMonoidalCategory._proof_18,CommAlgCat.instMonoidalCategory,Data.exists_isSteep._proof_1_14,Data.chain₂_pairTranslates_eq_smul_chain,exists_global_root,isCrystalline_of_trace_limit,IsGaloisCovering.smoothOfRelativeDimension_baseChange,geomPoints._proof_8,exists_primitive_period_comparison,hodgeTateMap_galois_twist,exists_hasHodgeTateWeight,UniversalFamily.congruence_step,exists_model,Data.exists_common_hecke_rallis,CMLattice.translatedWpDeriv_add_mem_multiPhiRing._proof_1_15,DenominatorLe.rank_one_bound,BaseLevel.exists_diagOp_mem_ellIntegralForms,exists_baseLevel,stdClassSum_period_eq_zero", lean_slow_seconds = 900,
  lean_known_fail = ""]]

lean_module "../../export/mod8/New.Patching.OnePrime.sexp"
lean_module "../../export/mod8/New.Selmer.RibetCramer.sexp"
lean_module "../../export/mod8/Lib.General.Algebra.BlockFittingBound.sexp"
lean_module "../../export/mod8/New.Selmer.RibetFirstOrder.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.LocalGlobal.TypeFrobenius.sexp"
lean_module "../../export/mod8/Lib.LocalGL.TaylorWiles.HeckeAlgebra.sexp"
lean_module "../../export/mod8/Lib.LocalGL.TaylorWiles.AuxPlaceOperators.sexp"
lean_module "../../export/mod8/New.Patching.OnePrimeTie.sexp"
lean_module "../../export/mod8/New.Selmer.HeckeString.sexp"
lean_module "../../export/mod8/New.Selmer.CrystallineBound.sexp"
lean_module "../../export/mod8/New.Selmer.OnePlaceDefect.sexp"
lean_module "../../export/mod8/New.Selmer.TateTwistSteps.sexp"
lean_module "../../export/mod8/New.Selmer.RibetElement.sexp"
lean_module "../../export/mod8/New.Selmer.BaseLevelOfLabel.sexp"
lean_module "../../export/mod8/New.Selmer.DenominatorBound.sexp"
lean_module "../../export/mod8/New.Selmer.FitTwistsExist.sexp"
lean_module "../../export/mod8/Lib.Shimura.ComplexTheta.PeriodVanishing.sexp"
lean_module "../../export/mod8/New.Rows.MemberOrthogonality.sexp"
lean_module "../../export/mod8/New.Rows.HeckeValueHeight.sexp"
lean_module "../../export/mod8/New.Rows.CartanIntegrality.sexp"
lean_module "../../export/mod8/New.Rows.ComparisonForms.sexp"
lean_module "../../export/mod8/New.Rows.LiftVolumeHeight.sexp"
lean_module "../../export/mod8/New.Endgame.LongForms.sexp"
lean_module "../../export/mod8/New.Main.sexp"
lean_module "../../export/mod8/Main.sexp"
lean_module "../../export/mod8/GRHBridge.sexp"
lean_module "../../export/mod8/GRHPort.sexp"

end
