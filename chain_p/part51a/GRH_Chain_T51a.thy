theory GRH_Chain_T51a
  imports GRH_Chain_50.GRH_Chain_T50
begin

text \<open>Modules 5001 to 5100 of the cone of the GRH proof. A module with a plan
  takes what the plan lists; the others are searched, and all their declarations are kept: without
  proofs, a search would leave out what only the module's proofs refer to, which a later module's
  statements may need.\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_grh_chain.log", lean_search = false, lean_certify_futures = 0,
  lean_plan_dir = "../../plans_p",
  lean_timeout_fails = false, lean_decl_seconds = 300, lean_known_slow = "Split.ellAdicCohom.isCrystalline_and_linearFrob_rel.key_app,Split.Data.fourierOp_mem_column._part_1_3,Split.Data.fourierOp_mem_column._part_1_2,Split.Data.fourierOp_mem_column,Split.Data.fourierOp_mem_column._part_1_1,Split.Data.fourierOp_mem_column._part_1_4,AlgebraicGeometry.ProjectiveSpectrum.Proj.specStalkEquiv,Data.isGeneric_unfoldStage._f,Data.unfoldStage_even,ThetaObject.TorusModel.isRigid_pullback,CommAlgCat.instMonoidalCategory._proof_12,CommAlgCat.instMonoidalCategory._proof_18,CommAlgCat.instMonoidalCategory,Data.exists_isSteep._proof_1_14,Data.chain₂_pairTranslates_eq_smul_chain,exists_global_root,isCrystalline_of_trace_limit,IsGaloisCovering.smoothOfRelativeDimension_baseChange,geomPoints._proof_8,exists_primitive_period_comparison,hodgeTateMap_galois_twist,exists_hasHodgeTateWeight,UniversalFamily.congruence_step,exists_model,Data.exists_common_hecke_rallis,CMLattice.translatedWpDeriv_add_mem_multiPhiRing._proof_1_15,DenominatorLe.rank_one_bound,BaseLevel.exists_diagOp_mem_ellIntegralForms,exists_baseLevel,stdClassSum_period_eq_zero", lean_slow_seconds = 1800,
  lean_known_fail = ""]]

lean_module "../../export/mod8/Lib.Cohomology.ProjectiveLine.LineChernClass.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Duality.MovingKernel.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Duality.IntegrationOverLine.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProperBaseChange.KummerLine.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProperBaseChange.SubringSplitting.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.ProperFunctors.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProperBaseChange.ProperBaseChange.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.ProperSchemes.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProperBaseChange.FieldExtension.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProperBaseChange.PointwiseTests.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Kunneth.LerayHirschBasis.sexp"
lean_module "../../export/mod8/Lib.Cohomology.PointClass.LocusEquations.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.ProperAtlas.sexp"
lean_module "../../export/mod8/Lib.Cohomology.PointClass.HomogeneousCoords.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProjectiveLine.NormalizationPullback.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.ChartedSchemes.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.EllAdicCohomology.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Primitive.PrimitivePeriods.sexp"
lean_module "../../export/mod8/Lib.Cohomology.SmoothBaseChange.SmoothBaseChange.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Primitive.PrimitiveComparison.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.HodgeTate.HodgeTateMap.sexp"

end
