theory GRH_Chain_T51f
  imports GRH_Chain_51e.GRH_Chain_T51e
begin

text \<open>Modules 5001 to 5100 of the cone of the GRH proof. A module with a plan
  takes what the plan lists; the others are searched, and all their declarations are kept: without
  proofs, a search would leave out what only the module's proofs refer to, which a later module's
  statements may need.\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_grh_chain.log", lean_search = false, lean_certify_futures = 0,
  lean_plan_dir = "../../plans_p",
  lean_timeout_fails = false, lean_decl_seconds = 300, lean_known_slow = "Split.ellAdicCohom.isCrystalline_and_linearFrob_rel.key_app,Split.Data.fourierOp_mem_column._part_1_3,Split.Data.fourierOp_mem_column._part_1_2,Split.Data.fourierOp_mem_column,Split.Data.fourierOp_mem_column._part_1_1,Split.Data.fourierOp_mem_column._part_1_4,AlgebraicGeometry.ProjectiveSpectrum.Proj.specStalkEquiv,Data.isGeneric_unfoldStage._f,Data.unfoldStage_even,ThetaObject.TorusModel.isRigid_pullback,CommAlgCat.instMonoidalCategory._proof_12,CommAlgCat.instMonoidalCategory._proof_18,CommAlgCat.instMonoidalCategory,Data.exists_isSteep._proof_1_14,Data.chain₂_pairTranslates_eq_smul_chain,exists_global_root,isCrystalline_of_trace_limit,IsGaloisCovering.smoothOfRelativeDimension_baseChange,geomPoints._proof_8,exists_primitive_period_comparison,hodgeTateMap_galois_twist,exists_hasHodgeTateWeight,UniversalFamily.congruence_step,exists_model,Data.exists_common_hecke_rallis,CMLattice.translatedWpDeriv_add_mem_multiPhiRing._proof_1_15,DenominatorLe.rank_one_bound,BaseLevel.exists_diagOp_mem_ellIntegralForms,exists_baseLevel,stdClassSum_period_eq_zero", lean_slow_seconds = 1800,
  lean_known_fail = ""]]

lean_module "../../export/mod8/Lib.PadicComparison.HodgeTate.HodgeTateVectors.sexp"
lean_module "../../export/mod8/Lib.Cohomology.WoodsHole.IsolatedCoincidences.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.DepthVanishing.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.Kunneth.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.GrothendieckSymbol.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.PointClass.sexp"
lean_module "../../export/mod8/Lib.Cohomology.PointClass.LinePointClass.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.DiagonalClass.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.FixedPointFormula.sexp"
lean_module "../../export/mod8/Lib.Cohomology.PointClass.PointClassProduct.sexp"
lean_module "../../export/mod8/Lib.Cohomology.PointClass.ProjectivePointClass.sexp"

end
