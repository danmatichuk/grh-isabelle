theory GRH_Chain_T50a
  imports GRH_Chain_49.GRH_Chain_T49
begin

text \<open>Modules 4901 to 5000 of the cone of the GRH proof. A module with a plan
  takes what the plan lists; the others are searched, and all their declarations are kept: without
  proofs, a search would leave out what only the module's proofs refer to, which a later module's
  statements may need.\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_grh_chain.log", lean_search = false, lean_certify_futures = 0,
  lean_plan_dir = "../../plans_p",
  lean_timeout_fails = false, lean_decl_seconds = 60, lean_known_slow = "Split.Data.fourierOp_mem_column._part_1_3,Split.Data.fourierOp_mem_column._part_1_2,Split.Data.fourierOp_mem_column,Split.Data.fourierOp_mem_column._part_1_1,Split.Data.fourierOp_mem_column._part_1_4,AlgebraicGeometry.ProjectiveSpectrum.Proj.specStalkEquiv,Data.isGeneric_unfoldStage._f,Data.unfoldStage_even,ThetaObject.TorusModel.isRigid_pullback,CommAlgCat.instMonoidalCategory._proof_12,CommAlgCat.instMonoidalCategory._proof_18,CommAlgCat.instMonoidalCategory,Data.exists_isSteep._proof_1_14,Data.chain₂_pairTranslates_eq_smul_chain,exists_global_root,isCrystalline_of_trace_limit,IsGaloisCovering.smoothOfRelativeDimension_baseChange,geomPoints._proof_8,exists_primitive_period_comparison,hodgeTateMap_galois_twist,exists_hasHodgeTateWeight,UniversalFamily.congruence_step,exists_model,Data.exists_common_hecke_rallis,CMLattice.translatedWpDeriv_add_mem_multiPhiRing._proof_1_15,DenominatorLe.rank_one_bound,BaseLevel.exists_diagOp_mem_ellIntegralForms,exists_baseLevel,stdClassSum_period_eq_zero", lean_slow_seconds = 900,
  lean_known_fail = ""]]

lean_module "../../export/mod8/Lib.GaloisRep.BaseChange.BaseChangeLabel.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.LocalGlobal.TameExponent.sexp"
lean_module "../../export/mod8/Lib.General.Algebra.FittingDuality.sexp"
lean_module "../../export/mod8/Lib.General.NumberTheory.StableLattice.sexp"
lean_module "../../export/mod8/Lib.ClassField.Places.SelmerDefs.sexp"
lean_module "../../export/mod8/Lib.General.NumberTheory.Valuation.sexp"
lean_module "../../export/mod8/Lib.General.Groups.ResidualIrreducibility.sexp"
lean_module "../../export/mod8/Lib.ClassField.Places.CyclotomicRamification.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.TateSen.NearOne.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.TateSen.DeRhamFiltration.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.WachKisin.HodgeFrame.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Crystalline.HodgeTateFrame.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Limit.LimitDefs.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Crystalline.Jumps.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.WachKisin.ChartScalars.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.WachKisin.PeriodMatrixBasis.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.WachKisin.KummerChartExists.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.WachKisin.KummerChart.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Crystalline.RegularityFrobenius.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.WachKisin.PeriodMatrixFrame.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.PeriodRings.FundamentalKernel.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.BlochKato.CocycleContinuity.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Comparison.CrystallineLimit.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Limit.HodgeTateProjectors.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Limit.LocalLimit.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Crystalline.GoodCriterion.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Characters.UnramifiedPeriods.sexp"
lean_module "../../export/mod8/Lib.PadicHodge.Characters.LocalCharacters.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.Division.MultiplicityFreeSum.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaModuli.CutOutIdeals.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.ReducedClosure.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.PointFunctions.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.ProjectiveSpace.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.TensorPowers.sexp"
lean_module "../../export/mod8/Lib.Shimura.AbelianScheme.KernelRing.sexp"
lean_module "../../export/mod8/Lib.Shimura.IntegralModel.GroupBaseChange.sexp"
lean_module "../../export/mod8/Lib.Shimura.AbelianScheme.TangentCoords.sexp"
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.HolomorphicFamily.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.SeparatingPoints.sexp"
lean_module "../../export/mod8/Lib.Shimura.AbelianScheme.Specialisation.sexp"
lean_module "../../export/mod8/Lib.General.Algebra.TangentNakayama.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.ConstantFunctions.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaGroup.SectionLifts.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaGroup.ThetaStructure.sexp"
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.UniformisationExists.sexp"
lean_module "../../export/mod8/Lib.Shimura.AbelianScheme.ThetaFamily.sexp"
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.ThetaCoords.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaGroup.ComplexComparison.sexp"

end
