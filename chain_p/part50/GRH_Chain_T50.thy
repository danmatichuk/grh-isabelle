theory GRH_Chain_T50
  imports GRH_Chain_50b.GRH_Chain_T50b
begin

text \<open>Modules 4901 to 5000 of the cone of the GRH proof. A module with a plan
  takes what the plan lists; the others are searched, and all their declarations are kept: without
  proofs, a search would leave out what only the module's proofs refer to, which a later module's
  statements may need.\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_grh_chain.log", lean_search = false, lean_certify_futures = 0,
  lean_plan_dir = "../../plans_p",
  lean_timeout_fails = false, lean_decl_seconds = 60, lean_known_slow = "Split.Data.fourierOp_mem_column._part_1_3,Split.Data.fourierOp_mem_column._part_1_2,Split.Data.fourierOp_mem_column,Split.Data.fourierOp_mem_column._part_1_1,Split.Data.fourierOp_mem_column._part_1_4,AlgebraicGeometry.ProjectiveSpectrum.Proj.specStalkEquiv,Data.isGeneric_unfoldStage._f,Data.unfoldStage_even,ThetaObject.TorusModel.isRigid_pullback,CommAlgCat.instMonoidalCategory._proof_12,CommAlgCat.instMonoidalCategory._proof_18,CommAlgCat.instMonoidalCategory,Data.exists_isSteep._proof_1_14,Data.chain₂_pairTranslates_eq_smul_chain,exists_global_root,isCrystalline_of_trace_limit,IsGaloisCovering.smoothOfRelativeDimension_baseChange,geomPoints._proof_8,exists_primitive_period_comparison,hodgeTateMap_galois_twist,exists_hasHodgeTateWeight,UniversalFamily.congruence_step,exists_model,Data.exists_common_hecke_rallis,CMLattice.translatedWpDeriv_add_mem_multiPhiRing._proof_1_15,DenominatorLe.rank_one_bound,BaseLevel.exists_diagOp_mem_ellIntegralForms,exists_baseLevel,stdClassSum_period_eq_zero", lean_slow_seconds = 900,
  lean_known_fail = ""]]

lean_module "../../export/mod8/Lib.Shimura.Deformation.DrinfeldLifting.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.SmoothnessCriterion.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.Functoriality.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.LocalTerms.sexp"
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.RiemannFormAdelic.sexp"
lean_module "../../export/mod8/Lib.Shimura.HeckeTower.WildType.sexp"
lean_module "../../export/mod8/Lib.Shimura.Transfer.MarkedPairs.sexp"
lean_module "../../export/mod8/Lib.Shimura.TraceFormula.MarkedEqDefinite.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.Lefschetz.sexp"
lean_module "../../export/mod8/Lib.LocalGL.Iwahori.ExponentOfLabel.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.Main.AttachedDefs.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.Main.SplitPlaceCount.sexp"
lean_module "../../export/mod8/Lib.Shimura.TraceFormula.DefiniteTrace.sexp"
lean_module "../../export/mod8/Lib.DiscreteSeries.Character.WeylTrace.sexp"
lean_module "../../export/mod8/Lib.Shimura.Transfer.PELDataExistence.sexp"
lean_module "../../export/mod8/Lib.Shimura.Eigenspace.EigenQuotient.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.WitnessCocycles.sexp"
lean_module "../../export/mod8/Lib.General.Algebra.CechDescent.sexp"
lean_module "../../export/mod8/Lib.General.Algebra.DisjointUnions.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.BijectiveComparisons.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.CupProduct.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.Partitions.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.Relations.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.RelativeChains.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.ClosedClasses.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.OpenSubfunctors.sexp"
lean_module "../../export/mod8/Lib.General.Algebra.MultivariateHensel.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Crystalline.CrystallineTests.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Descent.ReductionModP.sexp"
lean_module "../../export/mod8/Lib.General.Algebra.TensorCohomology.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.TestEnvelope.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.FilteredColimits.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.AcyclicTests.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.ContinuityAtlas.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.ConnectedComponents.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProperBaseChange.ValuativeDensity.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Descent.TestCover.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Descent.VDescent.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Completion.RootSystems.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Crystalline.TestGenericFibre.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Crystalline.PeriodLifting.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Descent.AlmostAcyclic.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Etale.GluingWithSupports.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.EtaleCharts.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Hodge.HodgeSite.sexp"
lean_module "../../export/mod8/Lib.Cohomology.Duality.Contraction.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.HodgeTate.GenericFibreTests.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.HodgeTate.HodgeTatePairs.sexp"
lean_module "../../export/mod8/Lib.PadicComparison.Primitive.TiltedTheory.sexp"
lean_module "../../export/mod8/Lib.Cohomology.ProjectiveLine.PerfectLine.sexp"

end
