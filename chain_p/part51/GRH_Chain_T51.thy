theory GRH_Chain_T51
  imports GRH_Chain_51g.GRH_Chain_T51g
begin

text \<open>Modules 5001 to 5100 of the cone of the GRH proof. A module with a plan
  takes what the plan lists; the others are searched, and all their declarations are kept: without
  proofs, a search would leave out what only the module's proofs refer to, which a later module's
  statements may need.\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_grh_chain.log", lean_search = false, lean_certify_futures = 0,
  lean_plan_dir = "../../plans_p",
  lean_timeout_fails = false, lean_decl_seconds = 300, lean_known_slow = "Split.ellAdicCohom.isCrystalline_and_linearFrob_rel.key_app,Split.Data.fourierOp_mem_column._part_1_3,Split.Data.fourierOp_mem_column._part_1_2,Split.Data.fourierOp_mem_column,Split.Data.fourierOp_mem_column._part_1_1,Split.Data.fourierOp_mem_column._part_1_4,AlgebraicGeometry.ProjectiveSpectrum.Proj.specStalkEquiv,Data.isGeneric_unfoldStage._f,Data.unfoldStage_even,ThetaObject.TorusModel.isRigid_pullback,CommAlgCat.instMonoidalCategory._proof_12,CommAlgCat.instMonoidalCategory._proof_18,CommAlgCat.instMonoidalCategory,Data.exists_isSteep._proof_1_14,Data.chain₂_pairTranslates_eq_smul_chain,exists_global_root,isCrystalline_of_trace_limit,IsGaloisCovering.smoothOfRelativeDimension_baseChange,geomPoints._proof_8,exists_primitive_period_comparison,hodgeTateMap_galois_twist,exists_hasHodgeTateWeight,UniversalFamily.congruence_step,exists_model,Data.exists_common_hecke_rallis,CMLattice.translatedWpDeriv_add_mem_multiPhiRing._proof_1_15,DenominatorLe.rank_one_bound,BaseLevel.exists_diagOp_mem_ellIntegralForms,exists_baseLevel,stdClassSum_period_eq_zero", lean_slow_seconds = 1800,
  lean_known_fail = ""]]

lean_module "../../export/mod8/Lib.Shimura.ThetaNormality.NormalGeneration.sexp"
lean_module "../../export/mod8/Lib.General.Geometry.SerreSaturation.sexp"
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.AppellHumbert.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaModuli.FlatClosure.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaModuli.ThetaTorus.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaNormality.RiemannRelation.sexp"
lean_module "../../export/mod8/Lib.Shimura.Extension.ArcExtension.sexp"
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.ModelAlongArc.sexp"
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.LiftedIsogenies.sexp"
declare [[lean_certify_futures = 0]]  (*a module with proofs that need most of the heap: one at a time*)
lean_module "../../export/mod8/Lib.Shimura.ThetaGroup.RigidFibres.sexp"
declare [[lean_certify_futures = 0]]
lean_module "../../export/mod8/Lib.Shimura.Uniformisation.BallModel.sexp"
lean_module "../../export/mod8/Lib.Shimura.IntegralModel.UniversalPoints.sexp"
lean_module "../../export/mod8/Lib.Shimura.CongruenceRelation.CongruenceStep.sexp"
lean_module "../../export/mod8/Lib.Shimura.GoodReduction.HermitianAction.sexp"
lean_module "../../export/mod8/Lib.Shimura.GoodReduction.GaussUnfolding.sexp"
lean_module "../../export/mod8/Lib.Shimura.GoodReduction.PeakContraction.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaModuli.FamilyFromPoints.sexp"
lean_module "../../export/mod8/Lib.Shimura.GoodReduction.ArcReduction.sexp"
lean_module "../../export/mod8/Lib.Shimura.Deformation.TangentBound.sexp"
lean_module "../../export/mod8/Lib.Shimura.ThetaModuli.UniversalFamily.sexp"
lean_module "../../export/mod8/Lib.Shimura.IntegralModel.ModelExistence.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.HodgeTateCocharacter.HodgeTateCocharacter.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.Main.SeedRepresentation.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.WeightCongruence.WeightCongruence.sexp"
lean_module "../../export/mod8/Lib.ClassField.Places.Conjugation.sexp"
lean_module "../../export/mod8/Lib.ClassField.Grunwald.Grunwald.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.Main.AttachedDeterminant.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.Main.AvatarCompatibility.sexp"
lean_module "../../export/mod8/Lib.LocalGL.Iwahori.HeckeOnLineStabiliser.sexp"
lean_module "../../export/mod8/Lib.LocalGL.Tadic.ChainLemma.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.EvenRank.ThetaLift.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.Main.SphericalAllRanks.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.LocalGlobal.EigencharCompatibility.sexp"
lean_module "../../export/mod8/Lib.GaloisRep.LocalGlobal.LabelCompatibility.sexp"
lean_module "../../export/mod8/New.Selmer.LevelPlacesChosen.sexp"
lean_module "../../export/mod8/New.GaloisRep.LabelUniqueness.sexp"
lean_module "../../export/mod8/New.Exchange.ChainNorms.sexp"
lean_module "../../export/mod8/New.Trace.LabelRigidity.sexp"
lean_module "../../export/mod8/New.Trace.GoodFormTransfer.sexp"
lean_module "../../export/mod8/New.Rows.RowVolume.sexp"
lean_module "../../export/mod8/New.Heights.OneDeterminant.sexp"
lean_module "../../export/mod8/Lib.DiscreteSeries.Bessel.RealMeasures.sexp"
lean_module "../../export/mod8/Lib.DiscreteSeries.Bessel.BesselNormInvariance.sexp"
lean_module "../../export/mod8/New.RealPlace.GramSectionBounds.sexp"
lean_module "../../export/mod8/New.RealPlace.GramSection.sexp"
lean_module "../../export/mod8/New.RealPlace.CellNeighbourhood.sexp"
lean_module "../../export/mod8/New.RealPlace.BesselOrthonormal.sexp"
lean_module "../../export/mod8/New.RealPlace.SobolevCell.sexp"
lean_module "../../export/mod8/New.RealPlace.OpenCellBound.sexp"
lean_module "../../export/mod8/Lib.General.NumberTheory.FundamentalDomains.sexp"
lean_module "../../export/mod8/New.Filling.UnipotentCovolume.sexp"
lean_module "../../export/mod8/New.Filling.AmplitudeSums.sexp"
lean_module "../../export/mod8/New.Filling.LinkPairing.sexp"
lean_module "../../export/mod8/New.RealPlace.VolumeKernel.sexp"
lean_module "../../export/mod8/New.Filling.SchurTest.sexp"
lean_module "../../export/mod8/New.Filling.ThinClasses.sexp"
lean_module "../../export/mod8/New.Filling.BlockBound.sexp"
lean_module "../../export/mod8/New.Filling.CrudeEnergy.sexp"
lean_module "../../export/mod8/Lib.Adelic.Adeles.FinitePlaceDensity.sexp"
lean_module "../../export/mod8/New.Filling.GlobalSieve.sexp"

end
