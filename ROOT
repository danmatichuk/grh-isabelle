chapter GRH

(* Library base: everything from the distribution and the AFP that the port builds on.
   Start interactive sessions on this (logic GRH_Base). *)
session GRH_Base in "Base" = Gauss_Sums +
  sessions
    "HOL-Library"
    "HOL-Algebra"
    "HOL-Number_Theory"
    "HOL-Computational_Algebra"
    Dirichlet_L
    Zeta_Function
  theories
    "HOL-Library.Log_Nat"
    "HOL-Algebra.Algebra"
    "HOL-Number_Theory.Number_Theory"
    "HOL-Computational_Algebra.Computational_Algebra"
    "Zeta_Function.Zeta_Function"
    "Dirichlet_L.Dirichlet_L_Functions"
    "Gauss_Sums.Polya_Vinogradov"

(* The top-level statements (RH, GRH for Dirichlet L-functions) in standard Isabelle/HOL, on the
   AFP's zeta and Dirichlet_L only, independent of any CIC formalisation: their derivation from
   one core statement (non-vanishing of all Dirichlet L-functions in Re s > 1/2), which is the
   only sorry (GRH_Main), and AFP-side lemmas for the bridge from the Lean proof (BRIDGE.md). *)
session GRH_Statement in "Statement" = GRH_Base +
  options [quick_and_dirty]
  theories
    Statement_Defs
    L_Zero_Symmetry
    Statement_Derivations
    Bridge_Uniqueness
    Ordered_Field_Iso
    Bridge_Elementary
    Bridge_Port
    GRH_Main

(* Earlier attempt: a by-hand port of the Lean 4 proof of the Riemann hypothesis and of GRH for
   Dirichlet L-functions (grh-compact), statements only, proofs sorried. The directory layout
   mirrors the Lean sources (src/Lib, src/New). Its definitions of the top-level statements come
   from GRH_Statement (GRH_Statements.thy re-exports Statement_Defs). *)
session GRH = GRH_Statement +
  options [quick_and_dirty]
  directories
    "New"
    "New/Columns"
    "New/Core"
    "New/Curve"
    "New/Data"
    "New/DiscreteSeries"
    "New/Endgame"
    "New/Exchange"
    "New/Filling"
    "New/Forms"
    "New/GaloisRep"
    "New/Heights"
    "New/Lift"
    "New/Patching"
    "New/RealPlace"
    "New/Rows"
    "New/Seesaw"
    "New/Selmer"
    "New/SiegelWeil"
    "New/Trace"
    "New/TwistedHecke"
    "New/Weil"
    "Lib/Adelic"
    "Lib/Analytic"
    "Lib/CM"
    "Lib/ClassField"
    "Lib/Cohomology"
    "Lib/Cyclotomic"
    "Lib/DiscreteSeries"
    "Lib/GLn"
    "Lib/GaloisRep"
    "Lib/General"
    "Lib/LocalGL"
    "Lib/PadicComparison"
    "Lib/PadicHodge"
    "Lib/Shimura"
    "Lib/SiegelWeil"
    "Lib/Weil"
  theories
    GRH
