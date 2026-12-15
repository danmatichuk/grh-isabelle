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
   one core statement (non-vanishing of all Dirichlet L-functions in Re s > 1/2), and AFP-side
   lemmas for the bridge from the Lean proof (BRIDGE.md). The core statement itself is proved in
   Final/GRH_Lean.thy, from the checked Lean proof. *)
session GRH_Statement in "Statement" = GRH_Base +
  theories
    Statement_Defs
    L_Zero_Symmetry
    Statement_Derivations
    Bridge_Uniqueness
    Ordered_Field_Iso
    Bridge_Elementary
    Bridge_Port
