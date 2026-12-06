(*  The final theorem: GRH for Dirichlet L-functions and the Riemann hypothesis, stated with the
    AFP's zeta and Dirichlet_L (GRH_Statement.Statement_Defs), from the Lean proof as checked by
    the checker of Leanabelle (the chain of sessions in ../chain).

    NOT COMPLETE: the two steps marked TODO are open (BRIDGE.md, sections 4 and 7). What is fixed
    here is the shape: what the theory imports, the theorem it ends with, and the audit of what
    that theorem rests on.
*)
theory GRH_Lean
  imports
    (* TODO: the last theory of the chain, e.g. GRH_Chain_13.GRH_Chain_T13 (chain/ROOT); it has
       the checked environment with GRHBridge.nonvanishingElementary in it *)
    GRH_Statement.Statement_Derivations
    GRH_Statement.Bridge_Port
    Axiom_Audit
begin

text \<open>
  TODO 1 (Leanabelle, bridge): types \<open>lreal\<close>, \<open>lcomplex\<close> for Lean's \<open>\<real>\<close>, \<open>\<complex>\<close> (typedefs on their
  sets in the model), their operations ported, the instances, and
  \<open>interpretation L: lean_numbers lean_re lean_im\<close> from the ported facts of BRIDGE.md, section 4.

  TODO 2: the checked theorem \<open>GRHBridge.nonvanishingElementary\<close> ported as
  \<open>ported: nonvanishing_elementary lean_re lean_im\<close>.

  Then:

    theorem dirichlet_L_nonvanishing: dirichlet_L_nonvanishing_right_of_half
      by (rule L.nonvanishing_if_ported[OF ported])

  and the five theorems of src/Main.lean from it as in \<open>GRH_Statement.GRH_Main\<close> (which is not
  imported: there the core statement is a sorry), followed by the audit:

    ML \<open>
      Axiom_Audit.check_axioms
        ["Pure", "HOL.", "ZFC_in_HOL.ZFC_in_HOL", "CIC_Base.CIC_Sets", "CIC_Model.CIC_W"] \<^theory>;
      Axiom_Audit.check_oracles ["Code_Generator.holds_by_evaluation"]
        @{thms dirichlet_L_nonvanishing riemann_hypothesis Dirichlet_L_eq_zero_Re
          Dirichlet_L_eq_zero_Re_of_primitive}
    \<close>

  The axioms that are allowed: those of Pure and HOL, the one of \<open>ZFC_in_HOL\<close> (the type of sets),
  and the checker's three about its universes (\<open>U\<close> with closure under function spaces, under
  dependent pairs, and under W-types). The one oracle that is allowed is the code generator's
  (the checker runs as generated code). The names of the oracle and of the theories are to be
  confirmed on the first run: the audit prints what it finds.
\<close>

end
