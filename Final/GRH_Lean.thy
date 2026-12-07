(*  The final theorem: GRH for Dirichlet L-functions and the Riemann hypothesis, stated with the
    AFP's zeta and Dirichlet_L (GRH_Statement.Statement_Defs), from the Lean proof as checked by
    the checker of Leanabelle (the chain of sessions in ../chain).

    Lean_Numbers has, from the checked environment, the types lreal and lcomplex for Lean's real
    and complex numbers with what the ported theorems say about them, and the ported theorem
    GRHBridge.nonvanishingElementary. Here these interpret the locale lean_numbers
    (GRH_Statement.Bridge_Port), which carries the theorem over to HOL's complex numbers and to the
    AFP's L-functions; the five theorems of src/Main.lean follow as in GRH_Statement.GRH_Main
    (which is not imported: there the core statement is a sorry). The theory ends with the audit
    of what the theorems rest on.
*)
theory GRH_Lean
  imports
    Lean_Numbers
    GRH_Statement.Statement_Derivations
    GRH_Statement.Bridge_Port
    Axiom_Audit
begin

section \<open>Lean's numbers are the numbers of \<open>lean_numbers\<close>\<close>

interpretation L: lean_numbers L_cre L_cim
proof unfold_locales
  show "seq_complete TYPE(lreal)"
    unfolding seq_complete_def by (intro allI impI) (erule lreal_seq_complete)
  show "z = w" if "L_cre z = L_cre w" "L_cim z = L_cim w" for z w
    using that by (rule lcomplex_eqI)
  show "\<exists>z. L_cre z = a \<and> L_cim z = b" for a b
    by (rule lcomplex_ex)
  show "L_cre (z + w) = L_cre z + L_cre w" for z w by (rule L_cre_add)
  show "L_cim (z + w) = L_cim z + L_cim w" for z w by (rule L_cim_add)
  show "L_cre (z * w) = L_cre z * L_cre w - L_cim z * L_cim w" for z w by (rule L_cre_mult)
  show "L_cim (z * w) = L_cre z * L_cim w + L_cim z * L_cre w" for z w by (rule L_cim_mult)
  show "L_cre 1 = 1" by (rule L_cre_one)
  show "L_cim 1 = 0" by (rule L_cim_one)
qed

section \<open>The ported theorem is the elementary statement\<close>

lemma nsq_L: "nsq L_cre L_cim = L_nsq"
  by (simp add: fun_eq_iff nsq_def L_nsq_eq')

lemma psum_L: "psum = L_psum"
proof (intro HOL.ext)
  fix f :: "nat \<Rightarrow> lcomplex" and m
  show "psum f m = L_psum f m"
    by (induction m) (simp_all add: L_psum_0 L_psum_Suc)
qed

theorem ported: "nonvanishing_elementary L_cre L_cim"
  unfolding nonvanishing_elementary_def
proof (intro allI impI)
  fix P :: "nat \<Rightarrow> lcomplex \<Rightarrow> lcomplex" and n :: nat and \<chi> :: "nat \<Rightarrow> lcomplex"
    and F :: "lcomplex \<Rightarrow> lcomplex" and s :: lcomplex
  assume power: "elem_power L_cre L_cim P" and char: "elem_character n \<chi>"
    and sums: "\<forall>s. 1 < L_cre s \<longrightarrow> elem_sums L_cre L_cim (\<lambda>k. \<chi> k * P k (- s)) (F s)"
    and diff: "\<forall>s. non_principal n \<chi> \<or> s \<noteq> 1 \<longrightarrow> elem_differentiable_at L_cre L_cim F s"
    and s: "1 < L_cre s + L_cre s" "non_principal n \<chi> \<or> s \<noteq> 1"
  from power char sums[unfolded elem_sums_def, rule_format] diff[rule_format] s
  show "F s \<noteq> 0"
    unfolding elem_power_def elem_character_def elem_differentiable_at_def non_principal_def
      nsq_L psum_L
    by (rule lean_nonvanishing_elementary)
qed

section \<open>The theorems\<close>

text \<open>
  Lean: \<open>New.grh : DirichletLNonvanishingRightOfHalf\<close>, through its elementary form
  \<open>GRHBridge.nonvanishingElementary\<close>.
\<close>
theorem dirichlet_L_nonvanishing: dirichlet_L_nonvanishing_right_of_half
  by (rule L.nonvanishing_if_ported[OF ported])

text \<open>\<open>riemannHypothesis\<close>\<close>
theorem riemann_hypothesis: riemann_hypothesis
  using riemann_hypothesis_if_nonvanishing[OF dirichlet_L_nonvanishing] .

text \<open>\<open>riemannZeta_eq_zero_re\<close>\<close>
theorem zeta_eq_zero_Re: riemann_zeta_zeros_on_line
  by (rule riemann_hypothesis)

text \<open>\<open>LFunction_ne_zero_of_half_lt_re\<close>\<close>
theorem Dirichlet_L_ne_zero_of_half_lt_Re: dirichlet_L_nonvanishing_right_of_half
  by (rule dirichlet_L_nonvanishing)

text \<open>\<open>LFunction_eq_zero_re\<close>\<close>
theorem Dirichlet_L_eq_zero_Re: dirichlet_L_zeros_on_line
  by (rule zeros_on_line_if_nonvanishing[OF dirichlet_L_nonvanishing])

text \<open>\<open>LFunction_eq_zero_re_of_isPrimitive\<close>\<close>
theorem Dirichlet_L_eq_zero_Re_of_primitive: primitive_dirichlet_L_zeros_on_line
  by (rule primitive_zeros_on_line_if_zeros_on_line[OF Dirichlet_L_eq_zero_Re])

text \<open>The same, with the definitions unfolded.\<close>
theorem GRH_unfolded:
  "zeta s = 0 \<Longrightarrow> (\<nexists>n::nat. s = -2 * (of_nat n + 1)) \<Longrightarrow> s \<noteq> 1 \<Longrightarrow> Re s = 1 / 2"
  "dirichlet_character n \<chi> \<Longrightarrow> 1 / 2 < Re s \<Longrightarrow> \<chi> \<noteq> principal_dchar n \<or> s \<noteq> 1 \<Longrightarrow>
     Dirichlet_L n \<chi> s \<noteq> 0"
  "dirichlet_character n \<chi> \<Longrightarrow> 0 < Re s \<Longrightarrow> Re s < 1 \<Longrightarrow> Dirichlet_L n \<chi> s = 0 \<Longrightarrow> Re s = 1 / 2"
  "primitive_dirichlet_character n \<chi> \<Longrightarrow> 0 < Re s \<Longrightarrow> Re s < 1 \<Longrightarrow> Dirichlet_L n \<chi> s = 0 \<Longrightarrow>
     Re s = 1 / 2"
  using riemann_hypothesis Dirichlet_L_ne_zero_of_half_lt_Re Dirichlet_L_eq_zero_Re
        Dirichlet_L_eq_zero_Re_of_primitive
  unfolding riemann_hypothesis_def dirichlet_L_nonvanishing_right_of_half_def
            dirichlet_L_zeros_on_line_def primitive_dirichlet_L_zeros_on_line_def
  by blast+

section \<open>What the theorems rest on\<close>

text \<open>
  Axioms. Allowed: those of Pure and HOL, the one of \<open>ZFC_in_HOL\<close> (the type of sets), and the
  checker's about its universes (\<open>CIC_Sets\<close>: \<open>U\<close> with closure under function spaces and under
  dependent pairs; \<open>CIC_W\<close>: under W-types). The audit lists every axiom of this theory and its
  ancestors that is not a definition, by theory, and fails if another theory has one.
\<close>
ML \<open>
  Axiom_Audit.check_axioms
    ["Pure", "HOL.", "ZFC_in_HOL.ZFC_in_HOL", "CIC_Base.CIC_Sets", "CIC_Model.CIC_W"] \<^theory>
\<close>

text \<open>
  Oracles. Allowed: the code generator's (the checker runs as generated code). The audit prints
  the oracles of the theorems and fails on any other: on the chain with proofs checked, neither
  \<open>lean_trust\<close>, \<open>lean_skip_proofs\<close> nor \<open>lean_fast_forward\<close> may occur.
\<close>
ML \<open>
  Axiom_Audit.check_oracles
    ["Code_Generator.holds_by_evaluation"]
    @{thms dirichlet_L_nonvanishing riemann_hypothesis zeta_eq_zero_Re
      Dirichlet_L_ne_zero_of_half_lt_Re Dirichlet_L_eq_zero_Re Dirichlet_L_eq_zero_Re_of_primitive
      GRH_unfolded}
\<close>

end
