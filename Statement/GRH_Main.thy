(*  The five theorems of src/Main.lean, from one core statement: the statement of New.grh,
    non-vanishing of all Dirichlet L-functions in Re s > 1/2. That statement is the only sorry;
    it is to be imported from the Lean proof through the CIC checker and the bridge (BRIDGE.md).
*)
theory GRH_Main
  imports Statement_Derivations Bridge_Port
begin

text \<open>
  Lean: \<open>New.grh : DirichletLNonvanishingRightOfHalf\<close>. Equivalent to each of the statements on
  zeros (\<open>L_statements_equivalent\<close>), so any of the three would do as the imported one.

  To be replaced, once the CIC port delivers types \<open>'r\<close>, \<open>'c\<close> for Lean's \<open>\<real>\<close>, \<open>\<complex>\<close>, an
  interpretation \<open>lean_numbers re im\<close> and the ported theorem \<open>ported: nonvanishing_elementary re im\<close>
  (from \<open>GRHBridge.nonvanishingElementary\<close>), by \<open>lean_numbers.nonvanishing_if_ported[OF _ ported]\<close>
  (\<open>Bridge_Port\<close>).
\<close>
theorem dirichlet_L_nonvanishing: dirichlet_L_nonvanishing_right_of_half
  sorry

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
corollary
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

end
