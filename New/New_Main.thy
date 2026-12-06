(*  Port of New/Main.lean (statements): the one-sided bound, GRH in half-plane form, and the
    deduction of the zeros-on-the-line statements.

    TODO: star_inequality (needs the record of admissible data, New/Data/AdmissibleData.lean). *)
theory New_Main
  imports "Endgame/One_Sided_Criterion" "Data/Parameters"
begin

text \<open>
  One-sided bound: for parameters \<open>N\<^sub>0\<close>, \<open>d\<close> and \<open>0 < \<epsilon> < 1/100\<close>, the remainder \<open>R\<^bsub>N\<^sub>0\<^esub>(x)\<close>
  (\<^const>\<open>prime_error\<close>) is at most \<open>x\<^bsup>8\<epsilon> - 1/2\<^esup>\<close> for all large \<open>x\<close>.
\<close>
lemma (in grh_parameters) eventually_prime_error_le_powr:
  fixes \<epsilon> :: real
  assumes "0 < \<epsilon>" "\<epsilon> < 1 / 100"
  shows "\<forall>\<^sub>F x in at_top. prime_error d N\<^sub>0 x \<le> x powr (8 * \<epsilon> + 1 / 2 - 1)"
  sorry

text \<open>
  The generalised Riemann hypothesis for Dirichlet L-functions, in half-plane form: for every
  \<open>N \<ge> 1\<close> and every Dirichlet character \<open>\<chi>\<close> mod \<open>N\<close>, \<open>L(s, \<chi>) \<noteq> 0\<close> when \<open>Re s > 1/2\<close>, the pole
  \<open>s = 1\<close> of the principal character excepted.
\<close>
lemma grh: dirichlet_L_nonvanishing_right_of_half
  sorry

text \<open>
  Assume no Dirichlet L-function vanishes in \<open>Re s > 1/2\<close> (the pole at \<open>s = 1\<close> excepted). Then
  for \<open>\<chi>\<close> of any modulus, every zero of \<open>L(s, \<chi>)\<close> with \<open>0 < Re s < 1\<close> has \<open>Re s = 1/2\<close>.
\<close>
lemma zeros_on_line:
  assumes dirichlet_L_nonvanishing_right_of_half
  shows dirichlet_L_zeros_on_line
  sorry

text \<open>
  Under the same assumption the Riemann hypothesis holds: every zero \<open>s \<noteq> 1\<close> of \<open>\<zeta>\<close> other
  than \<open>-2, -4, \<dots>\<close> has \<open>Re s = 1/2\<close>.
\<close>
lemma zeta_zeros_on_line:
  assumes dirichlet_L_nonvanishing_right_of_half
  shows riemann_zeta_zeros_on_line
  sorry

end
