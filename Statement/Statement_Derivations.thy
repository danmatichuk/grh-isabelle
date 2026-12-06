(*  How the statements of src/Statements.lean follow from one another. In src/Main.lean the five
    theorems come from New.grh (DirichletLNonvanishingRightOfHalf) by New.zeta_zeros_on_line and
    New.zeros_on_line; the same deductions are proved here, and the converses that hold.
    No sorry.
*)
theory Statement_Derivations
  imports L_Zero_Symmetry
begin

section \<open>Non-vanishing for \<open>Re s \<ge> 1\<close> (known, from the AFP)\<close>

lemma dirichlet_character_Re_ge_1_nonzero:
  assumes "dirichlet_character n \<chi>" "Re s \<ge> 1" "\<chi> \<noteq> principal_dchar n \<or> s \<noteq> 1"
  shows   "Dirichlet_L n \<chi> s \<noteq> 0"
  using assms(1)
proof (cases rule: dirichlet_character_cases)
  case 1
  thus ?thesis using assms zeta_Re_ge_1_nonzero[of s] by (auto simp: Dirichlet_L_1)
next
  case 2
  interpret dcharacter n "residue_mult_group n" \<chi> using 2 by simp
  show ?thesis
  proof (cases "\<chi> = principal_dchar n")
    case True
    thus ?thesis using assms Dirichlet_L_Re_ge_1_nonzero_principal[of s] by auto
  next
    case False
    thus ?thesis using assms Dirichlet_L_Re_ge_1_nonzero_nonprincipal[of s] by auto
  qed
qed

section \<open>The three statements on L-functions are equivalent\<close>

text \<open>Lean: \<open>New.zeros_on_line\<close>.\<close>
theorem zeros_on_line_if_nonvanishing:
  assumes "dirichlet_L_nonvanishing_right_of_half"
  shows   "dirichlet_L_zeros_on_line"
  unfolding dirichlet_L_zeros_on_line_def
proof (intro allI impI)
  fix n \<chi> s
  assume \<chi>: "dirichlet_character n \<chi>" and s: "0 < Re s" "Re s < 1" and zero: "Dirichlet_L n \<chi> s = 0"
  have no: "Dirichlet_L m \<psi> z \<noteq> 0" if "dirichlet_character m \<psi>" "1 / 2 < Re z" "Re z < 1" for m \<psi> z
  proof -
    from that(3) have "z \<noteq> 1" by auto
    with assms that(1,2) show ?thesis unfolding dirichlet_L_nonvanishing_right_of_half_def by blast
  qed
  show "Re s = 1 / 2"
  proof (rule ccontr)
    assume "Re s \<noteq> 1 / 2"
    then consider "Re s > 1 / 2" | "Re s < 1 / 2" by linarith
    thus False
    proof cases
      case 1
      thus False using no[OF \<chi> 1 s(2)] zero by simp
    next
      case 2
      obtain m \<psi> where "dirichlet_character m \<psi>" "Dirichlet_L m \<psi> (1 - s) = 0"
        using dirichlet_character_zero_reflect[OF \<chi> _ zero] s by auto
      thus False using no[of m \<psi> "1 - s"] 2 s by simp
    qed
  qed
qed

theorem nonvanishing_if_zeros_on_line:
  assumes "dirichlet_L_zeros_on_line"
  shows   "dirichlet_L_nonvanishing_right_of_half"
  unfolding dirichlet_L_nonvanishing_right_of_half_def
proof (intro allI impI)
  fix n \<chi> s
  assume \<chi>: "dirichlet_character n \<chi>" and s: "1 / 2 < Re s" and pole: "\<chi> \<noteq> principal_dchar n \<or> s \<noteq> 1"
  show "Dirichlet_L n \<chi> s \<noteq> 0"
  proof (cases "Re s \<ge> 1")
    case True
    thus ?thesis using dirichlet_character_Re_ge_1_nonzero[OF \<chi> _ pole] by simp
  next
    case False
    thus ?thesis using assms \<chi> s unfolding dirichlet_L_zeros_on_line_def by force
  qed
qed

text \<open>Lean: \<open>LFunction_eq_zero_re_of_isPrimitive\<close>.\<close>
theorem primitive_zeros_on_line_if_zeros_on_line:
  assumes "dirichlet_L_zeros_on_line"
  shows   "primitive_dirichlet_L_zeros_on_line"
  using assms primitive_dirichlet_character_imp
  unfolding dirichlet_L_zeros_on_line_def primitive_dirichlet_L_zeros_on_line_def by blast

theorem zeros_on_line_if_primitive_zeros_on_line:
  assumes "primitive_dirichlet_L_zeros_on_line"
  shows   "dirichlet_L_zeros_on_line"
  unfolding dirichlet_L_zeros_on_line_def
proof (intro allI impI)
  fix n \<chi> s
  assume \<chi>: "dirichlet_character n \<chi>" and s: "0 < Re s" "Re s < 1" and zero: "Dirichlet_L n \<chi> s = 0"
  from s have "s \<noteq> 1" by auto
  then obtain m \<psi> where "primitive_dirichlet_character m \<psi>" "Dirichlet_L m \<psi> s = 0"
    using dirichlet_character_zero_primitive[OF \<chi> s(1) _ zero] by auto
  thus "Re s = 1 / 2" using assms s unfolding primitive_dirichlet_L_zeros_on_line_def by blast
qed

corollary L_statements_equivalent:
  "dirichlet_L_nonvanishing_right_of_half \<longleftrightarrow> dirichlet_L_zeros_on_line"
  "dirichlet_L_zeros_on_line \<longleftrightarrow> primitive_dirichlet_L_zeros_on_line"
  using zeros_on_line_if_nonvanishing nonvanishing_if_zeros_on_line
        primitive_zeros_on_line_if_zeros_on_line zeros_on_line_if_primitive_zeros_on_line
  by blast+

section \<open>The Riemann hypothesis\<close>

text \<open>The modulus-1 case of the statements on L-functions.\<close>
theorem riemann_hypothesis_if_zeros_on_line:
  assumes "dirichlet_L_zeros_on_line"
  shows   "riemann_hypothesis"
  unfolding riemann_hypothesis_def
proof (intro allI impI)
  fix s :: complex
  assume zero: "zeta s = 0" and triv: "\<nexists>n::nat. s = -2 * (of_nat n + 1)" and pole: "s \<noteq> 1"
  have "\<not>(\<exists>n::nat. n > 0 \<and> even n \<and> s = - of_nat n)"
  proof
    assume "\<exists>n::nat. n > 0 \<and> even n \<and> s = - of_nat n"
    then obtain n :: nat where n: "n > 0" "even n" "s = - of_nat n" by blast
    then obtain b where b: "n = 2 * b" by (auto elim!: evenE)
    with n have "b > 0" by simp
    then obtain k where "b = Suc k" using gr0_conv_Suc by auto
    with n b have "s = -2 * (of_nat k + 1)" by simp
    thus False using triv by blast
  qed
  hence "Re s \<in> {0<..<1}" using zeta_zeroD[OF zero pole] by auto
  moreover have "dirichlet_character 1 (principal_dchar 1)"
    by (simp add: dirichlet_character_def)
  ultimately show "Re s = 1 / 2"
    using assms zero unfolding dirichlet_L_zeros_on_line_def by (auto simp: Dirichlet_L_1)
qed

text \<open>Lean: \<open>New.zeta_zeros_on_line\<close>.\<close>
corollary riemann_hypothesis_if_nonvanishing:
  "dirichlet_L_nonvanishing_right_of_half \<Longrightarrow> riemann_hypothesis"
  using riemann_hypothesis_if_zeros_on_line zeros_on_line_if_nonvanishing by blast

end
