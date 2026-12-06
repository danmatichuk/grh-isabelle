(*  AFP-side lemmas for the bridge from the Lean proof (BRIDGE.md).

    1. Uniqueness: a function holomorphic on \<complex>-{1} (on \<complex> for a non-principal character) that
       agrees with the Dirichlet series for Re s > 1 is the AFP's hurwitz_zeta / zeta /
       Dirichlet_L. This is what identifies Mathlib's hurwitzZeta, riemannZeta and
       DirichletCharacter.LFunction (defined through Mellin transforms) with the AFP's, once
       their Dirichlet series and their differentiability are carried over.
    The elementary form of the core statement, which uses these, is in Bridge_Elementary.
*)
theory Bridge_Uniqueness
  imports Statement_Defs
begin

section \<open>Uniqueness of the analytic continuation\<close>

lemma hurwitz_zeta_eqI:
  assumes "a > 0" "f holomorphic_on -{1}"
      and "\<And>s. Re s > 1 \<Longrightarrow> (\<lambda>n. (of_nat n + of_real a) powr -s) sums f s"
      and "s \<noteq> 1"
  shows   "f s = hurwitz_zeta a s"
proof (rule analytic_continuation_open[where f = f and g = "hurwitz_zeta a"])
  show "f z = hurwitz_zeta a z" if "z \<in> {z. Re z > 1}" for z
    using sums_unique2[OF assms(3) sums_hurwitz_zeta] that assms(1) by auto
qed (use assms in \<open>auto intro!: holomorphic_intros holomorphic_hurwitz_zeta open_halfspace_Re_gt
                    exI[of _ 2] connected_punctured_universe\<close>)

lemma sums_zeta':
  assumes "Re s > 1"
  shows   "(\<lambda>n. of_nat n powr -s) sums zeta s"
  using sums_zeta[OF assms] sums_Suc_iff[of "\<lambda>n. of_nat n powr -s" "zeta s"] by simp

lemma zeta_eqI:
  assumes "f holomorphic_on -{1}" "\<And>s. Re s > 1 \<Longrightarrow> (\<lambda>n. of_nat n powr -s) sums f s" "s \<noteq> 1"
  shows   "f s = zeta s"
proof (rule analytic_continuation_open[where f = f and g = zeta])
  show "f z = zeta z" if "z \<in> {z. Re z > 1}" for z
    using sums_unique2[OF assms(2) sums_zeta'] that by auto
qed (use assms in \<open>auto intro!: holomorphic_intros holomorphic_zeta open_halfspace_Re_gt
                    exI[of _ 2] connected_punctured_universe\<close>)

text \<open>The Dirichlet series of a character of any modulus converges to its L-function.\<close>
lemma sums_dirichlet_character_L:
  assumes "dirichlet_character n \<chi>" "Re s > 1"
  shows   "(\<lambda>k. \<chi> k * of_nat k powr -s) sums Dirichlet_L n \<chi> s"
  using assms(1)
proof (cases rule: dirichlet_character_cases)
  case 1
  thus ?thesis using sums_zeta'[OF assms(2)] by (simp add: Dirichlet_L_1)
next
  case 2
  thus ?thesis using dcharacter.sums_Dirichlet_L[of n \<chi> s] assms(2) by simp
qed

lemma holomorphic_dirichlet_character_L:
  assumes "dirichlet_character n \<chi>" "\<chi> \<noteq> principal_dchar n \<or> 1 \<notin> A"
  shows   "Dirichlet_L n \<chi> holomorphic_on A"
  using assms(1)
proof (cases rule: dirichlet_character_cases)
  case 1
  thus ?thesis using assms(2) holomorphic_zeta[of A] by (simp add: Dirichlet_L_1)
next
  case 2
  thus ?thesis using assms(2) by (intro holomorphic_Dirichlet_L) auto
qed

text \<open>
  The domain of holomorphy of an L-function: \<open>\<complex> - {1}\<close> for a principal character (the pole),
  \<open>\<complex>\<close> otherwise.
\<close>
definition L_domain :: "nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> complex set" where
  "L_domain n \<chi> = (if \<chi> = principal_dchar n then -{1} else UNIV)"

lemma L_domain_iff: "s \<in> L_domain n \<chi> \<longleftrightarrow> \<chi> \<noteq> principal_dchar n \<or> s \<noteq> 1"
  by (auto simp: L_domain_def)

lemma open_L_domain [intro]: "open (L_domain n \<chi>)"
  and connected_L_domain [intro]: "connected (L_domain n \<chi>)"
  by (auto simp: L_domain_def intro!: connected_punctured_universe)

lemma holomorphic_on_L_domain:
  "dirichlet_character n \<chi> \<Longrightarrow> Dirichlet_L n \<chi> holomorphic_on L_domain n \<chi>"
  by (intro holomorphic_dirichlet_character_L) (auto simp: L_domain_def)

lemma Dirichlet_L_eqI:
  assumes "dirichlet_character n \<chi>" "f holomorphic_on L_domain n \<chi>"
      and "\<And>s. Re s > 1 \<Longrightarrow> (\<lambda>k. \<chi> k * of_nat k powr -s) sums f s"
      and "s \<in> L_domain n \<chi>"
  shows   "f s = Dirichlet_L n \<chi> s"
proof (rule analytic_continuation_open[where f = f and g = "Dirichlet_L n \<chi>"])
  show "f z = Dirichlet_L n \<chi> z" if "z \<in> {z. Re z > 1}" for z
    using sums_unique2[OF assms(3) sums_dirichlet_character_L[OF assms(1)]] that by auto
  show "{z. Re z > 1} \<subseteq> L_domain n \<chi>" by (auto simp: L_domain_def)
qed (use assms in \<open>auto intro!: holomorphic_on_L_domain open_halfspace_Re_gt exI[of _ 2]\<close>)

end
