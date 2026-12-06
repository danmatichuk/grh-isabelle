(*  Port of New/Endgame/OneSidedCriterion.lean (statements). *)
theory One_Sided_Criterion
  imports Prime_Error
begin

text \<open>
  One-sided criterion: let \<open>\<beta> > 1/2\<close> and \<open>a\<close> be a unit mod \<open>M\<close> such that every prime \<open>d \<equiv> a\<close> is
  \<open>\<equiv> 7 mod 8\<close>, prime to \<open>M\<close>, with \<open>R\<^sub>M(x) \<le> x\<^bsup>\<beta>-1\<^esup>\<close> for large \<open>x\<close>. Then \<^const>\<open>entire_L\<close> has no
  zero in \<open>Re s > \<beta>\<close> for any \<open>\<chi>\<close> mod \<open>M\<close>.
\<close>
lemma entire_L_ne_zero_of_prime_error_le:
  fixes M a :: nat and \<beta> :: real
  assumes "M > 0" "1 / 2 < \<beta>" "coprime a M"
    and "\<And>d. prime d \<Longrightarrow> [d = a] (mod M) \<Longrightarrow>
           (d mod 8 = 7 \<and> coprime M d) \<and> (\<forall>\<^sub>F x in at_top. prime_error d M x \<le> x powr (\<beta> - 1))"
    and "\<beta> < Re \<rho>" "dirichlet_character M \<chi>"
  shows "entire_L M \<chi> \<rho> \<noteq> 0"
  sorry

lemma is_polar_eventually_moment_le:
  assumes "is_polar E r"
  shows "\<forall>\<^sub>F R in at_right 3. \<forall>\<^sub>F t in at_top.
           (\<forall>v\<ge>0. \<bar>E v\<bar> \<le> t * exp v) \<and>
           (\<forall>k::nat. let F = (\<lambda>v. v ^ k * exp (-3 * v) * E v) in
              set_integrable lborel {0<..} F \<and> \<bar>LINT v:{0<..}|lborel. F v\<bar> \<le> fact k * t / R ^ k)"
  sorry

text \<open>
  If \<open>E\<close> and \<open>E'\<close> are polar, then for all large \<open>t\<close> and every \<open>X\<close> in \<open>[0, e\<^sup>t]\<close> there is \<open>u\<close> in
  \<open>[t, t\<^sup>2]\<close> with \<open>E(u) - X E'(u) \<le> e\<^bsup>-t\<^esup>\<close>.
\<close>
lemma is_polar_exists_window_sub_mul_le:
  assumes "is_polar E r" "is_polar E' r'"
  shows "\<forall>\<^sub>F t in at_top. \<forall>X\<in>{0..exp t}. \<exists>u\<in>{t..t\<^sup>2}. E u - X * E' u \<le> exp (-t)"
  sorry

end
