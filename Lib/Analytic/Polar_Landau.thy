(*  Port of Lib/Analytic/Landau/PolarLandau.lean (statements); the definition IsPolar is in Polar.
    Known result: Landau's lemma on Dirichlet integrals of one sign, in a form that allows real
    simple poles of non-negative residue. Source: Montgomery and Vaughan, Multiplicative Number
    Theory I, 2007, Lemma 15.1 (Widder, The Laplace Transform, 1941, II Thm 5b). *)
theory Polar_Landau
  imports Polar "../General/Quad_Twist_Lemmas"
begin

text \<open>
  Lean \<open>quadTwist_apply\<close>: for a Dirichlet character \<open>\<chi>\<close> mod \<open>N\<close>, a prime \<open>d\<close> and every integer \<open>n\<close>,
  the character \<open>quad_twist \<chi> d\<close> mod \<open>N d\<close> takes at \<open>n\<close> the value \<open>\<chi>(n) (n/d)\<close>, where \<open>(n/d)\<close> is
  the Legendre symbol. Characters are functions on the naturals here, so the integer \<open>n\<close> is
  reduced modulo \<open>N d\<close> on the left and modulo \<open>N\<close> on the right.
\<close>
lemma quad_twist_apply:
  fixes n :: int
  assumes "dirichlet_character N \<chi>" "prime d"
  shows "quad_twist \<chi> d (nat (n mod int (N * d))) =
           \<chi> (nat (n mod int N)) * of_int (Legendre n (int d))"
  sorry

text \<open>
  Lean \<open>quadTwist_ne_one\<close>: for a Dirichlet character \<open>\<chi>\<close> mod \<open>N\<close> and an odd prime \<open>d\<close> coprime to
  \<open>N\<close>, the twist of \<open>\<chi>\<close> by the Legendre symbol \<open>(\<cdot>/d)\<close>, a character mod \<open>N d\<close>, is not principal.
\<close>
lemma quad_twist_ne_one:
  assumes "dirichlet_character N \<chi>" "prime d" "d \<noteq> 2" "coprime N d"
  shows "quad_twist \<chi> d \<noteq> principal_dchar (N * d)"
  sorry

text \<open>Lean \<open>IsPolar\<close>: see \<^const>\<open>is_polar\<close> in theory \<open>Polar\<close>.\<close>

text \<open>Lean \<open>integrableOn_laplace_of_abs_le\<close>.\<close>
lemma integrable_on_laplace_of_abs_le:
  fixes E :: "real \<Rightarrow> real" and C :: real and s :: complex
  assumes "E \<in> borel_measurable borel" "\<And>v. v \<ge> 0 \<Longrightarrow> \<bar>E v\<bar> \<le> C * exp v" "2 < Re s"
  shows "set_integrable lborel {0<..} (\<lambda>v. of_real (E v) * exp ((1 - s) * of_real v))"
  sorry

text \<open>
  Lean \<open>laplace_pow\<close>, the Laplace transform of a power: for complex \<open>s\<close> with \<open>Re s > 0\<close> and every
  natural number \<open>k\<close>, \<open>\<integral>\<^sub>0\<^sup>\<infinity> t\<^sup>k e\<^bsup>-st\<^esup> dt = k! / s\<^bsup>k+1\<^esup>\<close>.
\<close>
lemma laplace_pow:
  fixes s :: complex and k :: nat
  assumes "Re (- s) < 0"
  shows "(LINT t:{0<..}|lborel. of_real t ^ k * exp (- s * of_real t)) = fact k / s ^ (k + 1)"
  sorry

text \<open>Lean \<open>analyticAt_entireL\<close>: \<^const>\<open>entire_L\<close> of a character is analytic at every point.\<close>
lemma analytic_at_entire_L:
  assumes "dirichlet_character N \<chi>"
  shows "entire_L N \<chi> analytic_on {s}"
  sorry

text \<open>Lean \<open>entireL_ne_zero\<close>.\<close>
lemma entire_L_ne_zero:
  assumes "dirichlet_character N \<chi>" "1 \<le> Re s"
  shows "entire_L N \<chi> s \<noteq> 0"
  sorry

text \<open>
  Lean \<open>LSeriesHasSum_mul_vonMangoldt\<close>: for \<open>Re s > 1\<close>, the Dirichlet series
  \<open>\<Sum>\<^bsub>n\<ge>1\<^esub> \<chi>(n) \<Lambda>(n) n\<^bsup>-s\<^esup>\<close> converges (unconditionally) to \<open>[\<chi> = 1] / (s - 1) - L\<^sup>~'/L\<^sup>~(s, \<chi>)\<close>.
\<close>
lemma l_series_has_sum_mul_von_mangoldt:
  assumes "dirichlet_character N \<chi>" "1 < Re s"
  shows "((\<lambda>n. if n = 0 then 0 else \<chi> n * of_real (mangoldt n) / of_nat n powr s) has_sum
            ((if \<chi> = principal_dchar N then 1 else 0) / (s - 1) - log_deriv (entire_L N \<chi>) s))
           UNIV"
  sorry

text \<open>
  Lean \<open>tendsto_sub_mul_logDeriv_entireL\<close>: the order of vanishing of \<open>L\<^sup>~(\<cdot>, \<chi>)\<close> at \<open>s\<close> is \<open>0\<close> iff
  \<open>L\<^sup>~(s, \<chi>) \<noteq> 0\<close>, and \<open>(z - s) L\<^sup>~'/L\<^sup>~(z, \<chi>)\<close> tends to that order as \<open>z \<rightarrow> s\<close>. Mathlib's
  \<open>analyticOrderNatAt\<close> is rendered by \<^const>\<open>zorder\<close> (they agree for a function that is analytic
  and not identically zero near \<open>s\<close>, such as \<^const>\<open>entire_L\<close>).
\<close>
lemma tendsto_sub_mul_log_deriv_entire_L:
  assumes "dirichlet_character N \<chi>"
  shows "(zorder (entire_L N \<chi>) s = 0 \<longleftrightarrow> entire_L N \<chi> s \<noteq> 0) \<and>
         ((\<lambda>z. (z - s) * log_deriv (entire_L N \<chi>) z) \<longlongrightarrow> of_int (zorder (entire_L N \<chi>) s)) (at s)"
  sorry

text \<open>
  Lean \<open>summable_taylor_of_removable\<close>, removable singularity: if \<open>s \<mapsto> (s - a) \<Psi>(s)\<close>, with value
  \<open>0\<close> at \<open>a\<close>, is analytic on the disc of radius \<open>\<epsilon>\<close> about \<open>z\<close>, \<open>a \<noteq> z\<close>, and \<open>a\<close>, \<open>\<sigma>\<close> lie in that
  disc, then the Taylor series of \<open>\<Psi>\<close> at \<open>z\<close> converges at \<open>\<sigma>\<close>.
\<close>
lemma summable_taylor_of_removable:
  fixes \<Psi> :: "complex \<Rightarrow> complex" and \<epsilon> :: real and a z \<sigma> :: complex
  assumes "(\<lambda>w. (w - a) * \<Psi> w) analytic_on ball z \<epsilon>"
    and "z \<noteq> a \<and> a \<in> ball z \<epsilon> \<and> \<sigma> \<in> ball z \<epsilon>"
  shows "(\<lambda>k. inverse (fact k) * ((\<sigma> - z) ^ k * (deriv ^^ k) \<Psi> z)) summable_on UNIV"
  sorry

text \<open>
  Lean \<open>IsPolar.landau\<close>, Landau's lemma. Let \<open>E\<close> satisfy \<^const>\<open>is_polar\<close> with residues \<open>r\<close>, and
  let \<open>\<beta> > 0\<close>. If \<open>Re r(x) \<ge> 0\<close> for all real \<open>x > \<beta>\<close> and \<open>E(v) \<le> e\<^bsup>(\<beta>-1)v\<^esup>\<close> for large \<open>v\<close>, then
  \<open>r(\<rho>) = 0\<close> whenever \<open>Re \<rho> > \<beta>\<close>.
\<close>
lemma is_polar_landau:
  fixes \<beta> :: real
  assumes "is_polar E r" "0 < \<beta>"
    and "\<And>x::real. \<beta> < x \<Longrightarrow> 0 \<le> Re (r (of_real x))"
    and "\<forall>\<^sub>F v in at_top. E v \<le> exp ((\<beta> - 1) * v)"
    and "\<beta> < Re \<rho>"
  shows "r \<rho> = 0"
  sorry

end
