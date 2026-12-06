(*  Port of Lib/Analytic/DirichletTheta/MellinTheta.lean (statements).
    Known result: the transformation formula (in absolute value) and the Mellin transform of the
    theta series of a Dirichlet character. Source: Davenport, Multiplicative Number Theory;
    Montgomery–Vaughan ch. 10. *)
theory Mellin_Theta
  imports Polya_Vinogradov_Lib
begin

section \<open>Mathlib notions used in this file\<close>

text \<open>
  Mathlib \<open>mellin f s = \<integral> t in Ioi 0, t\<^bsup>s-1\<^esup> \<bullet> f t\<close>. The integral is taken with respect to the
  Lebesgue measure (the completion of \<^term>\<open>lborel\<close>) because Mathlib's Bochner integral only needs
  almost-everywhere measurability; for Borel measurable integrands this is the same as \<^term>\<open>lborel\<close>.
  Both sides are \<open>0\<close> when the integrand is not integrable.
\<close>
definition mellin :: "(real \<Rightarrow> complex) \<Rightarrow> complex \<Rightarrow> complex" where
  "mellin f s = (LINT t:{0<..}|lebesgue. of_real t powr (s - 1) * f t)"

text \<open>Mathlib \<open>Complex.Gamma\<real> s = \<pi>\<^bsup>-s/2\<^esup> \<Gamma>(s/2)\<close> (Deligne's archimedean Gamma factor).\<close>
definition Gamma_R :: "complex \<Rightarrow> complex" where
  "Gamma_R s = of_real pi powr (- s / 2) * Gamma (s / 2)"

text \<open>
  Mathlib \<open>LSeries c s\<close>, the sum over \<open>n\<close> of \<open>if n = 0 then 0 else c n / n\<^bsup>s\<^esup>\<close>: an unconditional
  sum with value \<open>0\<close> if the series is not (absolutely) summable. (The AFP's \<open>eval_fds\<close> uses
  conditional convergence, so it is not used here.)
\<close>
definition l_series :: "(nat \<Rightarrow> complex) \<Rightarrow> complex \<Rightarrow> complex" where
  "l_series c s = (\<Sum>\<^sub>\<infinity>n. if n = 0 then 0 else c n / of_nat n powr s)"

section \<open>Gaussian theta series\<close>

text \<open>
  Lean \<open>gaussianMonomial j x\<close>: the function \<open>g(x) = x\<^sup>j e\<^bsup>-\<pi>x\<^sup>2\<^esup>\<close> of a real variable \<open>x\<close>.
  In Lean \<open>j : Fin 2\<close>; here \<open>j\<close> is a natural number and the lemmas assume \<open>j < 2\<close>.
\<close>
definition gaussian_monomial :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "gaussian_monomial j x = x ^ j * exp (- pi * x\<^sup>2)"

text \<open>
  Lean \<open>gaussianTheta j c t\<close>: the theta series \<open>\<Sum>\<^bsub>n\<ge>1\<^esub> c(n) g(nt)\<close> with coefficients \<open>c\<close>, where
  \<open>g(x) = x\<^sup>j e\<^bsup>-\<pi>x\<^sup>2\<^esup>\<close> (an unconditional sum, \<open>0\<close> if not summable).
\<close>
definition gaussian_theta :: "nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> complex" where
  "gaussian_theta j c t = (\<Sum>\<^sub>\<infinity>n\<in>{0<..}. c n * of_real (gaussian_monomial j (of_nat n * t)))"

text \<open>
  Lean \<open>thetaTailIntegral j c r\<close>: the integral \<open>\<integral>\<^sub>r\<^sup>\<infinity> |\<theta>(t)| dt/\<surd>t\<close>, where \<open>\<theta> = gaussian_theta j c\<close>.
  (For \<open>t < 0\<close> Mathlib's \<open>\<surd>t\<close> is \<open>0\<close> and Isabelle's is \<open>-\<surd>|t|\<close>; the two integrals agree for
  \<open>r \<ge> 0\<close>, which is the only case that is used.)
\<close>
definition theta_tail_integral :: "nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> real" where
  "theta_tail_integral j c r = (LINT t:{r<..}|lborel. norm (gaussian_theta j c t) / sqrt t)"

text \<open>
  Lean \<open>gaussianMellin j\<close>: the gamma factor \<open>\<Gamma>\<^sub>j(s) = \<integral>\<^sub>0\<^sup>\<infinity> g(t) t\<^bsup>s-1\<^esup> dt\<close>, the Mellin transform of
  \<open>g(t) = t\<^sup>j e\<^bsup>-\<pi>t\<^sup>2\<^esup>\<close>.
\<close>
definition gaussian_mellin :: "nat \<Rightarrow> complex \<Rightarrow> complex" where
  "gaussian_mellin j = mellin (\<lambda>t. of_real (gaussian_monomial j t))"

text \<open>
  Lean \<open>mellin_differentiableOn_and_bounded\<close>: if \<open>f\<close> is (almost everywhere strongly) measurable
  and \<open>|f(t)| \<le> D e\<^bsup>-t\<^esup>\<close> for \<open>t > 0\<close>, then its Mellin transform is holomorphic in \<open>Re s > 0\<close> and
  bounded on the strip \<open>1/2 \<le> Re s \<le> 2\<close>. (Mathlib's \<open>AEStronglyMeasurable f volume\<close> is Lebesgue
  measurability.)
\<close>
lemma mellin_differentiable_on_and_bounded:
  fixes f :: "real \<Rightarrow> complex" and D :: real
  assumes "\<And>t. 0 < t \<Longrightarrow> norm (f t) \<le> D * exp (- t)"
    and "f \<in> borel_measurable lebesgue"
  shows "mellin f holomorphic_on {z. 0 < Re z} \<and> (\<exists>G. \<forall>z. Re z \<in> {1 / 2..2} \<longrightarrow> norm (mellin f z) \<le> G)"
  sorry

text \<open>Lean \<open>norm_gaussianMonomial_le\<close>.\<close>
lemma norm_gaussian_monomial_le:
  assumes "j < 2" "0 \<le> t"
  shows "\<bar>gaussian_monomial j t\<bar> \<le> 3 * exp (- t) ^ 2"
  sorry

text \<open>
  Lean \<open>summable_and_norm_gaussianTheta_le\<close>, the trivial bound: for \<open>j \<in> {0, 1}\<close>, \<open>|c(n)| \<le> 1\<close> and
  \<open>t > 0\<close>, the series \<open>\<Sum>\<^bsub>n\<ge>1\<^esub> c(n) g(nt)\<close>, \<open>g(x) = x\<^sup>j e\<^bsup>-\<pi>x\<^sup>2\<^esup>\<close>, converges absolutely and has modulus
  at most \<open>3 e\<^bsup>-t\<^esup> / t\<close>.
\<close>
lemma summable_and_norm_gaussian_theta_le:
  assumes "j < 2" "\<And>n. norm (c n) \<le> 1" "0 < t"
  shows "(\<lambda>n. c n * of_real (gaussian_monomial j (of_nat n * t))) summable_on {0<..} \<and>
         norm (gaussian_theta j c t) \<le> 3 * exp (- t) / t"
  sorry

text \<open>Lean \<open>gaussianMellin_eq\<close>: for \<open>Re s > 0\<close>, \<open>\<Gamma>\<^sub>j(s) = \<onehalf> \<pi>\<^bsup>-(s+j)/2\<^esup> \<Gamma>((s+j)/2)\<close>.\<close>
lemma gaussian_mellin_eq:
  assumes "j < 2" "0 < Re s"
  shows "gaussian_mellin j s = Gamma_R (s + of_nat j) / 2"
  sorry

text \<open>
  Lean \<open>mellin_gaussianTheta\<close>, Riemann's formula: if \<open>|c| \<le> 1\<close> and \<open>Re s > 1\<close>, the Mellin transform
  at \<open>s\<close> of \<open>t \<mapsto> \<Sum>\<^bsub>n\<ge>1\<^esub> c(n) g(nt)\<close>, \<open>g = gaussian_monomial j\<close>, is \<open>\<Gamma>\<^sub>j(s) \<Sum>\<^bsub>n\<ge>1\<^esub> c(n) n\<^bsup>-s\<^esup>\<close>.
\<close>
lemma mellin_gaussian_theta:
  assumes "j < 2" "\<And>n. norm (c n) \<le> 1" "1 < Re s"
  shows "mellin (gaussian_theta j c) s = gaussian_mellin j s * l_series c s"
  sorry

text \<open>
  Lean \<open>two_mul_gaussianTheta\<close>: if \<open>\<Phi>\<close> on \<open>\<int>/q\<close> satisfies \<open>\<Phi>(-x) = (-1)\<^sup>j \<Phi>(x)\<close> and \<open>\<Phi>(0) = 0\<close>, and
  \<open>\<Sum>\<^bsub>n\<in>\<int>\<^esub> \<Phi>(n) g(nt)\<close> converges to \<open>S\<close>, \<open>g = gaussian_monomial j\<close>, then \<open>S = 2 \<Sum>\<^bsub>n\<ge>1\<^esub> \<Phi>(n) g(nt)\<close>.
  A function on \<open>\<int>/q\<close> is represented by a \<open>q\<close>-periodic function on the integers.
\<close>
lemma two_mul_gaussian_theta:
  fixes \<Phi> :: "int \<Rightarrow> complex" and t :: real
  assumes "q > 0" "j < 2"
    and "\<And>x y. [x = y] (mod int q) \<Longrightarrow> \<Phi> x = \<Phi> y"
    and "\<And>x. \<Phi> (- x) = (-1) ^ j * \<Phi> x" "\<Phi> 0 = 0"
    and "((\<lambda>n::int. \<Phi> n * of_real (gaussian_monomial j (of_int n * t))) has_sum S) UNIV"
  shows "2 * gaussian_theta j (\<lambda>n. \<Phi> (int n)) t = S"
  sorry

text \<open>
  Lean \<open>poisson_summation_gaussianMonomial\<close>, Poisson summation for \<open>g = gaussian_monomial j\<close>,
  \<open>j \<le> 1\<close>: for real \<open>a\<close> and \<open>t > 0\<close>, \<open>\<Sum>\<^bsub>n\<in>\<int>\<^esub> g((n + a) t)\<close> converges to some \<open>S\<close>, and
  \<open>\<Sum>\<^bsub>n\<in>\<int>\<^esub> e\<^bsup>2\<pi>ian\<^esup> g(n/t)\<close> converges to \<open>i\<^sup>j t S\<close>.
\<close>
lemma poisson_summation_gaussian_monomial:
  fixes a t :: real
  assumes "j < 2" "0 < t"
  shows "\<exists>S. ((\<lambda>n::int. gaussian_monomial j ((of_int n + a) * t)) has_sum S) UNIV \<and>
           ((\<lambda>n::int. exp (2 * of_real pi * \<i> * of_real a * of_int n) *
                 of_real (gaussian_monomial j (of_int n * inverse t)))
              has_sum (\<i> ^ j * of_real t * of_real S)) UNIV"
  sorry

text \<open>Lean \<open>gaussianMellin_differentiableOn_and_bdd\<close>.\<close>
lemma gaussian_mellin_differentiable_on_and_bdd:
  assumes "j < 2"
  shows "gaussian_mellin j holomorphic_on {z. 0 < Re z} \<and>
         (\<exists>G. \<forall>z. Re z \<in> {1 / 2..2} \<longrightarrow> norm (gaussian_mellin j z) \<le> G)"
  sorry

text \<open>
  Lean \<open>exists_pos_le_norm_gaussianMellin\<close>: for \<open>j \<le> 1\<close>, \<open>|\<Gamma>\<^sub>j|\<close> has a positive lower bound on every
  compact subset of the half-plane \<open>Re s > 0\<close>.
\<close>
lemma exists_pos_le_norm_gaussian_mellin:
  assumes "j < 2" "compact K" "\<And>s. s \<in> K \<Longrightarrow> 0 < Re s"
  shows "\<exists>c>0. \<forall>s\<in>K. c \<le> norm (gaussian_mellin j s)"
  sorry

section \<open>Theta series of a non-principal character of parity \<open>j\<close>\<close>

text \<open>
  The remaining lemmas are about a character \<open>\<chi>\<close> mod \<open>q\<close> with \<open>\<chi> \<noteq> 1\<close> and \<open>\<chi>(-1) = (-1)\<^sup>j\<close>
  (Lean: \<open>variable (h1 : \<chi> \<noteq> 1) (hp : \<chi> (-1) = (-1) ^ j.1)\<close>, included in all of them). The value
  \<open>\<chi>(-1)\<close> is \<open>\<chi> (q - 1)\<close> for a character on the naturals.
\<close>

text \<open>
  Lean \<open>gaussianTheta_poisson_summation\<close>: for \<open>j \<le> 1\<close>, non-principal \<open>\<chi>\<close> mod \<open>q\<close> with
  \<open>\<chi>(-1) = (-1)\<^sup>j\<close> and \<open>t > 0\<close>: \<open>t |\<theta>\<^sub>\<chi>(t)| = |\<theta>\<^sub>\<phi>(1/(qt))|\<close>, where \<open>\<theta>\<^sub>c = gaussian_theta j c\<close> and
  \<open>\<phi>(n) = q\<inverse> \<Sum>\<^sub>a \<chi>(a) e\<^bsup>2\<pi>ian/q\<^esup>\<close> (Mathlib's inverse discrete Fourier transform of \<open>\<chi>\<close>).
\<close>
lemma gaussian_theta_poisson_summation:
  assumes "j < 2" "dirichlet_character q \<chi>" "\<chi> \<noteq> principal_dchar q" "\<chi> (q - 1) = (-1) ^ j"
    and "0 < t"
  shows "t * norm (gaussian_theta j \<chi> t) =
         norm (gaussian_theta j (\<lambda>n. (\<Sum>a<q. unity_root q (int (a * n)) * \<chi> a) / of_nat q)
                 (inverse (of_nat q * t)))"
  sorry

text \<open>
  Lean \<open>norm_gaussianTheta_functional_equation\<close>, the theta functional equation in absolute value:
  for \<open>j \<le> 1\<close>, primitive non-principal \<open>\<chi>\<close> mod \<open>q\<close> with \<open>\<chi>(-1) = (-1)\<^sup>j\<close> and \<open>t > 0\<close>,
  \<open>\<surd>q t |\<theta>(t)| = |\<theta>(1/(qt))|\<close>, where \<open>\<theta> = gaussian_theta j \<chi>\<close>.
\<close>
lemma norm_gaussian_theta_functional_equation:
  assumes "j < 2" "dirichlet_character q \<chi>" "\<chi> \<noteq> principal_dchar q" "\<chi> (q - 1) = (-1) ^ j"
    and "primitive_dirichlet_character q \<chi>" "0 < t"
  shows "sqrt (of_nat q) * t * norm (gaussian_theta j \<chi> t) =
         norm (gaussian_theta j \<chi> (inverse (of_nat q * t)))"
  sorry

text \<open>
  Lean \<open>norm_gaussianTheta_char_le\<close>: for a non-principal character \<open>\<chi>\<close> mod \<open>q\<close> with
  \<open>\<chi>(-1) = (-1)\<^sup>j\<close>, \<open>j \<in> {0, 1}\<close>, and \<open>t > 0\<close>: \<open>|\<Sum>\<^bsub>n\<ge>1\<^esub> \<chi>(n) g(nt)| \<le> 3 q e\<^bsup>1-t\<^esup>\<close>.
\<close>
lemma norm_gaussian_theta_char_le:
  assumes "j < 2" "dirichlet_character q \<chi>" "\<chi> \<noteq> principal_dchar q" "\<chi> (q - 1) = (-1) ^ j"
    and "0 < t"
  shows "norm (gaussian_theta j \<chi> t) \<le> 3 * of_nat q * exp 1 * exp (- t)"
  sorry

text \<open>
  Lean \<open>mellin_gaussianTheta_char\<close>: for \<open>j \<le> 1\<close> and non-principal \<open>\<chi>\<close> with \<open>\<chi>(-1) = (-1)\<^sup>j\<close>, the
  Mellin transform of \<open>t \<mapsto> \<Sum>\<^bsub>n\<ge>1\<^esub> \<chi>(n) g(nt)\<close> equals \<open>\<Gamma>\<^sub>j(s) L(s, \<chi>)\<close> for \<open>Re s > 0\<close>.
\<close>
lemma mellin_gaussian_theta_char:
  assumes "j < 2" "dirichlet_character q \<chi>" "\<chi> \<noteq> principal_dchar q" "\<chi> (q - 1) = (-1) ^ j"
    and "0 < Re s"
  shows "mellin (gaussian_theta j \<chi>) s = gaussian_mellin j s * Dirichlet_L q \<chi> s"
  sorry

text \<open>
  Lean \<open>thetaTailIntegral_zero_le_two_mul\<close>: for \<open>j \<le> 1\<close>, primitive non-principal \<open>\<chi>\<close> mod \<open>q\<close> with
  \<open>\<chi>(-1) = (-1)\<^sup>j\<close>, \<open>T > 0\<close> and \<open>q \<le> T\<^sup>2\<close>:
  \<open>\<integral>\<^sub>0\<^sup>\<infinity> |\<theta>(t)| dt/\<surd>t \<le> 2 \<integral>\<^bsub>1/T\<^esub>\<^sup>\<infinity> |\<theta>(t)| dt/\<surd>t\<close>, where \<open>\<theta> = gaussian_theta j \<chi>\<close>.
\<close>
lemma theta_tail_integral_zero_le_two_mul:
  fixes T :: real
  assumes "j < 2" "dirichlet_character q \<chi>" "\<chi> \<noteq> principal_dchar q" "\<chi> (q - 1) = (-1) ^ j"
    and "primitive_dirichlet_character q \<chi>" "0 < T" "of_nat q \<le> T\<^sup>2"
  shows "theta_tail_integral j \<chi> 0 \<le> 2 * theta_tail_integral j \<chi> (inverse T)"
  sorry

end
