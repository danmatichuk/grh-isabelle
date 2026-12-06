(*  Port of Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean (statements).
    Known result: zero density for quadratic twists by mean values over real characters. One prime
    in a given class is found whose quadratic twists have no zero up to a given height right of a
    line beyond the critical line. Source: Jutila, On mean values of Dirichlet polynomials with
    real characters, Acta Arith. 27 (1975) 191-198. *)
theory Zero_Free_Twist
  imports Auxiliary_Primes
begin

section \<open>Mathlib notions used in this file\<close>

text \<open>
  Mathlib \<open>jacobiSym a b\<close> (notation \<open>J(a | b)\<close>): the product of the Legendre symbols \<open>(a/p)\<close> over
  the prime factors \<open>p\<close> of \<open>b\<close> with multiplicity; the factor at \<open>p = 2\<close> is \<open>1\<close> for odd \<open>a\<close> and \<open>0\<close>
  for even \<open>a\<close>, and \<open>J(a | 0) = 1\<close>. (The AFP's \<open>Jacobi\<close> in \<open>Probabilistic_Prime_Tests\<close> is not in
  the base session and has the value \<open>0\<close> at \<open>b = 0\<close>.)
\<close>
definition jacobi_sym :: "int \<Rightarrow> nat \<Rightarrow> int" where
  "jacobi_sym a b = (\<Prod>p\<in>#prime_factorization b. Legendre a (int p))"

section \<open>Statements\<close>

text \<open>
  Lean \<open>norm_mul_moebius_le_one\<close>: \<open>|\<xi>(n) \<mu>(n)| \<le> 1\<close> for a character \<open>\<xi>\<close> mod \<open>N\<close>. The Lean lemma
  allows \<open>N = 0\<close>, where a character of \<open>\<int>\<close> restricted to the naturals is the indicator of \<open>1\<close>.
\<close>
lemma norm_mul_moebius_le_one:
  fixes n :: nat
  assumes "dirichlet_character N \<xi> \<or> N = 0 \<and> \<xi> = (\<lambda>n. if n = 1 then 1 else 0)"
  shows "norm (\<xi> n * moebius_mu n) \<le> 1"
  sorry

text \<open>
  Lean \<open>three_lines_bound_of_LFunction_eq_zero\<close>, three lines: for \<open>j \<le> 1\<close>, some \<open>C\<close> gives
  \<open>|\<Gamma>\<^sub>j(s)|\<^sup>2 \<le> C T\<^bsup>-2\<eta>\<^esup>\<close> whenever \<open>\<chi> \<noteq> 1\<close> is primitive mod \<open>q \<le> T\<^sup>2\<close> of parity \<open>j\<close>, \<open>L(s, \<chi>) = 0\<close>,
  \<open>1/2 + 9\<eta> \<le> Re s \<le> 1\<close>, and the integrals \<^const>\<open>theta_tail_integral\<close> from \<open>1/T\<close> of the theta
  series of \<open>\<chi>\<close> and \<open>\<mu>\<chi>\<close> total at most \<open>T\<^bsup>2\<eta>\<^esup>\<close>.
\<close>
lemma three_lines_bound_of_L_function_eq_zero:
  assumes "j < 2"
  shows "\<exists>C. \<forall>(\<eta>::real) (T::real) (q::nat) \<chi> s.
           0 < \<eta> \<longrightarrow> dirichlet_character q \<chi> \<longrightarrow> primitive_dirichlet_character q \<chi> \<longrightarrow>
           \<chi> \<noteq> principal_dchar q \<longrightarrow> \<chi> (q - 1) = (-1) ^ j \<longrightarrow> 0 < T \<longrightarrow> of_nat q \<le> T\<^sup>2 \<longrightarrow>
           theta_tail_integral j \<chi> (inverse T) +
             theta_tail_integral j (\<lambda>n. \<chi> n * moebius_mu n) (inverse T) \<le> T powr (2 * \<eta>) \<longrightarrow>
           Dirichlet_L q \<chi> s = 0 \<longrightarrow> 1 / 2 + 9 * \<eta> \<le> Re s \<longrightarrow> Re s \<le> 1 \<longrightarrow>
           (norm (gaussian_mellin j s))\<^sup>2 \<le> C / T powr (2 * \<eta>)"
  sorry

text \<open>
  Lean \<open>norm_sum_jacobiSym_le\<close>: if \<open>m \<ge> 1\<close> and neither \<open>m\<close> nor \<open>2m\<close> is a square, then
  \<open>|\<Sum>\<^bsub>1\<le>v\<le>X\<^esub> (-v/m)| \<le> 2 \<surd>m (1 + log m)\<close> for all \<open>X\<close>; the factor at \<open>2\<close> of the Jacobi symbol is the
  principal character.
\<close>
lemma norm_sum_jacobi_sym_le:
  fixes m X :: nat
  assumes "m \<noteq> 0" "\<not> (\<exists>r. m = r * r)" "\<not> (\<exists>r. 2 * m = r * r)"
  shows "norm (\<Sum>v\<in>{0<..X}. (of_int (jacobi_sym (- int v) m) :: complex))
           \<le> 2 * sqrt (of_nat m) * (1 + ln (of_nat m))"
  sorry

text \<open>
  Lean \<open>sum_sq_gaussianTheta_jacobiSym_le\<close>, mean value estimate. For \<open>j \<le> 1\<close>, \<open>\<eta> > 0\<close>,
  \<open>t \<ge> 1/T > 0\<close>, \<open>X \<le> T\<^sup>2\<close> and \<open>|c| \<le> 1\<close>:
  \<open>\<Sum>\<^bsub>1\<le>v\<le>X\<^esub> |\<Sum>\<^bsub>n\<ge>1\<^esub> c(n) (-v/n) g(nt)|\<^sup>2 \<le> C T\<^sup>2 t\<^bsup>-1-2\<eta>\<^esup>\<close>, with \<open>g = gaussian_monomial j\<close> and \<open>C = C(j, \<eta>)\<close>.
\<close>
lemma sum_sq_gaussian_theta_jacobi_sym_le:
  fixes \<eta> :: real
  assumes "j < 2" "0 < \<eta>"
  shows "\<exists>C. \<forall>T>0. \<forall>t\<ge>inverse T. \<forall>X::nat. of_nat X \<le> T\<^sup>2 \<longrightarrow>
           (\<forall>c. (\<forall>n. norm (c n) \<le> 1) \<longrightarrow>
              (\<Sum>v\<in>{0<..X}.
                 (norm (gaussian_theta j (\<lambda>n. c n * of_int (jacobi_sym (- int v) n)) t))\<^sup>2)
              \<le> C * (T\<^sup>2 * t powr (- 1 - 2 * \<eta>)))"
  sorry

text \<open>
  Lean \<open>sum_thetaTailIntegral_le\<close>: for \<open>j \<le> 1\<close>, \<open>\<eta> > 0\<close>, \<open>T > 0\<close>, \<open>X \<le> T\<^sup>2\<close> and \<open>|c| \<le> 1\<close>:
  \<open>\<Sum>\<^bsub>1\<le>v\<le>X\<^esub> \<integral>\<^bsub>1/T\<^esub>\<^sup>\<infinity> |\<Sum>\<^bsub>n\<ge>1\<^esub> c(n) (-v/n) g(nt)| dt/\<surd>t \<le> C T\<^bsup>2+\<eta>\<^esup>\<close>, with \<open>g = gaussian_monomial j\<close> and
  \<open>C = C(j, \<eta>)\<close>.
\<close>
lemma sum_theta_tail_integral_le:
  fixes \<eta> :: real
  assumes "j < 2" "0 < \<eta>"
  shows "\<exists>C. \<forall>T>0. \<forall>X::nat. of_nat X \<le> T\<^sup>2 \<longrightarrow>
           (\<forall>c. (\<forall>n. norm (c n) \<le> 1) \<longrightarrow>
              (\<Sum>v\<in>{0<..X}.
                 theta_tail_integral j (\<lambda>n. c n * of_int (jacobi_sym (- int v) n)) (inverse T))
              \<le> C * T powr (2 + \<eta>))"
  sorry

text \<open>
  Lean \<open>zero_density_quadTwist\<close>, zero-density bound for quadratic twists: for \<open>\<xi>\<close> mod \<open>N\<close>, \<open>\<eta> > 0\<close>
  and real \<open>y\<close>, only \<open>O(x\<^bsup>1-\<eta>/2\<^esup>)\<close> primes \<open>d \<le> x\<close>, \<open>d \<equiv> 7 mod 8\<close>, \<open>d \<notdivides> N\<close>, have a zero of
  \<open>L\<^sup>~(s, \<xi>\<cdot>(\<cdot>/d))\<close> with \<open>Re s \<ge> 1/2 + 9\<eta>\<close>, \<open>|Im s| \<le> y\<close>.
\<close>
lemma zero_density_quad_twist:
  fixes \<eta> y :: real
  assumes "dirichlet_character N \<xi>" "0 < \<eta>"
  shows "(\<lambda>x::nat. real (card {d\<in>{0<..x}. prime d \<and> d mod 8 = 7 \<and> coprime N d \<and>
             (\<exists>s. 1 / 2 + 9 * \<eta> \<le> Re s \<and> \<bar>Im s\<bar> \<le> y \<and> entire_L (N * d) (quad_twist \<xi> d) s = 0)}))
           \<in> O(\<lambda>x. real x powr (1 - \<eta> / 2))"
  sorry

text \<open>
  Lean \<open>exists_entireL_quadTwist_ne_zero\<close>: let \<open>\<beta> > 1/2\<close>, \<open>y\<close> real, and \<open>a\<close> a unit mod \<open>N\<close> whose
  primes are \<open>\<equiv> 7 mod 8\<close> and prime to \<open>N\<close>. For some prime \<open>d \<equiv> a\<close>, no \<open>L\<^sup>~(s, \<xi>\<cdot>(\<cdot>/d))\<close>, \<open>\<xi>\<close> mod \<open>N\<close>,
  vanishes on \<open>Re s \<ge> \<beta>\<close>, \<open>|Im s| \<le> y\<close>; \<open>L\<^sup>~\<close> is \<^const>\<open>entire_L\<close>.
\<close>
lemma exists_entire_L_quad_twist_ne_zero:
  fixes N a :: nat and \<beta> y :: real
  assumes "N > 0" "1 / 2 < \<beta>" "coprime a N"
    and "\<And>d. prime d \<Longrightarrow> [d = a] (mod N) \<Longrightarrow> d mod 8 = 7 \<and> coprime N d"
  shows "\<exists>d. prime d \<and> [d = a] (mod N) \<and>
           (\<forall>\<xi> s. dirichlet_character N \<xi> \<longrightarrow> \<beta> \<le> Re s \<longrightarrow> \<bar>Im s\<bar> \<le> y \<longrightarrow>
              entire_L (N * d) (quad_twist \<xi> d) s \<noteq> 0)"
  sorry

end
