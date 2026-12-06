(*  Port of Lib/Analytic/Primes/AuxiliaryPrimes.lean (statements).
    Known result: a prime in a long window (weak form of the Siegel–Walfisz theorem). From a small
    zero-free disc at 1, one prime congruent to 1 modulo a power of a fixed multiple of 4 is found,
    with its logarithm in a long window. Source: Montgomery and Vaughan, Multiplicative Number
    Theory I, 2007, Cor. 11.19. *)
theory Auxiliary_Primes
  imports Mellin_Theta Polar_Landau
begin

text \<open>
  Lean \<open>exists_norm_LFunction_le\<close>: for \<open>0 < r < 1/9\<close> there is \<open>C \<ge> 0\<close> with \<open>|L(s, \<chi>)| \<le> C q\<^bsup>2r\<^esup>\<close> on
  the disc \<open>|s - 1| \<le> r\<close>, for every modulus \<open>q\<close> and every non-principal character \<open>\<chi>\<close> mod \<open>q\<close>.
\<close>
lemma exists_norm_L_function_le:
  fixes r :: real
  assumes "0 < r" "r < 1 / 9"
  shows "\<exists>C\<ge>0. \<forall>(q::nat) \<chi> s. dirichlet_character q \<chi> \<longrightarrow> \<chi> \<noteq> principal_dchar q \<longrightarrow> dist s 1 \<le> r \<longrightarrow>
           norm (Dirichlet_L q \<chi> s) \<le> C * of_nat q powr (2 * r)"
  sorry

text \<open>
  Lean \<open>eventually_mul_norm_deriv_entireL_lt\<close>: let \<open>M > 0\<close> be a multiple of \<open>4\<close> and \<open>A\<close> natural.
  For small \<open>\<eta> > 0\<close>, all \<open>k \<ge> 2\<close> with \<open>M\<^sup>k \<le> \<eta>\<^bsup>-A\<^esup>\<close>, all characters \<open>\<chi>\<close> mod \<open>M\<^sup>k\<close> and \<open>|s - 1| \<le> \<eta>\<close>, one
  has \<open>\<eta> |L\<^sup>~'(s, \<chi>)| < |L\<^sup>~(s, \<chi>)|\<close>, where \<open>L\<^sup>~\<close> is \<^const>\<open>entire_L\<close>.
\<close>
lemma eventually_mul_norm_deriv_entire_L_lt:
  fixes A M :: nat
  assumes "M > 0" "4 dvd M"
  shows "\<forall>\<^sub>F \<eta> in at_right (0::real). \<forall>k>1. \<forall>\<chi> s. dirichlet_character (M ^ k) \<chi> \<longrightarrow>
           of_nat (M ^ k) \<le> inverse (\<eta> ^ A) \<longrightarrow> dist s 1 \<le> \<eta> \<longrightarrow>
           \<not> norm (entire_L (M ^ k) \<chi> s) \<le> \<eta> * norm (deriv (entire_L (M ^ k) \<chi>) s)"
  sorry

text \<open>
  Lean \<open>exists_prime_modEq_one_log_mem\<close>: let \<open>M > 0\<close> be a multiple of \<open>4\<close> and \<open>A\<close> natural. For
  large \<open>W\<close>, all \<open>k \<ge> 2\<close> with \<open>M\<^sup>k \<le> W\<^sup>A\<close> and all \<open>U\<close> in \<open>[W, W\<^sup>A]\<close>, there is a prime \<open>p \<equiv> 1 mod M\<^sup>k\<close>
  with \<open>U \<le> log p \<le> U + W\<close>.
\<close>
lemma exists_prime_modeq_one_log_mem:
  fixes M A :: nat
  assumes "M > 0" "4 dvd M"
  shows "\<forall>\<^sub>F W in at_top. \<forall>k>1. real (M ^ k) \<le> W ^ A \<longrightarrow>
           (\<forall>U\<in>{W..W ^ A}. \<exists>p. prime p \<and> [p = 1] (mod M ^ k) \<and> ln (real p) \<in> {U..U + W})"
  sorry

end
