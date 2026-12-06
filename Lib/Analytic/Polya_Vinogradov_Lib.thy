(*  Port of Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean (statements).
    Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character,
    for initial intervals, with the explicit bound 2 \<surd>q (1 + log q).
    (The AFP theory Gauss_Sums.Polya_Vinogradov has related results, with other constants.) *)
theory Polya_Vinogradov_Lib
  imports "../General/Quad_Twist_Lemmas"
begin

text \<open>
  Lean \<open>norm_gaussSum_of_isPrimitive\<close>: the Gauss sum \<open>\<Sum>\<^sub>a \<chi>(a) e\<^bsup>2\<pi>ia/q\<^esup>\<close> of a primitive
  character mod \<open>q\<close> has absolute value \<open>\<surd>q\<close>. (Mathlib's \<open>gaussSum \<chi> stdAddChar\<close> is the sum over
  all of \<open>\<int>/q\<close>; this includes \<open>q = 1\<close>, where it is \<open>\<chi> 0 = 1\<close>.)
\<close>
lemma norm_gauss_sum_of_is_primitive:
  assumes "primitive_dirichlet_character q \<chi>"
  shows "norm (\<Sum>a<q. \<chi> a * unity_root q (int a)) = sqrt (of_nat q)"
  sorry

text \<open>
  Lean \<open>polya_vinogradov\<close>: Pólya–Vinogradov inequality for a non-principal character \<open>\<chi>\<close> mod \<open>q\<close>:
  \<open>|\<Sum>\<^bsub>1\<le>v\<le>X\<^esub> \<chi>(v)| \<le> 2 \<surd>q (1 + log q)\<close> for all \<open>X\<close>.
\<close>
lemma polya_vinogradov:
  fixes X :: nat
  assumes "dirichlet_character q \<chi>" "\<chi> \<noteq> principal_dchar q"
  shows "norm (\<Sum>v\<in>{0<..X}. \<chi> v) \<le> 2 * sqrt (of_nat q) * (1 + ln (of_nat q))"
  sorry

end
