(*  Port of New/DiscreteSeries/GaussianShape.lean (statements only).

    Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
    New_DS_Restriction_Lemma).
    This file: Near 1 the coefficient is explicit phase times real factor, uniform error.

    The norm of matrices in the statements of this file is the Frobenius norm (the Lean file opens
    both \<open>Norms.L2Operator\<close> and \<open>Norms.Frobenius\<close>; the Frobenius instance, opened last, is the one
    used by the statements, as the proofs and the docstrings confirm). *)
theory New_DS_Gaussian_Shape
  imports New_DS_Minor_Expansion
begin

text \<open>Lean \<open>gapWeightedNormSq w X\<close>. For an integer vector \<open>w\<close> and a complex matrix \<open>X\<close>, the real
  number \<open>\<Sum>\<^sub>i\<^sub>j |w\<^sub>i - w\<^sub>j| |X\<^sub>i\<^sub>j|\<^sup>2\<close>.\<close>
definition gap_weighted_norm_sq :: "'n set \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> ('n \<Rightarrow> 'n \<Rightarrow> complex) \<Rightarrow> real" where
  "gap_weighted_norm_sq I w X = (\<Sum>i\<in>I. \<Sum>j\<in>I. real_of_int \<bar>w i - w j\<bar> * (cmod (X i j))\<^sup>2)"

text \<open>Lean \<open>sum_norm_lie_coordProj_sq\<close>.\<close>
lemma sum_norm_lie_coord_proj_sq:
  fixes I :: "'n set" and w :: "'n \<Rightarrow> int" and X :: "'n \<Rightarrow> 'n \<Rightarrow> complex" and a :: int
  defines "a \<equiv> (\<Sum>j\<in>I. \<bar>w j\<bar>)"
  assumes "finite I" and "X \<in> mat_on I I"
  shows "(\<Sum>t\<in>{- a<..a}. (frob_norm I (lie I (coord_proj I (\<lambda>i. t \<le> w i)) X))\<^sup>2) = gap_weighted_norm_sq I w X \<and>
         (\<Sum>t\<in>{- a<..a}. mat_trace I (mat_mul I (coord_proj I (\<lambda>i. t \<le> w i)) X)) =
           (\<Sum>i\<in>I. of_int (w i + a) * X i i)"
  sorry

text \<open>Lean \<open>norm_weightMinors_sq_le_exp\<close>.\<close>
lemma norm_weight_minors_sq_le_exp:
  fixes I :: "'n set" and \<epsilon> w :: "'n \<Rightarrow> int" and k :: "'n \<Rightarrow> 'n \<Rightarrow> complex"
  assumes "finite I" and "is_signs I \<epsilon>" and "k \<in> max_compact_U I \<epsilon>"
  shows "(cmod (weight_minors I w k))\<^sup>2 \<le> exp (- (gap_weighted_norm_sq I w k / 2))"
  sorry

text \<open>Lean \<open>dsCoeff_gaussian_shape\<close>. Gaussian shape: let \<open>l = 2\<lambda>\<close> have gap \<open>500 n\<^sup>3\<close> (\<open>+ A\<close>),
  \<open>|l\<^sub>a| \<le> L\<close>, \<open>T \<ge> max(1, n\<^sup>2, n\<^sup>2 log(n + L + 1))\<close>, \<open>10\<^sup>1\<^sup>2 \<delta> T \<le> 1\<close>, \<open>\<parallel>g - 1\<parallel> \<le> \<delta>\<close> (Frobenius). Then
  \<open>|\<psi>\<^sub>\<lambda>(g) / exp tr(diag(\<Lambda>) log g) - \<kappa>| \<le> \<kappa>/10 + e\<^bsup>-100T\<^esup>\<close> for some \<open>\<kappa> \<in> [0,1]\<close>,
  \<open>log g = log_one_add (g - 1)\<close>, \<open>\<Lambda> = lowest_k_type\<close>.

  Discrete series coefficients near 1 and explicitly large Bessel functions.\<close>
lemma ds_coeff_gaussian_shape:
  fixes I :: "'n set" and \<epsilon> l :: "'n \<Rightarrow> int" and \<delta> T :: real and L A :: nat
    and g :: "'n \<Rightarrow> 'n \<Rightarrow> complex"
  assumes "finite I" and "I \<noteq> {}" and "is_signs I \<epsilon>"
    and hg: "has_large_gap I \<epsilon> l A"
    and hL: "\<forall>a\<in>I. \<bar>l a\<bar> \<le> int L"
    and "g \<in> u_sign I \<epsilon>"
    and hZ: "frob_norm I (msub g (mat_one I)) \<le> \<delta>"
    and hT: "1 \<le> T"
    and a: "real (card I) ^ 2 \<le> T"
    and b: "real (card I) ^ 2 * ln (real (card I) + real L + 1) \<le> T"
    and h\<delta>: "\<delta> * T \<le> 1 / 10 ^ 12"
  shows "\<exists>\<kappa>\<in>{0..1::real}.
           cmod (ds_coeff I \<epsilon> l g /
                 exp (mat_trace I (mat_mul I (int_diagonal I (lowest_k_type I \<epsilon> l))
                                             (log_one_add I (msub g (mat_one I))))) - of_real \<kappa>)
             \<le> \<kappa> / 10 + exp (- 100 * T)"
  sorry

end
