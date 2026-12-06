(*  Port of New/DiscreteSeries/MinorExpansion.lean (statements only).

    Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
    New_DS_Restriction_Lemma).
    This file: Second-order expansion of log principal minors near 1 with absolute error constants.

    The norm of matrices in this file is the Frobenius (Hilbert--Schmidt) norm \<open>frob_norm\<close>
    (Lean \<open>open Norms.Frobenius\<close>). The Lean index type \<open>n\<close> is the finite index set \<open>I\<close>. *)
theory New_DS_Minor_Expansion
  imports New_DS_Prereqs
begin

text \<open>Lean \<open>exists_det_compress_eq_exp_logOneAdd\<close>. For orthogonal projections \<open>P\<close>, \<open>Q\<close> and
  Hilbert--Schmidt norms, let \<open>\<parallel>X\<parallel> \<le> \<delta> \<le> \<onehalf>\<close>, \<open>tr([P,Q]Y) = 0\<close>, \<open>\<parallel>[P,X] - Y\<parallel> \<le> \<delta>c\<close>,
  \<open>\<parallel>Y\<parallel>, \<parallel>Q - P\<parallel> \<le> c\<close>. Then \<open>det(1 + PX) = exp(tr(Q lg X) - \<onequarter> tr Y\<^sup>2 + r)\<close> with \<open>|r| \<le> 100 \<delta> c\<^sup>2\<close>,
  where \<open>lg\<close> is \<open>log_one_add\<close>.\<close>
lemma exists_det_compress_eq_exp_log_one_add:
  fixes I :: "'n set" and P Q X Y :: "'n \<Rightarrow> 'n \<Rightarrow> complex" and \<delta> c :: real
  assumes "finite I"
    and "P \<in> mat_on I I" and "Q \<in> mat_on I I" and "X \<in> mat_on I I" and "Y \<in> mat_on I I"
    and hP: "is_star_projection I P"
    and hQ: "is_star_projection I Q"
    and h\<delta>: "\<delta> \<le> 1 / 2"
    and hX: "frob_norm I X \<le> \<delta>"
    and h0: "mat_trace I (mat_mul I (lie I P Q) Y) = 0"
    and h1: "frob_norm I (msub (lie I P X) Y) \<le> \<delta> * c"
    and hY: "frob_norm I Y \<le> c"
    and hD: "frob_norm I (msub Q P) \<le> c"
  shows "\<exists>r. mat_det I (madd (mat_one I) (mat_mul I P X)) =
           exp (mat_trace I (mat_mul I Q (log_one_add I X)) - (1 / 4) * mat_trace I (mat_mul I Y Y) + r) \<and>
         cmod r \<le> 100 * \<delta> * c\<^sup>2"
  sorry

text \<open>Lean \<open>exists_principalMinor_eq_exp\<close>. Let \<open>\<lambda>\<close> have gap \<open>h\<close>, \<open>X = g - 1\<close>, \<open>\<parallel>X\<parallel> < 10\<^sup>-\<^sup>3\<close>
  (Frobenius). Some \<open>y\<close> has \<open>\<psi>\<^sub>\<lambda>(g) = flensted_jensen(1, y)\<close> and, for \<open>k \<in> K\<close> and projectors \<open>P\<close> to
  sets \<open>p\<close> of lowest entries of \<open>\<lambda>\<close>,
  \<open>\<Delta>\<^sub>p(k\<^sup>* y k) = exp(tr(P log g) + \<parallel>[P,X]\<parallel>\<^sup>2/4 + r)\<close>, \<open>|r| \<le> 2\<cdot>10\<^sup>5 \<parallel>X\<parallel> (\<parallel>[P,X]\<parallel>\<^sup>2 + \<parallel>[P,k]\<parallel>\<^sup>2)\<close>.\<close>
lemma exists_principal_minor_eq_exp:
  fixes I :: "'n set" and \<epsilon> l :: "'n \<Rightarrow> int" and h :: real and g X :: "'n \<Rightarrow> 'n \<Rightarrow> complex"
  defines "X \<equiv> msub g (mat_one I)"
  assumes "finite I" and "is_signs I \<epsilon>"
    and hg: "has_gap I \<epsilon> l h"
    and "g \<in> u_sign I \<epsilon>"
    and "frob_norm I X < 1 / 1000"
  shows "\<exists>y\<in>mat_on I I. ds_coeff I \<epsilon> l g = flensted_jensen I \<epsilon> l (mat_one I) y \<and>
           (\<forall>p. (\<forall>i\<in>I. \<forall>j\<in>I. p i \<longrightarrow> \<not> p j \<longrightarrow> l i < l j) \<longrightarrow>
              (\<forall>k\<in>max_compact_U I \<epsilon>. \<exists>r.
                 principal_minor I (mat_mul I (mat_mul I (herm k) y) k) p =
                   exp (mat_trace I (mat_mul I (coord_proj I p) (log_one_add I X)) +
                        of_real ((frob_norm I (lie I (coord_proj I p) X))\<^sup>2 / 4) + r) \<and>
                 cmod r \<le> 200000 * frob_norm I X *
                   ((frob_norm I (lie I (coord_proj I p) X))\<^sup>2 + (frob_norm I (lie I (coord_proj I p) k))\<^sup>2)))"
  sorry

end
