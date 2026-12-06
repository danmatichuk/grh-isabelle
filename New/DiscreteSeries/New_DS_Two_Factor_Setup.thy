(*  Port of New/DiscreteSeries/TwoFactorSetup.lean (statements only).

    Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
    New_DS_Restriction_Lemma).
    This file: Steep parameters, phase cancellation; integrand is large only near diagonal U(X).

    The norm of matrices in this file is the Frobenius norm.

    Encoding of the Lean variables
      \<open>{n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {\<epsilon>} (l : HCParam \<epsilon>) {\<eta>}
       (k : HCParam \<eta>) (j : S \<rightarrow>* USign \<epsilon> \<times> USign \<eta>) (\<tau> : X \<rightarrow> m) (B : \<real>) {M} (e : X \<oplus> Fin M \<simeq> n)
       (\<phi> : S \<rightarrow> \<complex>)\<close>:
    \<open>n\<close>, \<open>m\<close>, \<open>X\<close> are the finite index sets \<open>I\<close>, \<open>K\<close>, \<open>X\<close>; \<open>S\<close> is a carrier set with a product
    \<open>mul\<close>; \<open>X \<oplus> Fin M\<close> is the set \<open>sum_fin X M\<close> of \<open>'x + nat\<close>. What Lean has in the types (\<open>e\<close> is a
    bijection, \<open>\<tau>\<close> maps into \<open>m\<close>, \<open>j\<close> is a homomorphism, \<open>\<epsilon>\<close>, \<open>\<eta>\<close> are signs) is collected in the
    locale \<open>two_factor_setting\<close>; the predicates \<open>is_steep\<close>, \<open>is_two_factor\<close> have exactly the
    fields of the Lean structures. *)
theory New_DS_Two_Factor_Setup
  imports New_DS_Gaussian_Shape
begin

text \<open>Lean \<open>HCParam.phase l k x\<close>. For a pair of matrices \<open>x = (x\<^sub>1, x\<^sub>2)\<close>, the number
  \<open>tr(\<Lambda> x\<^sub>1) - tr(\<Lambda>' x\<^sub>2)\<close>, with \<open>\<Lambda>\<close>, \<open>\<Lambda>'\<close> the diagonal matrices of the weights \<open>lowest_k_type\<close> of
  \<open>l\<close> and \<open>k\<close>.\<close>
definition phase ::
  "'n set \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> 'm set \<Rightarrow> ('m \<Rightarrow> int) \<Rightarrow> ('m \<Rightarrow> int) \<Rightarrow>
    ('n \<Rightarrow> 'n \<Rightarrow> complex) \<times> ('m \<Rightarrow> 'm \<Rightarrow> complex) \<Rightarrow> complex" where
  "phase I \<epsilon> l K \<eta> k x =
     mat_trace I (mat_mul I (int_diagonal I (lowest_k_type I \<epsilon> l)) (fst x)) -
     mat_trace K (mat_mul K (int_diagonal K (lowest_k_type K \<eta> k)) (snd x))"

text \<open>Lean structure \<open>IsSteep l B e\<close> (fields \<open>sign_inl\<close>, \<open>sign_inr\<close>, \<open>weight_eq_zero\<close>,
  \<open>weight_strictAnti\<close>, \<open>weight_mem\<close>). With indices numbered by \<open>X\<close> and \<open>0 \<le> i < M\<close>: sign \<open>+\<close> and
  \<open>\<Lambda> = 0\<close> on \<open>X\<close>; on the rest, signs \<open>(-1)\<^sup>i\<close> and \<open>\<Lambda>\<close> strictly decreasing within \<open>[-3B, -B]\<close>.\<close>
definition is_steep ::
  "'n set \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> 'x set \<Rightarrow> nat \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> real \<Rightarrow> ('x + nat \<Rightarrow> 'n) \<Rightarrow> bool" where
  "is_steep I \<epsilon> X M l B e \<longleftrightarrow>
     (\<forall>x\<in>X. \<epsilon> (e (Inl x)) = 1) \<and>
     (\<forall>i<M. \<epsilon> (e (Inr i)) = (- 1) ^ i) \<and>
     (\<forall>x\<in>X. lowest_k_type I \<epsilon> l (e (Inl x)) = 0) \<and>
     (\<forall>i<M. \<forall>i'<M. i < i' \<longrightarrow> lowest_k_type I \<epsilon> l (e (Inr i')) < lowest_k_type I \<epsilon> l (e (Inr i))) \<and>
     (\<forall>i<M. real_of_int (lowest_k_type I \<epsilon> l (e (Inr i))) \<in> {- 3 * B .. - B})"

text \<open>Lean \<open>subOnePair j s\<close>. For a homomorphism \<open>j : S \<rightarrow> U(diag \<epsilon>) \<times> U(diag \<eta>)\<close> and \<open>s\<close> in \<open>S\<close>, the
  pair of matrices \<open>(g - 1, g' - 1)\<close>, where \<open>j(s) = (g, g')\<close>.\<close>
definition sub_one_pair ::
  "'n set \<Rightarrow> 'm set \<Rightarrow> ('s \<Rightarrow> ('n \<Rightarrow> 'n \<Rightarrow> complex) \<times> ('m \<Rightarrow> 'm \<Rightarrow> complex)) \<Rightarrow> 's \<Rightarrow>
    ('n \<Rightarrow> 'n \<Rightarrow> complex) \<times> ('m \<Rightarrow> 'm \<Rightarrow> complex)" where
  "sub_one_pair I K j s = (msub (fst (j s)) (mat_one I), msub (snd (j s)) (mat_one K))"

text \<open>Lean \<open>HCParam.laplaceIntegrand l k j \<phi> s\<close>. For parameters \<open>l = 2\<lambda>\<close>, \<open>k = 2\<lambda>'\<close>, \<open>j(s) = (g, g')\<close>
  and any function \<open>\<phi>\<close> on \<open>S\<close>, the function \<open>\<theta>(s) = \<psi>\<^sub>\<lambda>(g) conj(\<psi>\<^bsub>\<lambda>'\<^esub>(g')) e\<^bsup>-\<phi>(s)\<^esup>\<close>.\<close>
definition laplace_integrand ::
  "'n set \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> 'm set \<Rightarrow> ('m \<Rightarrow> int) \<Rightarrow> ('m \<Rightarrow> int) \<Rightarrow>
    ('s \<Rightarrow> ('n \<Rightarrow> 'n \<Rightarrow> complex) \<times> ('m \<Rightarrow> 'm \<Rightarrow> complex)) \<Rightarrow> ('s \<Rightarrow> complex) \<Rightarrow> 's \<Rightarrow> complex" where
  "laplace_integrand I \<epsilon> l K \<eta> k j \<phi> s =
     ds_coeff I \<epsilon> l (fst (j s)) * cnj (ds_coeff K \<eta> k (snd (j s))) * exp (- \<phi> s)"

text \<open>Lean structure \<open>IsTwoFactor l k j \<tau> B e \<phi>\<close> (it extends \<open>IsSteep l B e\<close>; fields \<open>phase_eq\<close>,
  \<open>trace_eq\<close>, \<open>phase_mul\<close>, \<open>re_phase\<close>, \<open>sign_weight_right\<close>, \<open>weight_bounds_right\<close>,
  \<open>exists_diagonal\<close>). Hypotheses for Laplace's method on \<open>S\<close>, \<open>j(s) = (g, g')\<close>: \<open>is_steep\<close>;
  \<open>\<phi> = tr \<Lambda>(g - 1) - tr \<Lambda>'(g' - 1)\<close>, additive, imaginary; \<open>tr(g - 1) = tr(g' - 1)\<close>; \<open>j(S)\<close>
  contains \<open>U(X)\<close> diagonally; sign and size conditions on \<open>\<Lambda>'\<close>.\<close>
definition is_two_factor ::
  "'s set \<Rightarrow> ('s \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> 'n set \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> 'm set \<Rightarrow> ('m \<Rightarrow> int) \<Rightarrow> ('m \<Rightarrow> int) \<Rightarrow>
    ('s \<Rightarrow> ('n \<Rightarrow> 'n \<Rightarrow> complex) \<times> ('m \<Rightarrow> 'm \<Rightarrow> complex)) \<Rightarrow> ('x \<Rightarrow> 'm) \<Rightarrow> real \<Rightarrow> 'x set \<Rightarrow> nat \<Rightarrow>
    ('x + nat \<Rightarrow> 'n) \<Rightarrow> ('s \<Rightarrow> complex) \<Rightarrow> bool" where
  "is_two_factor S mul I \<epsilon> l K \<eta> k j \<tau> B X M e \<phi> \<longleftrightarrow>
     is_steep I \<epsilon> X M l B e \<and>
     (\<forall>s\<in>S. phase I \<epsilon> l K \<eta> k (sub_one_pair I K j s) = \<phi> s) \<and>
     (\<forall>s\<in>S. mat_trace I (fst (sub_one_pair I K j s)) = mat_trace K (snd (sub_one_pair I K j s))) \<and>
     (\<forall>s\<in>S. \<forall>t\<in>S. \<phi> (mul s t) = \<phi> s + \<phi> t) \<and>
     (\<forall>s\<in>S. Re (\<phi> s) = 0) \<and>
     (\<forall>x\<in>X. \<eta> (\<tau> x) = 1 \<and> lowest_k_type K \<eta> k (\<tau> x) = 0) \<and>
     (\<forall>i\<in>K. \<forall>i'\<in>K. 0 \<le> lowest_k_type K \<eta> k i \<and>
        (\<eta> i \<noteq> \<eta> i' \<longrightarrow> real_of_int (lowest_k_type K \<eta> k i) \<le> 3 * B)) \<and>
     (\<forall>u\<in>u_one X. \<exists>s\<in>S. sub_one_pair I K j s =
        (mat_mul X (mat_mul X (incl_mat X (e \<circ> Inl)) (msub u (mat_one X)))
                   (herm (incl_mat X (e \<circ> Inl))),
         mat_mul X (mat_mul X (incl_mat X \<tau>) (msub u (mat_one X)))
                   (herm (incl_mat X \<tau>))))"

text \<open>The conditions that the Lean variables of this file carry in their types.\<close>
locale two_factor_setting =
  fixes S :: "'s set" and mul :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and I :: "'n set" and \<epsilon> :: "'n \<Rightarrow> int" and K :: "'m set" and \<eta> :: "'m \<Rightarrow> int"
    and j :: "'s \<Rightarrow> ('n \<Rightarrow> 'n \<Rightarrow> complex) \<times> ('m \<Rightarrow> 'm \<Rightarrow> complex)"
    and \<tau> :: "'x \<Rightarrow> 'm" and X :: "'x set" and M :: nat and e :: "'x + nat \<Rightarrow> 'n"
  assumes finite_I: "finite I" and finite_K: "finite K" and finite_X: "finite X"
    and signs_\<epsilon>: "is_signs I \<epsilon>" and signs_\<eta>: "is_signs K \<eta>"
    and hom_j: "u_sign_pair_hom S mul I \<epsilon> K \<eta> j"
    and \<tau>_maps: "\<tau> ` X \<subseteq> K"
    and bij_e: "bij_betw e (sum_fin X M) I"

text \<open>Lean \<open>exists_unitary_sub_one_eq_inclMatrix\<close>.\<close>
lemma exists_unitary_sub_one_eq_incl_matrix:
  fixes I :: "'n set" and \<epsilon> :: "'n \<Rightarrow> int" and X :: "'x set" and Y :: "'y set"
    and e :: "'x + 'y \<Rightarrow> 'n" and u :: "'x \<Rightarrow> 'x \<Rightarrow> complex"
  assumes "finite I" and "finite X" and "finite Y" and "is_signs I \<epsilon>"
    and "bij_betw e (Inl ` X \<union> Inr ` Y) I"
    and "u \<in> mat_on X X"
    and h: "\<forall>x\<in>X. \<epsilon> (e (Inl x)) = 1"
    and k: "mat_mul X (herm u) u = mat_one X"
  shows "\<exists>s\<in>u_sign I \<epsilon>. msub s (mat_one I) =
           mat_mul X (mat_mul X (incl_mat X (e \<circ> Inl)) (msub u (mat_one X)))
                     (herm (incl_mat X (e \<circ> Inl)))"
  sorry

text \<open>Lean \<open>norm_sq_add_re_trace_le\<close>.\<close>
lemma norm_sq_add_re_trace_le:
  fixes I :: "'n set" and \<epsilon> v w :: "'n \<Rightarrow> int" and g :: "'n \<Rightarrow> 'n \<Rightarrow> complex" and a C :: real
  assumes "finite I" and "is_signs I \<epsilon>" and "g \<in> u_sign I \<epsilon>"
    and h: "\<forall>i\<in>I. \<forall>j\<in>I. a * (real_of_int (v i))\<^sup>2 \<le> real_of_int (w i) \<and>
              (\<epsilon> i \<noteq> \<epsilon> j \<longrightarrow> real_of_int (w i) \<le> C)"
  shows "a * (frob_norm I (mat_mul I (int_diagonal I v) (msub g (mat_one I))))\<^sup>2 +
           2 * Re (mat_trace I (mat_mul I (int_diagonal I w) (msub g (mat_one I))))
         \<le> 2 * C * (frob_norm I (msub g (block_diag_part I \<epsilon> g)))\<^sup>2"
  sorry

text \<open>Lean \<open>IsTwoFactor.phase_logOneAdd\<close>.\<close>
lemma (in two_factor_setting) is_two_factor_phase_log_one_add:
  fixes l :: "'n \<Rightarrow> int" and k :: "'m \<Rightarrow> int" and B :: real and \<phi> :: "'s \<Rightarrow> complex" and s :: 's
  assumes H: "is_two_factor S mul I \<epsilon> l K \<eta> k j \<tau> B X M e \<phi>"
    and "s \<in> S"
    and a: "frob_norm I (fst (sub_one_pair I K j s)) \<le> 1 / 2"
    and b: "frob_norm K (snd (sub_one_pair I K j s)) \<le> 1 / 2"
  shows "phase I \<epsilon> l K \<eta> k
           (log_one_add I (fst (sub_one_pair I K j s)), log_one_add K (snd (sub_one_pair I K j s))) = \<phi> s"
  sorry

text \<open>Lean \<open>dsCoeff_mul_eq_of_zero_weight_block\<close>.\<close>
lemma ds_coeff_mul_eq_of_zero_weight_block:
  fixes I :: "'n set" and \<epsilon> l :: "'n \<Rightarrow> int" and X :: "'x set" and \<sigma> :: "'x \<Rightarrow> 'n"
    and u :: "'x \<Rightarrow> 'x \<Rightarrow> complex" and k g t :: "'n \<Rightarrow> 'n \<Rightarrow> complex"
  assumes "finite I" and "finite X" and "is_signs I \<epsilon>" and "\<sigma> ` X \<subseteq> I" and "u \<in> mat_on X X"
    and "k \<in> u_sign I \<epsilon>" and "g \<in> u_sign I \<epsilon>" and "t \<in> u_sign I \<epsilon>"
    and z: "\<forall>x\<in>X. \<epsilon> (\<sigma> x) = 1 \<and> lowest_k_type I \<epsilon> l (\<sigma> x) = 0"
    and hk: "msub k (mat_one I) =
               mat_mul X (incl_mat X \<sigma>) (mat_mul X u (herm (incl_mat X \<sigma>)))"
    and e: "t = mat_mul I k g"
  shows "mat_mul I (int_diagonal I (lowest_k_type I \<epsilon> l)) (msub k (mat_one I)) = (\<lambda>_ _. 0) \<and>
         ds_coeff I \<epsilon> l t = ds_coeff I \<epsilon> l g \<and>
         (frob_norm I (msub t (mat_one I)))\<^sup>2 + 2 * Re (mat_trace I (msub t (mat_one I)))
           \<le> 2 * (frob_norm I (msub g (block_diag_part I \<epsilon> g)))\<^sup>2"
  sorry

text \<open>Lean \<open>norm_dsCoeff_pow_four_le\<close>.\<close>
lemma norm_ds_coeff_pow_four_le:
  fixes I :: "'n set" and \<epsilon> l :: "'n \<Rightarrow> int" and h :: nat and g :: "'n \<Rightarrow> 'n \<Rightarrow> complex"
  assumes "finite I" and "is_signs I \<epsilon>"
    and hg: "has_large_gap I \<epsilon> l h"
    and "g \<in> u_sign I \<epsilon>"
  shows "(cmod (ds_coeff I \<epsilon> l g)) ^ 4 \<le> (inverse (1 + (frob_norm I (msub g (block_diag_part I \<epsilon> g)))\<^sup>2)) ^ h"
  sorry

text \<open>Lean \<open>IsTwoFactor.exists_near_one\<close>. Assume \<open>is_two_factor\<close>, \<open>B \<ge> 1\<close>, \<open>0 < r \<le> 1/100\<close>. If
  \<open>j(s) = (g, g')\<close> has \<open>\<parallel>g - a\<^sub>g\<parallel>\<^sup>2 + \<parallel>g' - a\<^bsub>g'\<^esub>\<parallel>\<^sup>2 \<le> r\<^sup>2\<close> (Frobenius, \<open>a\<close> the block diagonal part), some \<open>t\<close>
  has \<open>\<theta>(t) = \<theta>(s)\<close>, \<open>\<theta> = laplace_integrand\<close>, with both components of \<open>j(t) - 1\<close> of norm \<open>\<le> 10r\<close>.\<close>
lemma (in two_factor_setting) is_two_factor_exists_near_one:
  fixes l :: "'n \<Rightarrow> int" and k :: "'m \<Rightarrow> int" and B r :: real and \<phi> :: "'s \<Rightarrow> complex" and s :: 's
  assumes H: "is_two_factor S mul I \<epsilon> l K \<eta> k j \<tau> B X M e \<phi>"
    and hB: "1 \<le> B" and e0: "0 < r" and he: "r \<le> 1 / 100"
    and "s \<in> S"
    and h: "(frob_norm I (msub (fst (j s)) (block_diag_part I \<epsilon> (fst (j s)))))\<^sup>2 +
            (frob_norm K (msub (snd (j s)) (block_diag_part K \<eta> (snd (j s)))))\<^sup>2 \<le> r\<^sup>2"
  shows "\<exists>t\<in>S. laplace_integrand I \<epsilon> l K \<eta> k j \<phi> s = laplace_integrand I \<epsilon> l K \<eta> k j \<phi> t \<and>
           frob_norm I (fst (sub_one_pair I K j t)) \<le> 10 * r \<and>
           frob_norm K (snd (sub_one_pair I K j t)) \<le> 10 * r"
  sorry

end
