(*  Port of New/RealPlace/FrameNorm.lean (statements only).

    Set-up: size bookkeeping. Basic properties of frame vectors and the size function modulo the
    Bessel subgroup. Norm bounds for unitary elements from bounded frames and bounded dual frames.

    Lean \<open>y : \<SS>.G\<^sub>1\<close> is a matrix \<open>y \<in> G\<^sub>1 \<SS>\<close>; indices \<open>a : Fin (\<rho>+1)\<close> are \<open>a \<in> fidx \<SS>\<close>; \<open>\<parallel>y.1.1\<parallel>\<close> is
    \<open>bnorm \<SS> y\<close> (see RealPlace_Bessel_Prereqs). *)
theory Frame_Norm
  imports RealPlace_Bessel_Prereqs
begin

text \<open>Lean \<open>continuous_frameVector\<close>.\<close>
lemma continuous_frame_vector:
  fixes \<SS> :: "'k::finite shape"
  assumes "a \<in> fidx \<SS>"
  shows "continuous_on (G\<^sub>1 \<SS>) (\<lambda>y. frame_vector \<SS> y a)"
  sorry

text \<open>Lean \<open>frameVector_mul\<close>: the frame vectors of \<open>s y\<close> and of \<open>y\<close> agree for \<open>s\<close> in
  \<open>\<UU>\<^sup>0 \<squnion> H\<close>.\<close>
lemma frame_vector_mul:
  fixes \<SS> :: "'k::finite shape"
  assumes "y \<in> G\<^sub>1 \<SS>" and "s \<in> bsup \<SS> (bessel_U0\<^sub>1 \<SS>) (bessel_H\<^sub>1 \<SS>)" and "a \<in> fidx \<SS>"
  shows "frame_vector \<SS> (bmul \<SS> s y) a = frame_vector \<SS> y a"
  sorry

text \<open>Lean \<open>frameVector_eq_sum\<close>.\<close>
lemma frame_vector_eq_sum:
  fixes \<SS> :: "'k::finite shape"
  assumes "y \<in> G\<^sub>1 \<SS>" and "s \<in> bessel_U\<^sub>1 \<SS>" and "a \<in> fidx \<SS>"
  shows "frame_vector \<SS> y a =
           (\<lambda>i. \<Sum>b\<in>fidx \<SS>. frame_matrix \<SS> s b a * frame_vector \<SS> (bmul \<SS> s y) b i)"
  sorry

text \<open>Lean \<open>norm_frameVector_le\<close>.\<close>
lemma norm_frame_vector_le:
  fixes \<SS> :: "'k::finite shape"
  assumes "y \<in> G\<^sub>1 \<SS>" and "a \<in> fidx \<SS>"
  shows "vnorm2 (bidx \<SS>) (frame_vector \<SS> y a) \<le> bnorm \<SS> y"
  sorry

text \<open>Lean \<open>norm_sum_le_mul_norm_sum_frameVector\<close>. The finite type \<open>\<iota>\<close> is the finite set \<open>A\<close>.\<close>
lemma norm_sum_le_mul_norm_sum_frame_vector:
  fixes \<SS> :: "'k::finite shape" and A :: "'t set" and c :: "'t \<Rightarrow> complex"
  assumes "y \<in> G\<^sub>1 \<SS>" and "s \<in> G\<^sub>1 \<SS>" and "finite A" and "e ` A \<subseteq> fidx \<SS>" and "i \<in> bidx \<SS>"
  shows "cmod (\<Sum>a\<in>A. c a * s i (bessel_frame \<SS> (e a)))
           \<le> bnorm \<SS> (bmul \<SS> s y) * vnorm2 (bidx \<SS>) (\<lambda>l. \<Sum>a\<in>A. c a * frame_vector \<SS> y (e a) l)"
  sorry

text \<open>Lean \<open>besselSize_le\<close>.\<close>
lemma bessel_size_le:
  fixes \<SS> :: "'k::finite shape"
  assumes "y \<in> G\<^sub>1 \<SS>" and "s \<in> bessel_S\<^sub>1 \<SS>"
  shows "bessel_size \<SS> y \<le> bnorm \<SS> (bmul \<SS> s y) + 1"
  sorry

text \<open>Lean \<open>exists_norm_le_of_besselSize_le\<close>: if \<open>bessel_size y \<le> T\<close>, then some \<open>u\<close> in the Bessel
  unipotent group \<open>\<UU>\<close> has operator norm \<open>\<parallel>u y\<parallel> \<le> T\<close>.\<close>
lemma exists_norm_le_of_bessel_size_le:
  fixes \<SS> :: "'k::finite shape"
  assumes "y \<in> G\<^sub>1 \<SS>" and "bessel_size \<SS> y \<le> T"
  shows "\<exists>u\<in>bessel_U\<^sub>1 \<SS>. bnorm \<SS> (bmul \<SS> u y) \<le> T"
  sorry

text \<open>Lean \<open>besselSize_besselS_mul\<close>.\<close>
lemma bessel_size_bessel_S_mul:
  fixes \<SS> :: "'k::finite shape"
  assumes "y \<in> G\<^sub>1 \<SS>" and "s \<in> bessel_S\<^sub>1 \<SS>"
  shows "bessel_size \<SS> (bmul \<SS> s y) = bessel_size \<SS> y"
  sorry

text \<open>Lean \<open>besselSize_le_norm_mul\<close>.\<close>
lemma bessel_size_le_norm_mul:
  fixes \<SS> :: "'k::finite shape"
  assumes "x \<in> G\<^sub>1 \<SS>" and "y' \<in> G\<^sub>1 \<SS>"
  shows "bessel_size \<SS> y' \<le> bnorm \<SS> (bmul \<SS> (binv \<SS> x) y') * bessel_size \<SS> x"
  sorry

text \<open>Lean \<open>continuous_besselSize\<close>.\<close>
lemma continuous_bessel_size:
  fixes \<SS> :: "'k::finite shape"
  shows "continuous_on (G\<^sub>1 \<SS>) (bessel_size \<SS>)"
  sorry

text \<open>Lean \<open>norm_inclMatrix_le_one\<close>: for an injective map \<open>e\<close> of the finite column index set
  \<open>N\<close> into the finite row index set \<open>M\<close>, the matrix \<open>inclMatrix \<complex> e\<close> has norm at most 1.\<close>
lemma norm_incl_matrix_le_one:
  fixes M :: "'m set" and N :: "'n set"
  assumes "finite M" and "finite N" and "e ` N \<subseteq> M" and "inj_on e N"
  shows "opnorm M N (incl_mat N e) \<le> 1"
  sorry

text \<open>Lean \<open>norm_J\<^sub>1\<close>.\<close>
lemma norm_J\<^sub>1:
  fixes \<SS> :: "'k::finite shape"
  shows "bnorm \<SS> (J\<^sub>1 \<SS>) = 1"
  sorry

text \<open>Lean \<open>norm_le_of_mem_frameBox\<close>: let \<open>x\<close> in \<open>G\<^sub>1\<close> have all \<open>|x\<inverse> f\<^sub>i| \<le> M\<close> and all
  \<open>|x\<inverse> e\<^sup>*\<^sub>a| \<le> M\<close>, with \<open>1 \<le> M\<close>. Then \<open>\<parallel>x\<parallel> + 1 \<le> 8 (\<rho>+1) M\<close>.\<close>
lemma norm_le_of_mem_frame_box:
  fixes \<SS> :: "'k::finite shape"
  assumes "x \<in> G\<^sub>1 \<SS>" and "x \<in> frame_box \<SS> M" and "1 \<le> M"
    and "\<forall>a<shape_rho \<SS>. vnorm2 (bidx \<SS>) (\<lambda>i. binv \<SS> x i (IdxEStar a)) \<le> M"
  shows "bnorm \<SS> x + 1 \<le> 8 * (real (shape_rho \<SS>) + 1) * M"
  sorry

text \<open>Lean \<open>norm_inner_J\<^sub>1_le\<close>.\<close>
lemma norm_inner_J\<^sub>1_le:
  fixes \<SS> :: "'k::finite shape"
  shows "cmod (cinner (bidx \<SS>) v (J\<^sub>1_vec \<SS> w)) \<le> vnorm2 (bidx \<SS>) v * vnorm2 (bidx \<SS>) w"
  sorry

text \<open>Lean \<open>realFrameGram_eq_inner\<close>.\<close>
lemma real_frame_gram_eq_inner:
  fixes \<SS> :: "'k::finite shape"
  assumes "x \<in> G\<^sub>1 \<SS>" and "y' \<in> G\<^sub>1 \<SS>" and "a' \<in> fidx \<SS>" and "b \<in> fidx \<SS>"
  shows "real_frame_gram \<SS> x a' b =
           cinner (bidx \<SS>) (frame_vector \<SS> y' a')
             (J\<^sub>1_vec \<SS> (frame_vector \<SS> (bmul \<SS> (binv \<SS> x) y') b))"
  sorry

text \<open>Lean \<open>realFrameGram_mul_invariant\<close>.\<close>
lemma real_frame_gram_mul_invariant:
  fixes \<SS> :: "'k::finite shape"
  assumes "x \<in> G\<^sub>1 \<SS>" and "s \<in> bsup \<SS> (bessel_U0\<^sub>1 \<SS>) (bessel_H\<^sub>1 \<SS>)"
  shows "real_frame_gram \<SS> (bmul \<SS> s x) = real_frame_gram \<SS> x \<and>
         real_frame_gram \<SS> (bmul \<SS> x s) = real_frame_gram \<SS> x"
  sorry

text \<open>Lean \<open>realFrameGram_eq_frameMatrix_mul\<close>.\<close>
lemma real_frame_gram_eq_frame_matrix_mul:
  fixes \<SS> :: "'k::finite shape"
  assumes "x \<in> G\<^sub>1 \<SS>" and "s \<in> bessel_U\<^sub>1 \<SS>"
  shows "real_frame_gram \<SS> x =
           fmul \<SS> (herm (frame_matrix\<^sub>1 \<SS> s)) (real_frame_gram \<SS> (bmul \<SS> s x))"
  sorry

text \<open>Lean \<open>norm_realFrameGram_le_mul\<close>.\<close>
lemma norm_real_frame_gram_le_mul:
  fixes \<SS> :: "'k::finite shape"
  assumes "x \<in> G\<^sub>1 \<SS>" and "y' \<in> G\<^sub>1 \<SS>" and "a' \<in> fidx \<SS>" and "b \<in> fidx \<SS>"
  shows "cmod (real_frame_gram \<SS> x a' b)
           \<le> vnorm2 (bidx \<SS>) (frame_vector \<SS> y' a') *
             vnorm2 (bidx \<SS>) (frame_vector \<SS> (bmul \<SS> (binv \<SS> x) y') b)"
  sorry

text \<open>Lean \<open>besselSize_le_of_dual\<close>: let \<open>V\<^sub>0, \<dots>, V\<^bsub>2\<rho>\<^esub>\<close> have lengths at most \<open>M \<ge> 1\<close>, with
  \<open>V\<^sub>a = x\<inverse> f\<^sub>a\<close> for \<open>a \<le> \<rho>\<close>, and \<open>h(V\<^sub>a, V\<^sub>b) = -1\<close> if \<open>a + b = 2\<rho>\<close>, \<open>0\<close> if \<open>a + b < 2\<rho>\<close>. Then
  \<open>bessel_size x \<le> 8 (\<rho>+1) M\<close>. (The \<open>V\<^sub>a\<close> are vectors of the standard Euclidean space, i.e.
  functions vanishing outside \<open>bidx \<SS>\<close>.)\<close>
lemma bessel_size_le_of_dual:
  fixes \<SS> :: "'k::finite shape" and V :: "nat \<Rightarrow> 'k bessel_index \<Rightarrow> complex"
  assumes "x \<in> G\<^sub>1 \<SS>" and "1 \<le> M" and "\<forall>a. V a \<in> bvecs \<SS>"
    and "\<forall>a\<in>fidx \<SS>. frame_vector \<SS> x a = V a"
    and "\<forall>a\<le>2 * shape_rho \<SS>. vnorm2 (bidx \<SS>) (V a) \<le> M"
    and "\<forall>a b. a + b \<le> 2 * shape_rho \<SS> \<longrightarrow>
           cinner (bidx \<SS>) (V a) (J\<^sub>1_vec \<SS> (V b)) = (if a + b = 2 * shape_rho \<SS> then - 1 else 0)"
  shows "bessel_size \<SS> x \<le> 8 * (real (shape_rho \<SS>) + 1) * M"
  sorry

end
