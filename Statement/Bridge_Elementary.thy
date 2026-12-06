(*  The core statement in the elementary form that is ported from Lean
    (grh-lean/grh-compact/Bridge/GRHBridge.lean, GRHBridge.NonvanishingElementary), and its
    consequence, the core statement on the AFP's L-functions.

    The vocabulary is defined for any field 'c with "real and imaginary parts" re, im into an
    ordered field 'r, so that the same definitions serve for HOL's complex numbers (re = Re,
    im = Im) and for the types that the CIC port produces for Lean's \<complex> and \<real>
    (Bridge_Port). Each definition mirrors one Lean definition of GRHBridge.
*)
theory Bridge_Elementary
  imports Bridge_Uniqueness
begin

section \<open>The vocabulary\<close>

text \<open>\<open>GRHBridge.nsq\<close>: the squared modulus.\<close>
definition nsq :: "('c \<Rightarrow> 'r) \<Rightarrow> ('c \<Rightarrow> 'r) \<Rightarrow> 'c \<Rightarrow> 'r::linordered_field" where
  "nsq re im z = re z * re z + im z * im z"

text \<open>\<open>GRHBridge.psum\<close>: partial sums, by recursion.\<close>
primrec psum :: "(nat \<Rightarrow> 'c::comm_monoid_add) \<Rightarrow> nat \<Rightarrow> 'c" where
  "psum f 0 = 0"
| "psum f (Suc m) = psum f m + f m"

text \<open>\<open>GRHBridge.ElemSums\<close>\<close>
definition elem_sums ::
    "('c::ab_group_add \<Rightarrow> 'r::linordered_field) \<Rightarrow> ('c \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'c) \<Rightarrow> 'c \<Rightarrow> bool" where
  "elem_sums re im f l \<longleftrightarrow> (\<forall>e>0. \<exists>N. \<forall>m\<ge>N. nsq re im (psum f m - l) < e)"

text \<open>\<open>GRHBridge.ElemDifferentiableAt\<close>\<close>
definition elem_differentiable_at ::
    "('c::ring \<Rightarrow> 'r::linordered_field) \<Rightarrow> ('c \<Rightarrow> 'r) \<Rightarrow> ('c \<Rightarrow> 'c) \<Rightarrow> 'c \<Rightarrow> bool" where
  "elem_differentiable_at re im F z \<longleftrightarrow>
     (\<exists>D. \<forall>e>0. \<exists>d>0. \<forall>h. nsq re im h < d \<longrightarrow>
        nsq re im (F (z + h) - F z - D * h) \<le> e * nsq re im h)"

text \<open>\<open>GRHBridge.ElemCharacter\<close>\<close>
definition elem_character :: "nat \<Rightarrow> (nat \<Rightarrow> 'c::field) \<Rightarrow> bool" where
  "elem_character n \<chi> \<longleftrightarrow> 0 < n \<and> \<chi> 1 = 1 \<and> (\<forall>a b. \<chi> (a * b) = \<chi> a * \<chi> b) \<and>
     (\<forall>a. \<chi> (a + n) = \<chi> a) \<and> (\<forall>a. \<chi> a = 0 \<longleftrightarrow> \<not> coprime a n)"

text \<open>\<open>GRHBridge.NonPrincipal\<close>\<close>
definition non_principal :: "nat \<Rightarrow> (nat \<Rightarrow> 'c::field) \<Rightarrow> bool" where
  "non_principal n \<chi> \<longleftrightarrow> (\<exists>k. coprime k n \<and> \<chi> k \<noteq> 1)"

text \<open>\<open>GRHBridge.ElemPower\<close>: what pins down \<open>P k s = k powr s\<close>.\<close>
definition elem_power ::
    "('c::field \<Rightarrow> 'r::linordered_field) \<Rightarrow> ('c \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'c \<Rightarrow> 'c) \<Rightarrow> bool" where
  "elem_power re im P \<longleftrightarrow>
     (\<forall>k s t. P k (s + t) = P k s * P k t) \<and> (\<forall>k. P k 1 = of_nat k) \<and>
     (\<forall>k s. im s = 0 \<longrightarrow> im (P k s) = 0) \<and> (\<forall>k. elem_differentiable_at re im (P k) 0)"

text \<open>\<open>GRHBridge.NonvanishingElementary\<close>\<close>
definition nonvanishing_elementary :: "('c::field \<Rightarrow> 'r::linordered_field) \<Rightarrow> ('c \<Rightarrow> 'r) \<Rightarrow> bool" where
  "nonvanishing_elementary re im \<longleftrightarrow>
     (\<forall>P. elem_power re im P \<longrightarrow>
       (\<forall>n \<chi> F. elem_character n \<chi> \<longrightarrow>
          (\<forall>s. 1 < re s \<longrightarrow> elem_sums re im (\<lambda>k. \<chi> k * P k (- s)) (F s)) \<longrightarrow>
          (\<forall>s. non_principal n \<chi> \<or> s \<noteq> 1 \<longrightarrow> elem_differentiable_at re im F s) \<longrightarrow>
          (\<forall>s. 1 < re s + re s \<longrightarrow> non_principal n \<chi> \<or> s \<noteq> 1 \<longrightarrow> F s \<noteq> 0)))"

text \<open>The statement on HOL's complex numbers.\<close>
abbreviation dirichlet_L_nonvanishing_elementary :: bool where
  "dirichlet_L_nonvanishing_elementary \<equiv> nonvanishing_elementary Re Im"

section \<open>On the complex numbers: the elementary notions are HOL's\<close>

lemma psum_eq: "psum f m = (\<Sum>k<m. f k)"
  by (induction m) simp_all

lemma nsq_complex: "nsq Re Im z = norm z ^ 2"
  unfolding nsq_def cmod_power2 by (simp add: power2_eq_square)

lemma nsq_complex_less_power2: "e \<ge> 0 \<Longrightarrow> nsq Re Im z < e\<^sup>2 \<longleftrightarrow> norm z < e"
  by (auto simp: nsq_complex intro: power_strict_mono dest: power2_less_imp_less)

lemma all_pos_iff_power2: "(\<forall>e>0. P e) \<longleftrightarrow> (\<forall>e>0. P ((e::real)\<^sup>2))"
proof safe
  fix e :: real assume *: "\<forall>e>0. P (e\<^sup>2)" "e > 0"
  thus "P e" using spec[OF *(1), of "sqrt e"] by simp
next
  fix e :: real assume "\<forall>e>0. P e" "e > 0"
  thus "P (e\<^sup>2)" by simp
qed

lemma elem_sums_complex_iff: "elem_sums Re Im f l \<longleftrightarrow> f sums l"
  unfolding elem_sums_def psum_eq
  by (subst all_pos_iff_power2) (simp add: nsq_complex_less_power2 sums_def lim_sequentially dist_norm)

lemma elem_differentiable_complex_iff:
  "elem_differentiable_at Re Im F z \<longleftrightarrow> F field_differentiable at z"
proof -
  define G where "G = (\<lambda>D h. F (z + h) - F z - D * h)"
  have quot: "norm ((F (z + h) - F z) / h - D) = norm (G D h) / norm h" if "h \<noteq> 0" for D h
  proof -
    have "(F (z + h) - F z) / h - D = G D h / h" using that by (simp add: G_def field_simps)
    thus ?thesis by (simp add: norm_divide)
  qed
  have "(\<forall>e>0. \<exists>d>0. \<forall>h. nsq Re Im h < d \<longrightarrow> nsq Re Im (G D h) \<le> e * nsq Re Im h) \<longleftrightarrow>
        (\<forall>r>0. \<exists>s>0. \<forall>h. h \<noteq> 0 \<and> norm h < s \<longrightarrow> norm ((F (z + h) - F z) / h - D) < r)" for D
  proof safe
    fix r :: real assume A: "\<forall>e>0. \<exists>d>0. \<forall>h. nsq Re Im h < d \<longrightarrow> nsq Re Im (G D h) \<le> e * nsq Re Im h"
      and r: "r > 0"
    from A[rule_format, of "(r / 2)\<^sup>2"] r obtain d where
      d: "d > 0" "\<And>h. nsq Re Im h < d \<Longrightarrow> nsq Re Im (G D h) \<le> (r / 2)\<^sup>2 * nsq Re Im h" by auto
    show "\<exists>s>0. \<forall>h. h \<noteq> 0 \<and> norm h < s \<longrightarrow> norm ((F (z + h) - F z) / h - D) < r"
    proof (intro exI[of _ "sqrt d"] conjI allI impI)
      fix h :: complex assume h: "h \<noteq> 0 \<and> norm h < sqrt d"
      hence "nsq Re Im h < d" using d(1) by (simp add: nsq_complex_less_power2[symmetric])
      hence "norm (G D h) ^ 2 \<le> (r / 2) ^ 2 * norm h ^ 2"
        using d(2) by (simp add: nsq_complex)
      also have "\<dots> = (r / 2 * norm h) ^ 2" by (simp only: power_mult_distrib)
      finally have "norm (G D h) \<le> r / 2 * norm h"
        by (rule power2_le_imp_le) (use r in simp)
      hence "norm (G D h) / norm h \<le> r / 2" using h by (simp add: divide_le_eq)
      hence "norm (G D h) / norm h < r" using r by linarith
      thus "norm ((F (z + h) - F z) / h - D) < r" using h quot[of h D] by simp
    qed (use d in auto)
  next
    fix e :: real
    assume B: "\<forall>r>0. \<exists>s>0. \<forall>h. h \<noteq> 0 \<and> norm h < s \<longrightarrow> norm ((F (z + h) - F z) / h - D) < r"
      and e: "e > 0"
    from B[rule_format, of "sqrt e"] e obtain s where
      s: "s > 0" "\<And>h. h \<noteq> 0 \<Longrightarrow> norm h < s \<Longrightarrow> norm ((F (z + h) - F z) / h - D) < sqrt e" by auto
    show "\<exists>d>0. \<forall>h. nsq Re Im h < d \<longrightarrow> nsq Re Im (G D h) \<le> e * nsq Re Im h"
    proof (intro exI[of _ "s\<^sup>2"] conjI allI impI)
      fix h :: complex assume h: "nsq Re Im h < s\<^sup>2"
      show "nsq Re Im (G D h) \<le> e * nsq Re Im h"
      proof (cases "h = 0")
        case True thus ?thesis by (simp add: G_def nsq_def)
      next
        case False
        have "norm h < s" using h s(1) by (simp add: nsq_complex_less_power2)
        hence "norm (G D h) / norm h < sqrt e" using s(2)[OF False] quot[OF False] by simp
        hence "norm (G D h) < sqrt e * norm h" using False by (simp add: divide_less_eq)
        hence "norm (G D h) ^ 2 \<le> (sqrt e * norm h) ^ 2"
          by (intro power_mono) auto
        thus ?thesis using e by (simp add: nsq_complex power_mult_distrib)
      qed
    qed (use s in auto)
  qed
  hence "elem_differentiable_at Re Im F z \<longleftrightarrow>
           (\<exists>D. (\<lambda>h. (F (z + h) - F z) / h) \<midarrow>0\<rightarrow> D)"
    unfolding elem_differentiable_at_def G_def by (simp add: LIM_eq)
  also have "\<dots> \<longleftrightarrow> F field_differentiable at z"
    by (simp add: field_differentiable_def DERIV_def)
  finally show ?thesis .
qed

lemma holomorphic_on_iff_elem:
  "open A \<Longrightarrow> f holomorphic_on A \<longleftrightarrow> (\<forall>z\<in>A. elem_differentiable_at Re Im f z)"
  by (simp add: elem_differentiable_complex_iff holomorphic_on_open field_differentiable_def)

lemma elem_character_iff: "elem_character n \<chi> \<longleftrightarrow> dirichlet_character n \<chi>"
proof
  assume *: "elem_character n \<chi>"
  show "dirichlet_character n \<chi>"
  proof (cases "n = 1")
    case True
    have "\<chi> a = 1" for a
    proof (induction a)
      case 0
      have "\<chi> 0 = \<chi> (0 + 1)" using * True by (simp only: elem_character_def)
      thus ?case using * by (simp add: elem_character_def)
    next
      case (Suc a)
      have "\<chi> (Suc a) = \<chi> (a + 1)" by simp
      also have "\<dots> = \<chi> a" using * True by (simp only: elem_character_def)
      finally show ?case using Suc by simp
    qed
    thus ?thesis using True by (auto simp: dirichlet_character_def principal_dchar_1_eq)
  next
    case False
    with * have n: "n > 1" by (auto simp: elem_character_def)
    have "dcharacter n \<chi>"
      using * n by unfold_locales (auto simp: elem_character_def)
    thus ?thesis by (simp add: dirichlet_character_def)
  qed
next
  assume "dirichlet_character n \<chi>"
  thus "elem_character n \<chi>"
  proof (cases rule: dirichlet_character_cases)
    case 1
    thus ?thesis by (simp add: elem_character_def principal_dchar_1_eq)
  next
    case 2
    interpret dcharacter n "residue_mult_group n" \<chi> using 2 by simp
    show ?thesis using n by (auto simp: elem_character_def periodic eq_zero_iff)
  qed
qed

lemma non_principal_iff:
  assumes "dirichlet_character n \<chi>"
  shows   "non_principal n \<chi> \<longleftrightarrow> \<chi> \<noteq> principal_dchar n"
  using assms
proof (cases rule: dirichlet_character_cases)
  case 1
  thus ?thesis by (simp add: non_principal_def principal_dchar_1_eq)
next
  case 2
  interpret dcharacter n "residue_mult_group n" \<chi> using 2 by simp
  show ?thesis
  proof
    assume "non_principal n \<chi>"
    then obtain k where "coprime k n" "\<chi> k \<noteq> 1" by (auto simp: non_principal_def)
    thus "\<chi> \<noteq> principal_dchar n" by auto
  next
    assume "\<chi> \<noteq> principal_dchar n"
    then obtain k where k: "\<chi> k \<noteq> principal_dchar n k" by auto
    hence "coprime k n" by (cases "coprime k n") (auto simp: eq_zero)
    with k show "non_principal n \<chi>" by (auto simp: non_principal_def)
  qed
qed

lemma elem_power_powr: "elem_power Re Im (\<lambda>k s. of_nat k powr s)"
  unfolding elem_power_def
proof (intro conjI allI impI)
  fix k :: nat and s t :: complex
  show "of_nat k powr (s + t) = of_nat k powr s * of_nat k powr t"
    by (cases "k = 0") (simp_all add: powr_add)
  show "of_nat k powr 1 = (of_nat k :: complex)"
    by (cases "k = 0") simp_all
next
  fix k :: nat and s :: complex assume "Im s = 0"
  hence s: "s = of_real (Re s)" by (simp add: complex_eq_iff)
  have "(of_nat k :: complex) powr s = of_real (real k) powr of_real (Re s)"
    using s by (metis of_real_of_nat_eq)
  also have "\<dots> = of_real (real k powr Re s)" by (rule powr_of_real) simp
  finally show "Im (of_nat k powr s) = 0" by simp
next
  fix k :: nat
  show "elem_differentiable_at Re Im (\<lambda>s. of_nat k powr s) 0"
  proof (cases "k = 0")
    case True thus ?thesis by (simp add: elem_differentiable_complex_iff)
  next
    case False
    have "(\<lambda>s. (of_nat k :: complex) powr s) holomorphic_on UNIV"
      using False by (intro holomorphic_intros) auto
    thus ?thesis
      by (simp add: elem_differentiable_complex_iff holomorphic_on_imp_differentiable_at)
  qed
qed

section \<open>The elementary statement gives the core statement\<close>

theorem nonvanishing_if_elementary:
  assumes dirichlet_L_nonvanishing_elementary
  shows   dirichlet_L_nonvanishing_right_of_half
  unfolding dirichlet_L_nonvanishing_right_of_half_def
proof (intro allI impI)
  fix n \<chi> s
  assume \<chi>: "dirichlet_character n \<chi>" and s: "1 / 2 < Re s" and pole: "\<chi> \<noteq> principal_dchar n \<or> s \<noteq> 1"
  have np: "non_principal n \<chi> \<longleftrightarrow> \<chi> \<noteq> principal_dchar n" by (rule non_principal_iff[OF \<chi>])
  have sums: "\<forall>z. 1 < Re z \<longrightarrow> elem_sums Re Im (\<lambda>k. \<chi> k * of_nat k powr (- z)) (Dirichlet_L n \<chi> z)"
    using sums_dirichlet_character_L[OF \<chi>] by (simp add: elem_sums_complex_iff)
  have "\<forall>z\<in>L_domain n \<chi>. elem_differentiable_at Re Im (Dirichlet_L n \<chi>) z"
    using holomorphic_on_L_domain[OF \<chi>] by (subst (asm) holomorphic_on_iff_elem) auto
  hence diff: "\<forall>z. non_principal n \<chi> \<or> z \<noteq> 1 \<longrightarrow> elem_differentiable_at Re Im (Dirichlet_L n \<chi>) z"
    by (auto simp: L_domain_iff np)
  have "elem_character n \<chi>" using \<chi> by (simp add: elem_character_iff)
  with assms elem_power_powr sums diff s pole np show "Dirichlet_L n \<chi> s \<noteq> 0"
    unfolding nonvanishing_elementary_def by force
qed

end
