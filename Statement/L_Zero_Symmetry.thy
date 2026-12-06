(*  Zeros of Dirichlet L-functions in the critical strip: the reduction of a character to the
    primitive character inducing it, and the reflection s \<mapsto> 1 - s for primitive characters,
    from the AFP's functional equation of the Hurwitz zeta function and its Gauss sums.
    Lean counterpart: Lib/General/NumberTheory/ZeroSymmetry.lean (LFunction_one_sub_eq_zero),
    which uses Mathlib's DirichletCharacter.LFunction_changeLevel and the functional equation of
    completed L-functions of primitive characters.
*)
theory L_Zero_Symmetry
  imports Statement_Defs
begin

section \<open>Euler factors\<close>

lemma norm_dcharacter_le_1:
  assumes "dcharacter n \<chi>"
  shows   "norm (\<chi> k) \<le> 1"
proof -
  interpret dcharacter n "residue_mult_group n" \<chi> using assms by simp
  show ?thesis using norm[of k] by (cases "coprime k n") (auto simp: eq_zero)
qed

lemma euler_factor_nonzero:
  assumes "norm c \<le> 1" "prime p" "Re s > 0"
  shows   "1 - c / of_nat p powr s \<noteq> 0"
proof
  assume "1 - c / of_nat p powr s = 0"
  hence "c = of_nat p powr s" using assms(2) by (auto simp: field_simps)
  hence "norm c = real p powr Re s" by (simp add: norm_powr_real_powr)
  also have "\<dots> > real p powr 0"
    using assms prime_gt_1_nat[of p] by (intro powr_less_mono) auto
  finally show False using assms(1) prime_gt_0_nat[OF assms(2)] by simp
qed

lemma prod_euler_factor_nonzero:
  assumes "n > 0" "\<And>p. norm (c p) \<le> 1" "Re s > 0"
  shows   "(\<Prod>p | prime p \<and> p dvd n. (1 - c p / of_nat p powr s)) \<noteq> 0"
  using assms finite_prime_divisors[of n] euler_factor_nonzero[of _ _ s] by auto

section \<open>Reduction to the primitive character that induces a character\<close>

context dcharacter
begin

lemma Dirichlet_L_primitive_extension:
  assumes "\<chi> \<noteq> principal_dchar n" "s \<noteq> 1"
  defines "\<Phi> \<equiv> primitive_extension"
  shows   "Dirichlet_L n \<chi> s =
             (\<Prod>p | prime p \<and> p dvd n. (1 - \<Phi> p / of_nat p powr s)) * Dirichlet_L conductor \<Phi> s"
    (is "?f s = ?g s")
proof -
  have prim: "primitive_dchar conductor \<Phi>"
    using primitive_primitive_extension[OF assms(1)] by (simp add: \<Phi>_def)
  have dec: "\<chi> k = \<Phi> k * principal_dchar n k" for k
    using principal_decomposition[OF assms(1)] by (simp add: \<Phi>_def)
  interpret \<Phi>: dcharacter conductor "residue_mult_group conductor" \<Phi>
    using primitive_dchar_imp_dcharacter[OF prim] by simp
  have n0: "n > 0" using n by simp
  show ?thesis
  proof (rule analytic_continuation_open[where ?f = ?f and ?g = ?g])
    show "{s. Re s > 1} \<subseteq> - {1}" by auto
    show "?f s = ?g s" if "s \<in> {s. Re s > 1}" for s
    proof -
      from that have s: "Re s > 1" by simp
      define f where "f = (\<lambda>p. inverse (1 - \<Phi> p / nat_power p s))"
      let ?P = "(\<Prod>p | prime p \<and> p dvd n. (1 - \<Phi> p / of_nat p powr s))"
      have "(\<lambda>m. \<Prod>p\<le>m. if prime p then inverse (1 - \<chi> p / nat_power p s) else 1)
              \<longlonglongrightarrow> Dirichlet_L n \<chi> s"
        using s by (rule Dirichlet_L_euler_product_LIMSEQ)
      also have "?this \<longleftrightarrow> (\<lambda>m. ?P * (\<Prod>p\<le>m. if prime p then f p else 1))
                               \<longlonglongrightarrow> Dirichlet_L n \<chi> s" (is "_ = filterlim ?h _ _")
      proof (intro tendsto_cong eventually_mono [OF eventually_ge_at_top, of n], goal_cases)
        case (1 m)
        have "(\<Prod>p\<le>m. if prime p then inverse (1 - \<chi> p / nat_power p s) else 1) =
                (\<Prod>p | p \<le> m \<and> prime p \<and> coprime p n. f p)" (is "_ = prod _ ?A")
          by (intro prod.mono_neutral_cong_right)
             (auto simp: dec principal_dchar_def f_def)
        also have "?A = {p. p \<le> m \<and> prime p} - {p. prime p \<and> p dvd n}"
          (is "_ = ?B - ?C") using n by (auto dest: prime_imp_coprime simp: coprime_absorb_left)
        also {
          have *: "(\<Prod>p\<in>?B. f p) = (\<Prod>p\<in>?B - ?C. f p) * (\<Prod>p\<in>?C. f p)"
            using 1 n by (intro prod.subset_diff) (auto dest: dvd_imp_le)
          have "(\<Prod>p\<in>?B. f p) * ?P = (\<Prod>p\<in>?B - ?C. f p) * ((\<Prod>p\<in>?C. f p) * ?P)"
            by (subst *) (simp add: mult_ac)
          also have "(\<Prod>p\<in>?C. f p) * ?P = (\<Prod>p\<in>?C. 1)"
            using euler_factor_nonzero[OF norm_dcharacter_le_1[OF \<Phi>.dcharacter_axioms], of _ s] s
            by (subst prod.distrib [symmetric], intro prod.cong) (auto simp: f_def)
          also have "\<dots> = 1" by simp
          finally have "(\<Prod>p\<in>?B - ?C. f p) = (\<Prod>p\<in>?B. f p) * ?P" by simp
        }
        also have "(\<Prod>p\<in>?B. f p) = (\<Prod>p\<le>m. if prime p then f p else 1)"
          by (intro prod.mono_neutral_cong_left) auto
        finally show ?case by (simp only: mult_ac)
      qed
      finally have "?h \<longlonglongrightarrow> Dirichlet_L n \<chi> s" .
      moreover have "(\<lambda>m. \<Prod>p\<le>m. if prime p then inverse (1 - \<Phi> p / nat_power p s) else 1)
              \<longlonglongrightarrow> Dirichlet_L conductor \<Phi> s"
        using s by (rule \<Phi>.Dirichlet_L_euler_product_LIMSEQ)
      hence "?h \<longlonglongrightarrow> ?P * Dirichlet_L conductor \<Phi> s"
        unfolding f_def by (intro tendsto_mult tendsto_const)
      ultimately show "Dirichlet_L n \<chi> s = ?P * Dirichlet_L conductor \<Phi> s"
        by (rule LIMSEQ_unique)
    qed
  qed (insert \<open>s \<noteq> 1\<close> n0 \<Phi>.n, auto intro!: holomorphic_intros holomorphic_Dirichlet_L_weak
         open_halfspace_Re_gt exI[of _ 2] connected_punctured_universe)
qed

end

section \<open>Reflection for primitive characters\<close>

lemma (in primitive_dchar) primitive_dchar_inv_character:
  "primitive_dchar n (inv_character \<chi>)"
proof -
  interpret \<psi>: dcharacter n "residue_mult_group n" "inv_character \<chi>"
    using dcharacter_inv_character by simp
  have "\<psi>.induced_modulus d \<longleftrightarrow> induced_modulus d" for d
  proof -
    have "inv_character \<chi> a = 1 \<longleftrightarrow> \<chi> a = 1" for a
      by (metis complex_cnj_cnj complex_cnj_one eval_inv_character)
    thus ?thesis by (simp add: induced_modulus_def \<psi>.induced_modulus_def)
  qed
  thus ?thesis using no_induced_modulus \<psi>.primitive_dchar_iff by simp
qed

context primitive_dchar
begin

text \<open>
  For a primitive character, the Gauss sums are separable; with the functional equation of the
  Hurwitz zeta function, \<open>\<Gamma>(s)\<^sup>-\<^sup>1 L(1 - s, \<chi>)\<close> is a multiple of \<open>L(s, \<chi>\<^sup>-\<^sup>1)\<close>.
\<close>
lemma rGamma_Dirichlet_L_one_minus:
  assumes s: "s \<notin> {0, 1}"
  obtains c where "rGamma s * Dirichlet_L n \<chi> (1 - s) = c * Dirichlet_L n (inv_character \<chi>) s"
proof -
  define a :: complex where "a = s * pi / 2"
  define T where "T = (exp (\<i> * a) * cnj (\<chi> (n - 1)) + exp (-(\<i> * a))) * gauss_sum 1 / 2"
  have sep: "gauss_sum k = cnj (\<chi> k) * gauss_sum 1" if "k > 0" for k
    using primitive_encoding(2) that unfolding separable_def by blast
  have inner: "(\<Sum>h=1..n. \<chi> h * cos (s * pi / 2 - 2 * pi * m * h / n)) = cnj (\<chi> m) * T"
    if m: "m \<in> {1..n}" for m
  proof -
    have "(\<Sum>h=1..n. \<chi> h * cos (s * pi / 2 - 2 * pi * m * h / n)) =
          (\<Sum>h=1..n. (exp (\<i> * a) * (\<chi> h * unity_root n (int h * - int m)) +
                       exp (-(\<i> * a)) * (\<chi> h * unity_root n (int h * int m))) / 2)"
    proof (intro sum.cong refl)
      fix h :: nat
      define b :: real where "b = 2 * pi * real m * real h / real n"
      have "cos (s * pi / 2 - 2 * pi * m * h / n) = cos (a - of_real b)"
        by (simp add: a_def b_def)
      also have "\<dots> = (exp (\<i> * a) * exp (-(\<i> * of_real b)) + exp (-(\<i> * a)) * exp (\<i> * of_real b)) / 2"
        by (simp add: cos_exp_eq exp_add[symmetric] algebra_simps)
      also have "exp (-(\<i> * of_real b)) = unity_root n (int h * - int m)"
        by (simp add: unity_root_conv_exp b_def algebra_simps)
      also have "exp (\<i> * of_real b) = unity_root n (int h * int m)"
        by (simp add: unity_root_conv_exp b_def algebra_simps)
      finally show "\<chi> h * cos (s * pi / 2 - 2 * pi * m * h / n) =
          (exp (\<i> * a) * (\<chi> h * unity_root n (int h * - int m)) +
           exp (-(\<i> * a)) * (\<chi> h * unity_root n (int h * int m))) / 2"
        by (simp add: algebra_simps add_divide_distrib)
    qed
    also have "\<dots> = (exp (\<i> * a) * gauss_sum_int (- int m) + exp (-(\<i> * a)) * gauss_sum m) / 2"
      by (simp only: gauss_sum_int_def gauss_sum_def sum_divide_distrib[symmetric] sum.distrib
                     sum_distrib_left of_nat_mult)
    also have "gauss_sum_int (- int m) = gauss_sum_int (int ((n - 1) * m))"
      using n by (intro gauss_sum_int_cong) (auto simp: cong_iff_dvd_diff algebra_simps)
    also have "\<dots> = gauss_sum ((n - 1) * m)"
      by (simp add: gauss_sum_conv_gauss_sum_int)
    also have "\<dots> = cnj (\<chi> (n - 1)) * cnj (\<chi> m) * gauss_sum 1"
      using n m by (subst sep) auto
    also have "gauss_sum m = cnj (\<chi> m) * gauss_sum 1"
      using m by (intro sep) auto
    finally show ?thesis by (simp add: T_def algebra_simps add_divide_distrib)
  qed
  have FE: "rGamma s * hurwitz_zeta (real h / real n) (1 - s) =
              2 * (2 * pi * n) powr -s *
                (\<Sum>m=1..n. cos (s * pi / 2 - 2 * pi * m * h / n) * hurwitz_zeta (m / n) s)"
    if "h \<in> {1..n}" for h
    using hurwitz_zeta_functional_equation[of n h s] n s that by auto
  have "rGamma s * Dirichlet_L n \<chi> (1 - s) =
          n powr -(1 - s) * (\<Sum>h=1..n. \<chi> h * (rGamma s * hurwitz_zeta (real h / real n) (1 - s)))"
    using s by (simp add: Dirichlet_L_def sum_distrib_left algebra_simps)
  also have "\<dots> = n powr -(1 - s) * (2 * (2 * pi * n) powr -s) *
      (\<Sum>h=1..n. \<Sum>m=1..n. \<chi> h * cos (s * pi / 2 - 2 * pi * m * h / n) * hurwitz_zeta (m / n) s)"
    by (simp add: FE sum_distrib_left algebra_simps)
  also have "(\<Sum>h=1..n. \<Sum>m=1..n. \<chi> h * cos (s * pi / 2 - 2 * pi * m * h / n) * hurwitz_zeta (m / n) s) =
             (\<Sum>m=1..n. (\<Sum>h=1..n. \<chi> h * cos (s * pi / 2 - 2 * pi * m * h / n)) * hurwitz_zeta (m / n) s)"
    by (subst sum.swap) (simp add: sum_distrib_right)
  also have "\<dots> = (\<Sum>m=1..n. T * (inv_character \<chi> m * hurwitz_zeta (m / n) s))"
    by (intro sum.cong refl) (use inner in \<open>simp add: eval_inv_character mult_ac\<close>)
  also have "\<dots> = T * (\<Sum>m=1..n. inv_character \<chi> m * hurwitz_zeta (m / n) s)"
    by (simp add: sum_distrib_left)
  also have "(\<Sum>m=1..n. inv_character \<chi> m * hurwitz_zeta (m / n) s) =
               n powr s * Dirichlet_L n (inv_character \<chi>) s"
    using s n by (simp add: Dirichlet_L_def powr_minus field_simps)
  finally show ?thesis by (intro that[of "n powr -(1 - s) * (2 * (2 * pi * n) powr -s) * T * n powr s"])
                          (simp add: algebra_simps)
qed

lemma Dirichlet_L_zero_reflect:
  assumes "Re s \<in> {0<..<1}" "Dirichlet_L n (inv_character \<chi>) s = 0"
  shows   "Dirichlet_L n \<chi> (1 - s) = 0"
proof -
  from assms(1) have s: "s \<notin> {0, 1}" by auto
  from assms(1) have "rGamma s \<noteq> 0"
    by (auto simp: rGamma_eq_zero_iff elim!: nonpos_Ints_cases)
  moreover obtain c where "rGamma s * Dirichlet_L n \<chi> (1 - s) = c * Dirichlet_L n (inv_character \<chi>) s"
    using rGamma_Dirichlet_L_one_minus[OF s] .
  ultimately show ?thesis using assms(2) by simp
qed

end

section \<open>Zeros in the critical strip\<close>

text \<open>
  A zero in the strip of an L-function is a zero of the L-function of a primitive character
  (of \<open>\<zeta>\<close> for a principal character), and its reflection is a zero of an L-function.
\<close>
lemma dirichlet_character_zero_primitive:
  assumes "dirichlet_character n \<chi>" "Re s > 0" "s \<noteq> 1" "Dirichlet_L n \<chi> s = 0"
  shows   "\<exists>m \<psi>. primitive_dirichlet_character m \<psi> \<and> Dirichlet_L m \<psi> s = 0"
  using assms(1)
proof (cases rule: dirichlet_character_cases)
  case 1
  thus ?thesis using assms by (intro exI[of _ 1] exI[of _ \<chi>]) (auto simp: primitive_dirichlet_character_def)
next
  case 2
  interpret dcharacter n "residue_mult_group n" \<chi> using 2 by simp
  show ?thesis
  proof (cases "\<chi> = principal_dchar n")
    case True
    have "(\<Prod>p | prime p \<and> p dvd n. (1 - 1 / of_nat p powr s)) \<noteq> 0"
      using prod_euler_factor_nonzero[of n "\<lambda>_. 1" s] assms n by simp
    hence "zeta s = 0" using assms True Dirichlet_L_principal[of s] by simp
    thus ?thesis
      by (intro exI[of _ 1] exI[of _ "principal_dchar 1"])
         (simp add: primitive_dirichlet_character_def Dirichlet_L_1)
  next
    case False
    have "(\<Prod>p | prime p \<and> p dvd n. (1 - primitive_extension p / of_nat p powr s)) \<noteq> 0"
      using prod_euler_factor_nonzero[of n primitive_extension s] assms n
            norm_dcharacter_le_1[OF primitive_dchar_imp_dcharacter[OF primitive_primitive_extension[OF False]]]
      by simp
    hence "Dirichlet_L conductor primitive_extension s = 0"
      using assms False Dirichlet_L_primitive_extension[OF False assms(3)] by simp
    thus ?thesis using primitive_primitive_extension[OF False]
      by (intro exI[of _ conductor] exI[of _ primitive_extension])
         (simp add: primitive_dirichlet_character_def)
  qed
qed

lemma dirichlet_character_zero_reflect:
  assumes "dirichlet_character n \<chi>" "Re s \<in> {0<..<1}" "Dirichlet_L n \<chi> s = 0"
  shows   "\<exists>m \<psi>. dirichlet_character m \<psi> \<and> Dirichlet_L m \<psi> (1 - s) = 0"
proof -
  from assms(2) have "s \<noteq> 1" "Re s > 0" by auto
  with assms obtain m \<psi> where \<psi>: "primitive_dirichlet_character m \<psi>" "Dirichlet_L m \<psi> s = 0"
    using dirichlet_character_zero_primitive[of n \<chi> s] by blast
  from \<psi>(1) show ?thesis
    unfolding primitive_dirichlet_character_def
  proof (elim disjE conjE)
    assume "m = 1" "\<psi> = principal_dchar 1"
    with \<psi>(2) have "zeta s = 0" by (simp add: Dirichlet_L_1)
    hence "zeta (1 - s) = 0" using assms(2) by (intro zeta_zero_reflect) auto
    thus ?thesis
      by (intro exI[of _ 1] exI[of _ "principal_dchar 1"])
         (simp add: dirichlet_character_def Dirichlet_L_1)
  next
    assume prim: "primitive_dchar m \<psi>"
    interpret \<psi>: primitive_dchar m "residue_mult_group m" "inv_character \<psi>"
      using primitive_dchar.primitive_dchar_inv_character[OF prim] by simp
    have "Dirichlet_L m (inv_character \<psi>) (1 - s) = 0"
      using \<psi>.Dirichlet_L_zero_reflect[of s] assms(2) \<psi>(2) by simp
    thus ?thesis using \<psi>.dcharacter_axioms
      by (intro exI[of _ m] exI[of _ "inv_character \<psi>"]) (simp add: dirichlet_character_def)
  qed
qed

end
