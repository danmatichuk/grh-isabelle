(*  Any Archimedean ordered field in which Cauchy sequences converge is isomorphic to the reals,
    as an ordered field; and a field over it with "real and imaginary parts" is isomorphic to the
    complex numbers. This is what identifies Lean's (Mathlib's) real and complex numbers, as
    carried over by the CIC bridge, with HOL's (BRIDGE.md, section 5).

    Completeness is taken for sequences, with explicit epsilons, as the bridge can state it (it
    cannot yet port statements that quantify over predicates or sets).
*)
theory Ordered_Field_Iso
  imports Complex_Main
begin

section \<open>Completeness for sequences\<close>

definition seq_complete :: "'a::linordered_field itself \<Rightarrow> bool" where
  "seq_complete _ \<longleftrightarrow>
     (\<forall>f :: nat \<Rightarrow> 'a. (\<forall>e>0. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. \<bar>f m - f n\<bar> < e) \<longrightarrow>
        (\<exists>l. \<forall>e>0. \<exists>N. \<forall>n\<ge>N. \<bar>f n - l\<bar> < e))"

section \<open>Rationals in an Archimedean field\<close>

lemma of_rat_abs: "\<bar>of_rat q :: 'a::linordered_field\<bar> = of_rat \<bar>q\<bar>"
  by (cases "q \<ge> 0") (simp_all add: of_rat_minus)

lemma of_rat_dense_archimedean:
  fixes x y :: "'a::archimedean_field"
  assumes "x < y"
  shows   "\<exists>q. x < of_rat q \<and> of_rat q < y"
proof -
  from assms obtain n :: nat where n: "n > 0" "inverse (of_nat n) < y - x"
    using ex_inverse_of_nat_less[of "y - x"] by auto
  obtain z where z: "of_int z \<le> x * of_nat n" "x * of_nat n < of_int (z + 1)"
    using floor_exists[of "x * of_nat n"] by auto
  define q :: rat where "q = of_int (z + 1) / of_nat n"
  have q: "of_rat q = (of_int (z + 1) / of_nat n :: 'a)"
    by (simp add: q_def of_rat_divide of_rat_add)
  have npos: "(of_nat n :: 'a) > 0" using n by simp
  have "x < of_rat q"
    using z(2) npos by (simp add: q pos_less_divide_eq)
  moreover have "of_rat q \<le> x + inverse (of_nat n)"
    using z(1) npos by (simp add: q divide_le_eq distrib_right field_simps)
  ultimately show ?thesis using n(2) by (intro exI[of _ q]) auto
qed

lemma rat_less_add_iff:
  fixes u v :: "'a::archimedean_field"
  shows "of_rat p < u + v \<longleftrightarrow> (\<exists>a b. of_rat a < u \<and> of_rat b < v \<and> p < a + b)"
proof
  assume "of_rat p < u + v"
  hence "of_rat p - v < u" by simp
  then obtain a where a: "of_rat p - v < of_rat a" "of_rat a < u"
    by (blast dest: of_rat_dense_archimedean)
  hence "of_rat (p - a) < v" by (simp add: of_rat_diff)
  then obtain b where b: "of_rat (p - a) < (of_rat b :: 'a)" "of_rat b < v"
    by (elim of_rat_dense_archimedean[THEN exE]) blast
  from b(1) have "p - a < b" by (rule of_rat_less[THEN iffD1])
  hence "p < a + b" by simp
  with a b show "\<exists>a b. of_rat a < u \<and> of_rat b < v \<and> p < a + b" by blast
next
  assume "\<exists>a b. of_rat a < u \<and> of_rat b < v \<and> p < a + b"
  then obtain a b where ab: "of_rat a < u" "of_rat b < v" "p < a + b" by blast
  have "of_rat p < (of_rat (a + b) :: 'a)" using ab(3) by (simp only: of_rat_less)
  also have "\<dots> < u + v" using ab(1,2) by (simp add: of_rat_add add_strict_mono)
  finally show "of_rat p < u + v" .
qed

lemma rat_less_mult_iff:
  fixes u v :: "'a::archimedean_field"
  assumes "0 < u" "0 < v"
  shows "of_rat p < u * v \<longleftrightarrow>
           p \<le> 0 \<or> (\<exists>a b. 0 < a \<and> 0 < b \<and> of_rat a < u \<and> of_rat b < v \<and> p < a * b)"
proof
  assume p: "of_rat p < u * v"
  show "p \<le> 0 \<or> (\<exists>a b. 0 < a \<and> 0 < b \<and> of_rat a < u \<and> of_rat b < v \<and> p < a * b)"
  proof (cases "p \<le> 0")
    case False
    hence p0: "p > 0" by simp
    have "of_rat p / v < u" using p assms by (simp add: divide_less_eq mult.commute)
    then obtain a where a: "of_rat p / v < of_rat a" "of_rat a < u"
      by (blast dest: of_rat_dense_archimedean)
    have "0 < of_rat p / v" using p0 assms by simp
    hence a0: "a > 0" using a(1) by (metis less_trans zero_less_of_rat_iff)
    have "of_rat p < of_rat a * v" using a(1) assms by (simp add: divide_less_eq)
    hence "of_rat (p / a) < v" using a0 by (simp add: of_rat_divide divide_less_eq mult.commute)
    then obtain b where b: "of_rat (p / a) < (of_rat b :: 'a)" "of_rat b < v"
      by (elim of_rat_dense_archimedean[THEN exE]) blast
    from b(1) have pb: "p / a < b" by (rule of_rat_less[THEN iffD1])
    hence b0: "b > 0" using p0 a0 by (metis divide_pos_pos less_trans)
    from pb a0 have "p < a * b" by (simp add: divide_less_eq mult.commute)
    with a b a0 b0 show ?thesis by blast
  qed simp
next
  assume "p \<le> 0 \<or> (\<exists>a b. 0 < a \<and> 0 < b \<and> of_rat a < u \<and> of_rat b < v \<and> p < a * b)"
  thus "of_rat p < u * v"
  proof (elim disjE exE conjE)
    assume "p \<le> 0"
    hence "(of_rat p :: 'a) \<le> 0" by (simp add: of_rat_less_eq[of p 0, simplified])
    also have "0 < u * v" using assms by simp
    finally show ?thesis .
  next
    fix a b assume ab: "0 < a" "0 < b" "of_rat a < u" "of_rat b < v" "p < a * b"
    have "of_rat p < (of_rat (a * b) :: 'a)" using ab(5) by (simp only: of_rat_less)
    also have "\<dots> = of_rat a * of_rat b" by (simp add: of_rat_mult)
    also have "\<dots> < u * v"
      using ab assms by (intro mult_strict_mono) auto
    finally show ?thesis .
  qed
qed

lemma real_eq_by_rat_cuts:
  fixes u v :: real
  assumes "\<And>p. of_rat p < u \<longleftrightarrow> of_rat p < v"
  shows   "u = v"
proof (rule ccontr)
  assume "u \<noteq> v"
  then consider "u < v" | "v < u" by linarith
  thus False
  proof cases
    case 1
    then obtain p where "u < of_rat p" "of_rat p < v" using of_rat_dense by blast
    thus False using assms[of p] by simp
  next
    case 2
    then obtain p where "v < of_rat p" "of_rat p < u" using of_rat_dense by blast
    thus False using assms[of p] by simp
  qed
qed

section \<open>The isomorphism with the reals\<close>

text \<open>A number is sent to the real number with the same rational lower cut.\<close>
definition cut_real :: "'a::archimedean_field \<Rightarrow> real" where
  "cut_real x = Sup {of_rat q | q. of_rat q < x}"

lemma cut_real_less: "of_rat p < cut_real x \<longleftrightarrow> of_rat p < (x :: 'a::archimedean_field)"
proof -
  define S where "S = {of_rat q :: real | q. (of_rat q :: 'a) < x}"
  obtain q0 where q0: "(of_rat q0 :: 'a) < x"
    using of_rat_dense_archimedean[of "x - 1" x] by auto
  hence ne: "S \<noteq> {}" by (auto simp: S_def)
  obtain n :: nat where n: "x < of_nat n" using reals_Archimedean2 by blast
  have bdd: "bdd_above S"
  proof (rule bdd_aboveI)
    fix s assume "s \<in> S"
    then obtain q where q: "s = of_rat q" "(of_rat q :: 'a) < x" by (auto simp: S_def)
    from q(2) n have "(of_rat q :: 'a) < of_rat (of_nat n)" by simp
    hence "q < of_nat n" by (simp only: of_rat_less)
    hence "(of_rat q :: real) < of_rat (of_nat n)" by (simp only: of_rat_less)
    thus "s \<le> of_nat n" using q(1) by simp
  qed
  show ?thesis
  proof
    assume "of_rat p < cut_real x"
    hence "of_rat p < Sup S" by (simp add: cut_real_def S_def)
    then obtain s where "s \<in> S" "of_rat p < s" using less_cSup_iff[OF ne bdd] by blast
    then obtain q where q: "of_rat p < (of_rat q :: real)" "(of_rat q :: 'a) < x" by (auto simp: S_def)
    from q(1) have "(of_rat p :: 'a) < of_rat q" by (simp add: of_rat_less)
    with q(2) show "of_rat p < x" by simp
  next
    assume "of_rat p < x"
    then obtain q where q: "of_rat p < (of_rat q :: 'a)" "of_rat q < x"
      by (blast dest: of_rat_dense_archimedean)
    have "(of_rat p :: real) < of_rat q" using q(1) by (simp add: of_rat_less)
    also have "of_rat q \<le> Sup S" using q(2) by (intro cSup_upper bdd) (auto simp: S_def)
    finally show "of_rat p < cut_real x" by (simp add: cut_real_def S_def)
  qed
qed

lemma cut_real_of_rat [simp]: "cut_real (of_rat q :: 'a::archimedean_field) = of_rat q"
  by (rule real_eq_by_rat_cuts) (simp add: cut_real_less of_rat_less)

lemma cut_real_0 [simp]: "cut_real (0 :: 'a::archimedean_field) = 0"
  and cut_real_1 [simp]: "cut_real (1 :: 'a::archimedean_field) = 1"
  using cut_real_of_rat[of 0] cut_real_of_rat[of 1] by simp_all

lemma cut_real_add: "cut_real (x + y :: 'a::archimedean_field) = cut_real x + cut_real y"
  by (rule real_eq_by_rat_cuts) (simp add: cut_real_less rat_less_add_iff)

lemma cut_real_minus: "cut_real (- x :: 'a::archimedean_field) = - cut_real x"
  using cut_real_add[of x "-x"] by simp

lemma cut_real_diff: "cut_real (x - y :: 'a::archimedean_field) = cut_real x - cut_real y"
  using cut_real_add[of x "-y"] by (simp add: cut_real_minus)

lemma cut_real_pos_iff: "0 < cut_real x \<longleftrightarrow> 0 < (x :: 'a::archimedean_field)"
  using cut_real_less[of 0 x] by simp

lemma cut_real_mult_pos:
  assumes "0 < x" "0 < (y :: 'a::archimedean_field)"
  shows   "cut_real (x * y) = cut_real x * cut_real y"
proof (rule real_eq_by_rat_cuts)
  fix p
  have x: "0 < cut_real x" and y: "0 < cut_real y" using assms by (simp_all add: cut_real_pos_iff)
  have "of_rat p < cut_real (x * y) \<longleftrightarrow> of_rat p < x * y" by (rule cut_real_less)
  also have "\<dots> \<longleftrightarrow> p \<le> 0 \<or> (\<exists>a b. 0 < a \<and> 0 < b \<and> of_rat a < x \<and> of_rat b < y \<and> p < a * b)"
    by (rule rat_less_mult_iff[OF assms])
  also have "\<dots> \<longleftrightarrow> p \<le> 0 \<or> (\<exists>a b. 0 < a \<and> 0 < b \<and> of_rat a < cut_real x \<and>
                                   of_rat b < cut_real y \<and> p < a * b)"
    by (simp add: cut_real_less)
  also have "\<dots> \<longleftrightarrow> of_rat p < cut_real x * cut_real y"
    by (rule rat_less_mult_iff[OF x y, symmetric])
  finally show "of_rat p < cut_real (x * y) \<longleftrightarrow> of_rat p < cut_real x * cut_real y" .
qed

lemma cut_real_mult: "cut_real (x * y :: 'a::archimedean_field) = cut_real x * cut_real y"
proof -
  have *: "cut_real (x * y) = cut_real x * cut_real y" if "x \<noteq> 0" "y \<noteq> 0" "0 < y" for x y :: 'a
  proof (cases "x > 0")
    case True thus ?thesis using that cut_real_mult_pos by blast
  next
    case False
    with that have "0 < -x" by simp
    hence "cut_real (-x * y) = cut_real (-x) * cut_real y" using that cut_real_mult_pos by blast
    thus ?thesis by (simp add: cut_real_minus)
  qed
  show ?thesis
  proof (cases "x = 0 \<or> y = 0")
    case True thus ?thesis by auto
  next
    case False
    show ?thesis
    proof (cases "y > 0")
      case True thus ?thesis using * False by blast
    next
      case False': False
      with False have "0 < -y" by simp
      moreover from False have "x \<noteq> 0" by simp
      moreover from \<open>0 < -y\<close> have "-y \<noteq> 0" by simp
      ultimately have "cut_real (x * -y) = cut_real x * cut_real (-y)" using *[of x "-y"] by blast
      thus ?thesis by (simp add: cut_real_minus)
    qed
  qed
qed

lemma cut_real_less_iff: "cut_real x < cut_real y \<longleftrightarrow> x < (y :: 'a::archimedean_field)"
proof
  assume "x < y"
  then obtain q where q: "x < of_rat q" "of_rat q < y" by (blast dest: of_rat_dense_archimedean)
  have "\<not> of_rat q < cut_real x" using q(1) by (simp add: cut_real_less)
  moreover have "of_rat q < cut_real y" using q(2) by (simp add: cut_real_less)
  ultimately show "cut_real x < cut_real y" by simp
next
  assume *: "cut_real x < cut_real y"
  show "x < y"
  proof (rule ccontr)
    assume "\<not> x < y"
    hence "y = x \<or> y < x" by auto
    thus False
    proof
      assume "y < x"
      then obtain q where q: "y < of_rat q" "of_rat q < x" by (blast dest: of_rat_dense_archimedean)
      have "\<not> of_rat q < cut_real y" using q(1) by (simp add: cut_real_less)
      moreover have "of_rat q < cut_real x" using q(2) by (simp add: cut_real_less)
      ultimately show False using * by simp
    qed (use * in simp)
  qed
qed

lemma cut_real_le_iff: "cut_real x \<le> cut_real y \<longleftrightarrow> x \<le> (y :: 'a::archimedean_field)"
  using cut_real_less_iff[of y x] by (simp only: not_less[symmetric])

lemma inj_cut_real: "inj (cut_real :: 'a::archimedean_field \<Rightarrow> real)"
proof (rule injI)
  fix x y :: 'a assume "cut_real x = cut_real y"
  thus "x = y" using cut_real_less_iff[of x y] cut_real_less_iff[of y x]
    by (cases x y rule: linorder_cases) auto
qed

lemma surj_cut_real:
  assumes "seq_complete TYPE('a::archimedean_field)"
  shows   "surj (cut_real :: 'a \<Rightarrow> real)"
proof -
  have "\<exists>x :: 'a. cut_real x = r" for r
  proof -
    have "\<exists>q. r - inverse (real (Suc n)) < of_rat q \<and> of_rat q < r" for n
      by (intro of_rat_dense) simp
    then obtain q where q: "\<And>n. r - inverse (real (Suc n)) < of_rat (q n)" "\<And>n. of_rat (q n) < r"
      by metis
    define f :: "nat \<Rightarrow> 'a" where "f n = of_rat (q n)" for n
    have qq: "\<bar>q m - q k\<bar> < inverse (of_nat (Suc N))" if "m \<ge> N" "k \<ge> N" for m k N
    proof -
      have "inverse (real (Suc m)) \<le> inverse (real (Suc N))"
           "inverse (real (Suc k)) \<le> inverse (real (Suc N))"
        using that by (simp_all add: field_simps)
      hence "\<bar>of_rat (q m) - of_rat (q k) :: real\<bar> < inverse (real (Suc N))"
        using q[of m] q[of k] by linarith
      moreover have "(of_rat \<bar>q m - q k\<bar> :: real) = \<bar>of_rat (q m) - of_rat (q k)\<bar>"
        by (simp add: of_rat_abs[symmetric] of_rat_diff)
      moreover have "(of_rat (inverse (of_nat (Suc N))) :: real) = inverse (real (Suc N))"
        by (simp only: of_rat_inverse of_rat_of_nat_eq of_real_of_nat_eq)
      ultimately have "(of_rat \<bar>q m - q k\<bar> :: real) < of_rat (inverse (of_nat (Suc N)))"
        by simp
      thus ?thesis by (rule of_rat_less[THEN iffD1])
    qed
    have "\<forall>e>0. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. \<bar>f m - f n\<bar> < e"
    proof (intro allI impI)
      fix e :: 'a assume "e > 0"
      then obtain N :: nat where N: "N > 0" "inverse (of_nat N) < e"
        using ex_inverse_of_nat_less by blast
      have "\<bar>f m - f n\<bar> < e" if "m \<ge> N" "n \<ge> N" for m n
      proof -
        have "of_rat \<bar>q m - q n\<bar> < (of_rat (inverse (of_nat (Suc N))) :: 'a)"
          using qq[OF that] by (rule of_rat_less[THEN iffD2])
        moreover have "(of_rat \<bar>q m - q n\<bar> :: 'a) = \<bar>f m - f n\<bar>"
          by (simp add: f_def of_rat_abs[symmetric] of_rat_diff)
        moreover have "(of_rat (inverse (of_nat (Suc N))) :: 'a) = inverse (of_nat (Suc N))"
          by (simp only: of_rat_inverse of_rat_of_nat_eq)
        ultimately have "\<bar>f m - f n\<bar> < inverse (of_nat (Suc N))" by simp
        also have "inverse (of_nat (Suc N)) \<le> (inverse (of_nat N) :: 'a)"
          using N(1) by (intro le_imp_inverse_le) auto
        finally show ?thesis using N(2) by simp      qed
      thus "\<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. \<bar>f m - f n\<bar> < e" by blast
    qed
    then obtain l where l: "\<And>e. e > 0 \<Longrightarrow> \<exists>N. \<forall>n\<ge>N. \<bar>f n - l\<bar> < e"
      using assms unfolding seq_complete_def by blast
    have "cut_real l = r"
    proof (rule real_eq_by_rat_cuts)
      fix p
      have "of_rat p < l \<longleftrightarrow> of_rat p < r"
      proof
        assume "of_rat p < l"
        then obtain N where "\<forall>n\<ge>N. \<bar>f n - l\<bar> < l - of_rat p" using l[of "l - of_rat p"] by auto
        hence "of_rat p < f N" by auto
        hence "p < q N" by (simp add: f_def of_rat_less)
        hence "(of_rat p :: real) < of_rat (q N)" by (simp only: of_rat_less)
        thus "of_rat p < r" using q(2)[of N] by simp
      next
        assume "of_rat p < r"
        then obtain p' where p': "of_rat p < (of_rat p' :: real)" "of_rat p' < r"
          using of_rat_dense by blast
        obtain N where N: "inverse (real (Suc N)) < r - of_rat p'"
          using reals_Archimedean[of "r - of_rat p'"] p'(2) by auto
        have low: "of_rat p' < f n" if "n \<ge> N" for n
        proof -
          have "inverse (real (Suc n)) \<le> inverse (real (Suc N))" using that by (simp add: field_simps)
          hence "(of_rat p' :: real) < of_rat (q n)" using q(1)[of n] N by linarith
          thus ?thesis by (simp add: f_def of_rat_less)
        qed
        have "of_rat p' \<le> l"
        proof (rule ccontr)
          assume "\<not> of_rat p' \<le> l"
          then obtain M where "\<forall>n\<ge>M. \<bar>f n - l\<bar> < of_rat p' - l" using l[of "of_rat p' - l"] by auto
          hence "\<bar>f (max M N) - l\<bar> < of_rat p' - l" by simp
          hence "f (max M N) < of_rat p'" by (simp add: abs_less_iff)
          with low[of "max M N"] show False by simp
        qed
        moreover have "(of_rat p :: 'a) < of_rat p'" using p'(1) by (simp add: of_rat_less)
        ultimately show "of_rat p < l" by simp
      qed
      thus "of_rat p < cut_real l \<longleftrightarrow> of_rat p < r" by (simp add: cut_real_less)
    qed
    thus ?thesis ..
  qed
  thus ?thesis by (metis surjI)
qed

theorem complete_archimedean_field_iso:
  assumes "seq_complete TYPE('a::archimedean_field)"
  shows "bij (cut_real :: 'a \<Rightarrow> real)"
    and "cut_real (x + y) = cut_real x + cut_real y"
    and "cut_real (x * y) = cut_real x * cut_real y"
    and "cut_real x < cut_real y \<longleftrightarrow> x < y"
    and "cut_real (0 :: 'a) = 0" "cut_real (1 :: 'a) = 1"
  by (simp_all add: bij_def inj_cut_real surj_cut_real[OF assms] cut_real_add cut_real_mult
                    cut_real_less_iff)

text \<open>The isomorphism is unique: an order-preserving ring isomorphism fixes the rationals.\<close>
lemma ordered_ring_hom_eq_cut_real:
  fixes \<psi> :: "'a::archimedean_field \<Rightarrow> real"
  assumes add: "\<And>x y. \<psi> (x + y) = \<psi> x + \<psi> y" and mult: "\<And>x y. \<psi> (x * y) = \<psi> x * \<psi> y"
      and one: "\<psi> 1 = 1" and mono: "\<And>x y. x < y \<Longrightarrow> \<psi> x < \<psi> y"
  shows   "\<psi> x = cut_real x"
proof -
  have zero: "\<psi> 0 = 0" using add[of 0 0] by simp
  have minus: "\<psi> (- x) = - \<psi> x" for x using add[of x "-x"] zero by simp
  have diff: "\<psi> (x - y) = \<psi> x - \<psi> y" for x y using add[of "x - y" y] by (simp add: algebra_simps)
  have nat: "\<psi> (of_nat n) = of_nat n" for n by (induction n) (simp_all add: add one zero)
  have int: "\<psi> (of_int z) = of_int z" for z
    by (cases z rule: int_cases) (simp_all add: nat minus diff one)
  have inv: "\<psi> (inverse x) = inverse (\<psi> x)" for x
  proof (cases "x = 0")
    case False
    hence "\<psi> x * \<psi> (inverse x) = 1" using mult[of x "inverse x"] one by simp
    thus ?thesis by (simp add: inverse_unique)
  qed (simp add: zero)
  have rat: "\<psi> (of_rat q) = of_rat q" for q
    by (cases q) (simp add: of_rat_rat divide_inverse mult inv int)
  show ?thesis
  proof (rule real_eq_by_rat_cuts)
    fix p
    have "of_rat p < \<psi> x \<longleftrightarrow> of_rat p < x"
      by (metis rat mono not_less_iff_gr_or_eq)
    thus "of_rat p < \<psi> x \<longleftrightarrow> of_rat p < cut_real x" by (simp add: cut_real_less)
  qed
qed

section \<open>Complex numbers\<close>

text \<open>
  A field with real and imaginary parts in such an ordered field, which determine an element
  and can be chosen freely, and with the usual formulas for sums, products and one (Mathlib:
  \<open>Complex.ext\<close>, \<open>Complex.mk\<close>, \<open>add_re\<close>, \<open>mul_re\<close>, \<open>one_re\<close>, ...), is isomorphic to \<open>\<complex>\<close>.
\<close>
locale complex_structure =
  fixes re im :: "'c::field \<Rightarrow> 'r::archimedean_field"
  assumes complete: "seq_complete TYPE('r)"
    and ext: "\<And>z w. re z = re w \<Longrightarrow> im z = im w \<Longrightarrow> z = w"
    and mk: "\<And>a b. \<exists>z. re z = a \<and> im z = b"
    and re_add: "\<And>z w. re (z + w) = re z + re w"
    and im_add: "\<And>z w. im (z + w) = im z + im w"
    and re_mult: "\<And>z w. re (z * w) = re z * re w - im z * im w"
    and im_mult: "\<And>z w. im (z * w) = re z * im w + im z * re w"
    and re_one: "re 1 = 1"
    and im_one: "im 1 = 0"
begin

definition to_complex :: "'c \<Rightarrow> complex" where
  "to_complex z = Complex (cut_real (re z)) (cut_real (im z))"

lemma re_0: "re 0 = 0" and im_0: "im 0 = 0"
  using re_add[of 0 0] im_add[of 0 0] by simp_all

lemma Re_to_complex [simp]: "Re (to_complex z) = cut_real (re z)"
  and Im_to_complex [simp]: "Im (to_complex z) = cut_real (im z)"
  by (simp_all add: to_complex_def)

lemma to_complex_add: "to_complex (z + w) = to_complex z + to_complex w"
  by (simp add: complex_eq_iff re_add im_add cut_real_add)

lemma to_complex_mult: "to_complex (z * w) = to_complex z * to_complex w"
  by (simp add: complex_eq_iff re_mult im_mult cut_real_add cut_real_diff cut_real_mult)

lemma to_complex_0 [simp]: "to_complex 0 = 0" and to_complex_1 [simp]: "to_complex 1 = 1"
  by (simp_all add: complex_eq_iff re_0 im_0 re_one im_one)

lemma to_complex_minus: "to_complex (- z) = - to_complex z"
  using to_complex_add[of z "-z"] by (simp add: add.inverse_unique)

lemma to_complex_diff: "to_complex (z - w) = to_complex z - to_complex w"
  using to_complex_add[of z "-w"] by (simp add: to_complex_minus)

lemma to_complex_of_nat: "to_complex (of_nat n) = of_nat n"
  by (induction n) (simp_all add: to_complex_add)

lemma bij_to_complex: "bij to_complex"
proof (rule bijI)
  show "inj to_complex"
    by (rule injI) (auto simp: complex_eq_iff inj_eq[OF inj_cut_real] intro: ext)
  show "surj to_complex"
    unfolding surj_def
  proof
    fix w :: complex
    obtain a b :: 'r where ab: "Re w = cut_real a" "Im w = cut_real b"
      using surjD[OF surj_cut_real[OF complete]] by blast
    obtain z where "re z = a" "im z = b" using mk by blast
    with ab have "w = to_complex z" by (simp add: complex_eq_iff)
    thus "\<exists>z. w = to_complex z" ..
  qed
qed

theorem complex_iso:
  "bij to_complex"
  "to_complex (z + w) = to_complex z + to_complex w"
  "to_complex (z * w) = to_complex z * to_complex w"
  "Re (to_complex z) = cut_real (re z)" "Im (to_complex z) = cut_real (im z)"
  by (simp_all add: bij_to_complex to_complex_add to_complex_mult)

end

end
