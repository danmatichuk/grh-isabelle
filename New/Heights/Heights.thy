(*  Port of New/Heights/Heights.lean (statements): heights of families of complex numbers indexed by
    l-adic embeddings; additivity and the product formula.

    Encoding. Lean's index type PrimePadicIso (pairs of a prime l and a ring isomorphism from \<complex> to
    the algebraic closure of \<rat>\<^sub>l) is a placeholder type; such a pair is used only through its prime
    and through the absolute value it puts on \<complex>. *)
theory Heights
  imports "../Data/Parameters"
begin

section \<open>Placeholders\<close>

text \<open>
  Lean \<open>PrimePadicIso := \<Sigma> l : Nat.Primes, \<complex> \<simeq>+* PadicAlgCl l\<close>: the pairs of a prime \<open>l\<close> and a field
  isomorphism \<open>\<iota>\<close> from \<open>\<complex>\<close> to the algebraic closure of \<open>\<rat>\<^sub>l\<close> (Mathlib \<open>PadicAlgCl l\<close>, with its norm
  extending the \<open>l\<close>-adic one).
\<close>
typedecl prime_padic_iso

text \<open>Lean \<open>\<iota>.1 : Nat.Primes\<close> (as a natural number): the prime of the pair.\<close>
consts ppi_prime :: "prime_padic_iso \<Rightarrow> nat"

text \<open>
  Lean \<open>fun z : \<complex> \<mapsto> \<parallel>\<iota>.2 z\<parallel>\<close> (type \<open>\<complex> \<rightarrow> \<real>\<close>): the absolute value on \<open>\<complex>\<close> obtained by transport of
  the norm of \<open>PadicAlgCl l\<close> along the isomorphism of the pair.
\<close>
consts ppi_norm :: "prime_padic_iso \<Rightarrow> complex \<Rightarrow> real"

section \<open>Elementary notions\<close>

text \<open>The ring automorphisms of \<open>\<complex>\<close> (Mathlib \<open>\<complex> \<simeq>+* \<complex>\<close>), as a set of functions.\<close>
definition complex_ring_auts :: "(complex \<Rightarrow> complex) set" where
  "complex_ring_auts =
     {\<sigma>. bij \<sigma> \<and> (\<forall>x y. \<sigma> (x + y) = \<sigma> x + \<sigma> y) \<and> (\<forall>x y. \<sigma> (x * y) = \<sigma> x * \<sigma> y)}"

text \<open>
  Mathlib \<open>padicValRat p q\<close>: the \<open>p\<close>-adic valuation of the rational \<open>q\<close>, the difference of the
  multiplicities of \<open>p\<close> in numerator and denominator (0 for \<open>q = 0\<close>).
\<close>
definition padic_val_rat :: "nat \<Rightarrow> rat \<Rightarrow> int" where
  "padic_val_rat p q =
     (if q = 0 then 0
      else int (multiplicity (int p) (fst (quotient_of q))) -
           int (multiplicity (int p) (snd (quotient_of q))))"

text \<open>Mathlib \<open>padicNorm p q\<close>: \<open>p\<close> to the power \<open>-padicValRat p q\<close>, and 0 for \<open>q = 0\<close>.\<close>
definition padic_norm :: "nat \<Rightarrow> rat \<Rightarrow> real" where
  "padic_norm p q = (if q = 0 then 0 else real p powi (- padic_val_rat p q))"

section \<open>Heights\<close>

text \<open>
  Lean \<open>HeightLe c y\<close>. The family \<open>y\<close> has height at most \<open>c\<close>: some \<open>H \<noteq> 0\<close> and reals \<open>\<alpha>\<close>, \<open>e\<^sub>l\<close>
  have \<open>|\<sigma> H| \<le> exp \<alpha>\<close> for \<open>\<sigma> \<in> Aut \<complex>\<close>, \<open>|\<iota>(H y\<^sub>\<iota>)| \<le> exp e\<^sub>l\<close> for \<open>\<iota> : \<complex> \<cong> \<rat>\<^sub>l\<close>-bar, and
  \<open>\<alpha> + \<Sum>\<^bsub>primes l < M\<^esub> e\<^sub>l \<le> c\<close> for all large \<open>M\<close>.
\<close>
definition height_le :: "real \<Rightarrow> (prime_padic_iso \<Rightarrow> complex) \<Rightarrow> bool" where
  "height_le c y \<longleftrightarrow>
     (\<exists>(H :: complex) (\<alpha> :: real) (e :: nat \<Rightarrow> real).
        H \<noteq> 0 \<and> (\<forall>\<sigma> \<in> complex_ring_auts. norm (\<sigma> H) \<le> exp \<alpha>) \<and>
        (\<forall>\<iota>. ppi_norm \<iota> (H * y \<iota>) \<le> exp (e (ppi_prime \<iota>))) \<and>
        (\<forall>\<^sub>F M in at_top. \<alpha> + (\<Sum>l | l < M \<and> prime l. e l) \<le> c))"

text \<open>
  Lean \<open>log_product_formula\<close>. The product formula for \<open>\<rat>\<close>, in logarithms: for a rational \<open>q\<close>
  whose numerator (in absolute value) and denominator are less than \<open>M\<close>, \<open>log |q|\<close> plus the sum
  of \<open>log |q|\<^sub>p\<close> over the primes \<open>p < M\<close> is zero. (Lean's \<open>Real.log\<close> is \<open>log |\<cdot>|\<close> with
  \<open>log 0 = 0\<close>; the case \<open>q = 0\<close> is included, as \<open>ln 0 = 0\<close> in Isabelle too.)
\<close>
lemma log_product_formula:
  fixes q :: rat and M :: nat
  assumes "max (nat \<bar>fst (quotient_of q)\<bar>) (nat (snd (quotient_of q))) < M"
  shows "ln \<bar>real_of_rat q\<bar> + (\<Sum>p | p < M \<and> prime p. ln (padic_norm p q)) = 0"
  sorry

text \<open>
  Lean \<open>HeightLe.mono\<close>. Monotonicity of the height: if the family \<open>y\<close> has height at most \<open>c\<close>,
  \<open>c \<le> c'\<close>, and \<open>|\<iota>(y'\<^sub>\<iota>)| \<le> |\<iota>(y\<^sub>\<iota>)|\<close> for every prime \<open>l\<close> and \<open>\<iota> : \<complex> \<cong> \<rat>\<^sub>l\<close>-bar, then \<open>y'\<close> has
  height at most \<open>c'\<close>.
\<close>
lemma height_le_mono:
  assumes "height_le c y" "c \<le> c'" "\<And>\<iota>. ppi_norm \<iota> (y' \<iota>) \<le> ppi_norm \<iota> (y \<iota>)"
  shows "height_le c' y'"
  sorry

text \<open>
  Lean \<open>HeightLe.of_le\<close>. If reals \<open>e\<^sub>l\<close> have sum at most \<open>c\<close> over every finite set of primes, and
  \<open>|\<iota>(y\<^sub>\<iota>)| \<le> exp(e\<^sub>l)\<close> for every prime \<open>l\<close> and isomorphism \<open>\<iota>\<close> of \<open>\<complex>\<close> with the algebraic closure
  of \<open>\<rat>\<^sub>l\<close>, then the family \<open>y\<close> has height at most \<open>c\<close>.
\<close>
lemma height_le_of_le:
  fixes e :: "nat \<Rightarrow> real"
  assumes "\<And>T. finite T \<Longrightarrow> (\<forall>l \<in> T. prime l) \<Longrightarrow> (\<Sum>l \<in> T. e l) \<le> c"
    and "\<And>\<iota>. ppi_norm \<iota> (y \<iota>) \<le> exp (e (ppi_prime \<iota>))"
  shows "height_le c y"
  sorry

text \<open>
  Lean \<open>HeightLe.mul\<close>. Subadditivity of the height: if the families \<open>y\<close> and \<open>y'\<close> have heights at
  most \<open>c\<close> and \<open>c'\<close>, then their pointwise product has height at most \<open>c + c'\<close>.
\<close>
lemma height_le_mul:
  assumes "height_le c y" "height_le c' y'"
  shows "height_le (c + c') (\<lambda>\<iota>. y \<iota> * y' \<iota>)"
  sorry

text \<open>
  Lean \<open>HeightLe.prod\<close>. Height bounds add in finite products: if \<open>y\<^sub>i\<close> has height at most \<open>c\<^sub>i\<close>
  for each \<open>i\<close> in a finite set \<open>s\<close>, then \<open>\<Prod>\<^bsub>i\<in>s\<^esub> y\<^sub>i\<close> has height at most \<open>\<Sum>\<^bsub>i\<in>s\<^esub> c\<^sub>i\<close>.
\<close>
lemma height_le_prod:
  fixes c :: "'i \<Rightarrow> real" and y :: "'i \<Rightarrow> prime_padic_iso \<Rightarrow> complex"
  assumes "finite s" "\<And>i. i \<in> s \<Longrightarrow> height_le (c i) (y i)"
  shows "height_le (\<Sum>i \<in> s. c i) (\<lambda>\<iota>. \<Prod>i \<in> s. y i \<iota>)"
  sorry

text \<open>
  Lean \<open>HeightLe.pow\<close>. If the family \<open>y\<close> has height at most \<open>c\<close>, then for every natural number
  \<open>n\<close> the family \<open>y\<^sup>n\<close>, with terms \<open>y\<^sub>\<iota>\<^sup>n\<close>, has height at most \<open>n c\<close>.
\<close>
lemma height_le_pow:
  assumes "height_le c y"
  shows "height_le (real n * c) (\<lambda>\<iota>. y \<iota> ^ n)"
  sorry

text \<open>
  Lean \<open>HeightLe.nonneg\<close>. Product formula: if the constant family 1 has height at most \<open>c\<close>, then
  \<open>c \<ge> 0\<close>.
\<close>
lemma height_le_nonneg:
  assumes "height_le c (\<lambda>_. 1)"
  shows "0 \<le> c"
  sorry


end
