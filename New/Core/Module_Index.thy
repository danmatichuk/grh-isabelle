(*  Port of New/Core/ModuleIndex.lean (statements): IndexDvd and HasType, bookkeeping for the index
    of a submodule.

    Encodings. Modules over a commutative ring are given by the HOL locale module (an explicit
    scaling on a type of class ab_group_add); submodules are sets satisfying subspace; linear maps
    are functions satisfying module_hom. Families and square matrices indexed by Fin n are functions
    on naturals used below n. For submodules, Lean's M.map f is f ` M, M.comap f is {x. f x \<in> M},
    M \<squnion> N is {x + y | x \<in> M, y \<in> N} and a \<bullet> M is {a *s x | x \<in> M}. *)
theory Module_Index
  imports "../Data/Parameters" "HOL-Analysis.Determinants"
begin

text \<open>The determinant of the matrix \<open>(m i j)\<close>, \<open>i, j < n\<close> (Mathlib \<open>Matrix.det\<close> on \<open>Fin n\<close>).\<close>
definition det_fin :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'a" where
  "det_fin n m = (\<Sum>p | p permutes {..<n}. of_int (Permutations.sign p) * (\<Prod>i<n. m i (p i)))"

text \<open>A module over a commutative ring \<open>O\<close> (a copy of the HOL locale, to hold the definitions).\<close>
locale omodule = Modules.module scale
  for scale :: "'a::comm_ring_1 \<Rightarrow> 'b::ab_group_add \<Rightarrow> 'b" (infixr \<open>*s\<close> 75)
begin

text \<open>
  Lean \<open>IndexDvd M N z\<close>. The property that every finite family \<open>(\<Phi>\<^sub>k)\<close> in \<open>M\<close> admits a square
  matrix \<open>m\<close> over \<open>O\<close> with \<open>det m\<close> dividing \<open>z\<close> and all combinations \<open>\<Sum>\<^sub>k m\<^bsub>ik\<^esub> \<Phi>\<^sub>k\<close> in \<open>N\<close>.
\<close>
definition index_dvd :: "'b set \<Rightarrow> 'b set \<Rightarrow> 'a \<Rightarrow> bool" where
  "index_dvd M N z \<longleftrightarrow>
     (\<forall>n (\<Phi> :: nat \<Rightarrow> 'b). (\<forall>k<n. \<Phi> k \<in> M) \<longrightarrow>
        (\<exists>m. det_fin n m dvd z \<and> (\<forall>i<n. (\<Sum>k<n. m i k *s \<Phi> k) \<in> N)))"

text \<open>Lean \<open>IndexDvd.of_le\<close>. If \<open>M \<subseteq> N\<close>, then \<open>IndexDvd\<close> holds for \<open>M\<close>, \<open>N\<close> and every scalar \<open>z\<close>.\<close>
lemma index_dvd_of_le:
  assumes "subspace M" "subspace N" "M \<subseteq> N"
  shows "index_dvd M N z"
  sorry

text \<open>
  Lean \<open>IndexDvd.trans\<close>. If \<open>IndexDvd\<close> holds for \<open>(M, N, z)\<close> and for \<open>(N, P, a)\<close>, then it holds
  for \<open>(M, P, z a)\<close>.
\<close>
lemma index_dvd_trans:
  assumes "subspace M" "subspace N" "subspace P" "index_dvd M N z" "index_dvd N P a"
  shows "index_dvd M P (z * a)"
  sorry

text \<open>
  Lean \<open>IndexDvd.comp\<close>: for an endomorphism \<open>f\<close> with \<open>f(M) \<subseteq> M\<close>, if \<open>IndexDvd\<close> holds for
  \<open>(M, f(M) + a M, z)\<close> and for \<open>(M, N + a M, z')\<close>, then it holds for \<open>(M, f(N) + a M, z z')\<close>.
\<close>
lemma index_dvd_comp:
  assumes "subspace M" "subspace N" "Modules.module_hom scale scale f"
    and "f ` M \<subseteq> M"
    and "index_dvd M {f x + a *s y | x y. x \<in> M \<and> y \<in> M} z"
    and "index_dvd M {x + a *s y | x y. x \<in> N \<and> y \<in> M} z'"
  shows "index_dvd M {f x + a *s y | x y. x \<in> N \<and> y \<in> M} (z * z')"
  sorry

text \<open>
  Lean \<open>HasType p M n y c\<close>. The endomorphism \<open>y\<close> preserves the submodule \<open>M\<close>, and the index of
  \<open>y M + p\<^sup>n M\<close> in \<open>M\<close> divides \<open>p\<^sup>l\<close>, in the sense of \<open>IndexDvd\<close>, for some natural \<open>l \<le> c\<close>.
\<close>
definition has_type :: "'a \<Rightarrow> 'b set \<Rightarrow> nat \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> real \<Rightarrow> bool" where
  "has_type p M n y c \<longleftrightarrow>
     y ` M \<subseteq> M \<and>
     (\<exists>l :: nat. real l \<le> c \<and> index_dvd M {y u + p ^ n *s v | u v. u \<in> M \<and> v \<in> M} (p ^ l))"

text \<open>
  Lean \<open>HasType.prod\<close>. Exponents add under products: if each operator \<open>T(l)\<close>, \<open>l\<close> in a list
  \<open>L\<close>, has type (\<open>HasType\<close>) with exponent \<open>t(l)\<close> for fixed \<open>z\<close>, \<open>M\<close>, \<open>s\<close>, then the product of the
  \<open>T(l)\<close> (their composition, in the order of the list) has type with exponent \<open>\<Sum> t(l)\<close>.
\<close>
lemma has_type_prod:
  fixes L :: "'i list" and T :: "'i \<Rightarrow> 'b \<Rightarrow> 'b" and t :: "'i \<Rightarrow> real"
  assumes "subspace M" "\<And>l. l \<in> set L \<Longrightarrow> Modules.module_hom scale scale (T l)"
    and "\<And>l. l \<in> set L \<Longrightarrow> has_type z M s (T l) (t l)"
  shows "has_type z M s (foldr (\<lambda>l g. T l \<circ> g) L id) (sum_list (map t L))"
  sorry

end

text \<open>Two modules over the same ring.\<close>
locale omodule_pair = m1: omodule s1 + m2: omodule s2
  for s1 :: "'a::comm_ring_1 \<Rightarrow> 'b::ab_group_add \<Rightarrow> 'b"
    and s2 :: "'a \<Rightarrow> 'c::ab_group_add \<Rightarrow> 'c"
begin

text \<open>
  Lean \<open>IndexDvd.comap\<close>. \<open>IndexDvd\<close> pulls back along a linear map \<open>f : U \<rightarrow> V\<close>: if it holds for
  \<open>(M, N, z)\<close>, \<open>f(M') \<subseteq> M\<close> and every \<open>x\<close> in \<open>M'\<close> with \<open>f(x)\<close> in \<open>N\<close> lies in \<open>N'\<close>, then it holds
  for \<open>(M', N', z)\<close>. (Here \<open>U\<close> is the first module of the pair and \<open>V\<close> the second.)
\<close>
lemma index_dvd_comap:
  assumes "m2.subspace M" "m2.subspace N" "m1.subspace M'" "m1.subspace N'"
    and "m2.index_dvd M N z" "Modules.module_hom s1 s2 f"
    and "M' \<subseteq> {x. f x \<in> M}" "\<And>x. x \<in> M' \<Longrightarrow> f x \<in> N \<Longrightarrow> x \<in> N'"
  shows "m1.index_dvd M' N' z"
  sorry

text \<open>
  Lean \<open>IndexDvd.map\<close>. \<open>IndexDvd\<close> pushes forward along a linear map \<open>f\<close>: if it holds for
  \<open>(M, N, z)\<close>, \<open>M' \<subseteq> f(M) + N'\<close> and \<open>f(N) \<subseteq> N'\<close>, then it holds for \<open>(M', N', z)\<close>.
  (Here \<open>f\<close> goes from the first module of the pair, which contains \<open>M\<close> and \<open>N\<close>, to the second.)
\<close>
lemma index_dvd_map:
  assumes "m1.subspace M" "m1.subspace N" "m2.subspace M'" "m2.subspace N'"
    and "m1.index_dvd M N z" "Modules.module_hom s1 s2 f"
    and "M' \<subseteq> {f x + y | x y. x \<in> M \<and> y \<in> N'}" "f ` N \<subseteq> N'"
  shows "m2.index_dvd M' N' z"
  sorry

text \<open>
  Lean \<open>IndexDvd.sup\<close>. Let \<open>f\<^sub>i : V \<rightarrow> U\<close> be \<open>O\<close>-linear, \<open>M \<subset> V\<close>, \<open>N' \<subset> U\<close> submodules, with
  \<open>IndexDvd\<close> holding for \<open>(M, f\<^sub>i\<inverse>(N'), z)\<close> for each \<open>i\<close>. For finite \<open>s\<close> it then holds for
  \<open>(Q, N', z\<^bsup>|s|\<^esup>)\<close>, \<open>Q\<close> the span of \<open>N'\<close> and the \<open>f\<^sub>i(M)\<close>, \<open>i \<in> s\<close>.
\<close>
lemma index_dvd_sup:
  fixes f :: "'i \<Rightarrow> 'b \<Rightarrow> 'c"
  assumes "m1.subspace M" "m2.subspace N'" "\<And>i. Modules.module_hom s1 s2 (f i)"
    and "\<And>i. m1.index_dvd M {x. f i x \<in> N'} z" "finite s"
  shows "m2.index_dvd (m2.span ((\<Union>i \<in> s. f i ` M) \<union> N')) N' (z ^ card s)"
  sorry

end

text \<open>
  Lean \<open>IndexDvd.of_det_dvd\<close>. Let \<open>O\<close> be a valuation domain and \<open>A\<close> a square matrix over \<open>O\<close>
  indexed by \<open>\<iota>\<close> whose determinant divides \<open>z\<close>. If \<open>N\<close> contains the image of \<open>A\<close> in \<open>O\<^sup>\<iota>\<close>, then
  \<open>IndexDvd\<close> holds for \<open>(O\<^sup>\<iota>, N, z)\<close>. A valuation ring is a domain in which, of any two elements,
  one divides the other (Mathlib \<open>ValuationRing\<close>).
\<close>
lemma index_dvd_of_det_dvd:
  fixes A :: "'a::idom^'i::finite^'i" and N :: "('a^'i) set" and z :: 'a
  assumes "\<And>a b :: 'a. a dvd b \<or> b dvd a"
    and "Modules.module.subspace (*s) N"
    and "Determinants.det A dvd z" "range (\<lambda>v. A *v v) \<subseteq> N"
  shows "omodule.index_dvd (*s) (UNIV :: ('a^'i) set) N z"
  sorry

end
