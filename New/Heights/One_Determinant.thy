(*  Port of New/Heights/OneDeterminant.lean (statements): few translates nearly span; height of one
    Gram determinant.

    Encodings.
    - Complex vector spaces and complex inner product spaces are given by an explicit scaling
      (locale vector_space of HOL) and an explicit inner product (locale cinner_space below), since
      the base session has no class of complex inner product spaces. The AFP entry
      Complex_Bounded_Operators (theory Complex_Inner_Product0, class complex_inner, constant cinner,
      conjugate-linear in the first argument as in Mathlib) is the library notion that should
      replace cinner_space; it is not in GRH_Base.
    - Finite groups are types of class group_add (not assumed commutative) and finite, written
      additively: Lean's a\<inverse> * b is - a + b.
    - Fintype index types are type variables of class finite; matrices are those of HOL-Analysis.
    - The tensor product EuclideanSpace \<complex> m \<otimes> H is modelled by the functions 'm \<Rightarrow> 'h (the
      coordinates of a tensor along the standard basis of the first factor), with inner product
      \<Sum>i. \<langle>T i, T' i\<rangle>. (AFP candidate: Hilbert_Space_Tensor_Product, not in GRH_Base.) *)
theory One_Determinant
  imports Heights
begin

section \<open>Placeholders\<close>

text \<open>
  Lean \<open>\<Sigma> l : Nat.Primes, \<complex> \<rightarrow>+* \<complex>_[l]\<close>: the pairs of a prime \<open>l\<close> and a ring homomorphism \<open>j\<close> from
  \<open>\<complex>\<close> to \<open>\<complex>\<^sub>l\<close>, the completion of the algebraic closure of \<open>\<rat>\<^sub>l\<close> (Mathlib \<open>\<complex>_[l]\<close>). In Lean the
  prime is part of the type of \<open>j\<close>.
  AFP checked: Padic_Field (theory Padic_Fields) has \<open>\<rat>\<^sub>p\<close> in carrier style; there is no \<open>\<complex>\<^sub>p\<close>.
\<close>
typedecl cp_hom

text \<open>The prime \<open>l\<close> of a homomorphism \<open>j : \<complex> \<rightarrow>+* \<complex>_[l]\<close>.\<close>
consts cp_hom_prime :: "cp_hom \<Rightarrow> nat"

text \<open>Lean \<open>fun z : \<complex> \<mapsto> \<parallel>j z\<parallel>\<close> (type \<open>\<complex> \<rightarrow> \<real>\<close>), with the norm of \<open>\<complex>_[l]\<close>.\<close>
consts cp_hom_norm :: "cp_hom \<Rightarrow> complex \<Rightarrow> real"

text \<open>
  Lean \<open>j.comp (starRingEnd \<complex>)\<close> (type \<open>\<complex> \<rightarrow>+* \<complex>_[l]\<close>): \<open>j\<close> composed with complex conjugation; it
  has the same prime.
\<close>
consts cp_hom_conj :: "cp_hom \<Rightarrow> cp_hom"

section \<open>Complex inner product spaces\<close>

text \<open>
  A complex inner product space (Mathlib \<open>InnerProductSpace \<complex> H\<close> on a \<open>NormedAddCommGroup H\<close>):
  a complex vector space with a form \<open>ip\<close> that is conjugate-linear in the first argument, linear
  in the second, hermitian and positive definite. No completeness is assumed. The norm of Mathlib
  is \<open>nrm\<close>.
\<close>
locale cinner_space = vector_space scale
  for scale :: "complex \<Rightarrow> 'h::ab_group_add \<Rightarrow> 'h" +
  fixes ip :: "'h \<Rightarrow> 'h \<Rightarrow> complex"
  assumes ip_add_right: "ip x (y + z) = ip x y + ip x z"
    and ip_scale_right: "ip x (scale c y) = c * ip x y"
    and ip_cnj: "ip y x = cnj (ip x y)"
    and ip_pos: "x \<noteq> 0 \<Longrightarrow> 0 < Re (ip x x)"
begin

definition nrm :: "'h \<Rightarrow> real" where
  "nrm x = sqrt (Re (ip x x))"

text \<open>Mathlib \<open>Matrix.gram \<complex> v\<close>: the Gram matrix \<open>(\<langle>v i, v j\<rangle>)\<close> of a finite family.\<close>
definition gram :: "('s::finite \<Rightarrow> 'h) \<Rightarrow> complex^'s^'s" where
  "gram v = vec_lambda (\<lambda>i. vec_lambda (\<lambda>j. ip (v i) (v j)))"

text \<open>
  An orthonormal basis indexed by a finite type (Mathlib \<open>OrthonormalBasis m \<complex> H\<close>): an orthonormal
  family that spans.
\<close>
definition orthonormal_basis :: "('m::finite \<Rightarrow> 'h) \<Rightarrow> bool" where
  "orthonormal_basis b \<longleftrightarrow> (\<forall>i j. ip (b i) (b j) = (if i = j then 1 else 0)) \<and> span (range b) = UNIV"

text \<open>The inner product of two tensors in \<open>\<complex>\<^sup>m \<otimes> H\<close>, given by their coordinates.\<close>
definition tensor_ip :: "('m::finite \<Rightarrow> 'h) \<Rightarrow> ('m \<Rightarrow> 'h) \<Rightarrow> complex" where
  "tensor_ip T T' = (\<Sum>i \<in> UNIV. ip (T i) (T' i))"

text \<open>
  Lean \<open>inner_sum_sum_eq_card_mul\<close>: if \<open>\<langle>u a, v b\<rangle> = f(a\<inverse> b)\<close> for all \<open>a, b\<close> in a finite group
  \<open>G\<close>, then \<open>\<langle>\<Sum>\<^sub>a u a, \<Sum>\<^sub>a v a\<rangle> = |G| \<Sum> f\<close>.
\<close>
lemma inner_sum_sum_eq_card_mul:
  fixes u v :: "'g::{group_add,finite} \<Rightarrow> 'h" and f :: "'g \<Rightarrow> complex"
  assumes "\<And>a b. ip (u a) (v b) = f (- a + b)"
  shows "ip (\<Sum>a \<in> UNIV. u a) (\<Sum>a \<in> UNIV. v a) = of_nat CARD('g) * (\<Sum>a \<in> UNIV. f a)"
  sorry

text \<open>
  Lean \<open>card_mul_sum_det_le\<close>. Let \<open>\<pi>\<close> represent a finite group on \<open>\<bbbF>\<^sub>q\<^sup>n\<close>, \<open>\<pi>'\<close> be contragredient,
  \<open>A\<close>, \<open>A'\<close> be \<open>n \<times> m\<close> matrices (\<open>A True\<close>, \<open>A False\<close>), \<open>\<Theta> \<ge> 0\<close> of positive type (the Gram function
  of a family \<open>u\<close> of vectors of an inner product space). If the fixers of \<open>A v\<close>, \<open>A' v\<close>
  (\<open>v \<noteq> 0\<close>; under \<open>\<pi>'\<close> for \<open>A True\<close> and under \<open>\<pi>\<close> for \<open>A False\<close>) have \<open>\<Theta>\<close>-mass \<open>\<le> Y\<close>, then
  \<open>q \<Theta>{det A\<^sup>T \<pi>(s) A' = 0} \<le> 2 \<Theta>(G) + q\<^bsup>m + n/2\<^esup> Y\<close>.
  The contragredient is Lean's \<open>invTransposeGL g = (g\<inverse>)\<^sup>T\<close>.
\<close>
lemma card_mul_sum_det_le:
  fixes \<pi> :: "'g::{group_add,finite} \<Rightarrow> 'k::{field,finite}^'n::finite^'n"
    and A :: "bool \<Rightarrow> 'k^'m::finite^'n"
    and \<Theta> :: "'g \<Rightarrow> real" and u :: "'g \<Rightarrow> 'h" and Y :: real
  assumes "\<And>a. invertible (\<pi> a)" "\<And>a b. \<pi> (a + b) = \<pi> a ** \<pi> b"
    and "\<And>s. 0 \<le> \<Theta> s"
    and "\<And>a b. ip (u a) (u b) = of_real (\<Theta> (- a + b))"
    and "0 \<le> Y"
    and "\<And>b v. v \<noteq> 0 \<Longrightarrow>
           (\<Sum>s | A b *v v = (if b then transpose (matrix_inv (\<pi> s)) else \<pi> s) *v (A b *v v). \<Theta> s) \<le> Y"
  shows "real CARD('k) * (\<Sum>s | Determinants.det (transpose (A True) ** \<pi> s ** A False) = 0. \<Theta> s) \<le>
           2 * (\<Sum>s \<in> UNIV. \<Theta> s) + real CARD('k) ^ CARD('m) * sqrt (real CARD('k) ^ CARD('n)) * Y"
  sorry

text \<open>
  Lean \<open>dyadSum b v\<close>. For a finite family of vectors \<open>v\<^sub>x\<close> in \<open>H\<close>, the tensor
  \<open>\<Sum>\<^sub>x v\<^sub>x-bar \<otimes> v\<^sub>x\<close>, where \<open>v\<^sub>x\<close>-bar is the vector of conjugated coordinates \<open>\<langle>v\<^sub>x, b\<^sub>i\<rangle>\<close> of \<open>v\<^sub>x\<close>
  in the orthonormal basis \<open>b\<close>. The tensor is given by its coordinates along the first factor.
\<close>
definition dyad_sum :: "('m::finite \<Rightarrow> 'h) \<Rightarrow> ('n::finite \<Rightarrow> 'h) \<Rightarrow> ('m \<Rightarrow> 'h)" where
  "dyad_sum b v = (\<lambda>i. \<Sum>x \<in> UNIV. scale (ip (v x) (b i)) (v x))"

text \<open>
  Lean \<open>inner_dyadSum\<close>: \<open>\<langle>dyadSum b v, dyadSum b w\<rangle> = \<Sum>\<^sub>x \<Sum>\<^sub>y |\<langle>w\<^sub>y, v\<^sub>x\<rangle>|\<^sup>2\<close>, for an orthonormal
  basis \<open>b\<close> of \<open>H\<close>.
\<close>
lemma inner_dyad_sum:
  fixes b :: "'m::finite \<Rightarrow> 'h" and v :: "'n::finite \<Rightarrow> 'h" and w :: "'l::finite \<Rightarrow> 'h"
  assumes "orthonormal_basis b"
  shows "tensor_ip (dyad_sum b v) (dyad_sum b w) =
           of_real (\<Sum>x \<in> UNIV. \<Sum>y \<in> UNIV. (norm (ip (w y) (v x))) ^ 2)"
  sorry

text \<open>
  Lean \<open>finrank_sub_le_re_inner_dyadSum\<close>. Let \<open>P : \<complex>\<^sup>n \<rightarrow> H\<close> and \<open>R : H \<rightarrow> H\<close> be linear, with
  \<open>P v - R P v \<in> A\<close> for all \<open>v \<in> U\<close>. Then
  \<open>dim U - \<Sum>\<^sub>x \<parallel>(P\<^sup>*P - 1) e\<^sub>x\<parallel> \<le> \<parallel>p\<^sub>A P\<parallel>\<^sup>2 + \<parallel>R P\<parallel>\<^sup>2\<close> in Hilbert-Schmidt norms, \<open>p\<^sub>A\<close> the orthogonal
  projection to \<open>A\<close> (first norm written with \<open>dyadSum\<close>).

  Here \<open>P\<close> is given by the vectors \<open>p x = P e\<^sub>x\<close>, so \<open>P v = \<Sum>\<^sub>x v\<^sub>x p\<^sub>x\<close> and
  \<open>(P\<^sup>*P - 1) e\<^sub>x\<close> has coordinates \<open>\<langle>p\<^sub>y, p\<^sub>x\<rangle> - \<delta>\<^sub>x\<^sub>y\<close>. Lean uses the orthonormal basis
  \<open>stdOrthonormalBasis \<complex> A\<close> of \<open>A\<close>; the right-hand side does not depend on this choice (by
  \<open>inner_dyadSum\<close> it is \<open>\<Sum>\<^sub>x \<parallel>p\<^sub>A p\<^sub>x\<parallel>\<^sup>2\<close>), and the statement is made for every orthonormal family
  \<open>a\<close> spanning \<open>A\<close>. \<open>H\<close> is finite-dimensional because it has the finite orthonormal basis \<open>b\<close>.
\<close>
lemma finrank_sub_le_re_inner_dyad_sum:
  fixes b :: "'m::finite \<Rightarrow> 'h" and p :: "'n::finite \<Rightarrow> 'h" and R :: "'h \<Rightarrow> 'h"
    and U :: "(complex^'n) set" and A :: "'h set" and a :: "'l::finite \<Rightarrow> 'h" and \<epsilon> :: real
  assumes "orthonormal_basis b"
    and "Vector_Spaces.linear scale scale R"
    and "vec.subspace U" "subspace A"
    and "\<And>i j. ip (a i) (a j) = (if i = j then 1 else 0)" "span (range a) = A"
    and "(\<Sum>x \<in> UNIV. sqrt (\<Sum>y \<in> UNIV. (norm (ip (p y) (p x) - (if y = x then 1 else 0))) ^ 2)) \<le> \<epsilon>"
    and "\<And>v. v \<in> U \<Longrightarrow>
           (\<Sum>x \<in> UNIV. scale (v $ x) (p x)) - R (\<Sum>x \<in> UNIV. scale (v $ x) (p x)) \<in> A"
  shows "real (vec.dim U) - \<epsilon> - (\<Sum>x \<in> UNIV. (nrm (R (p x))) ^ 2) \<le>
           Re (tensor_ip (dyad_sum b p) (dyad_sum b a))"
  sorry

end

section \<open>Few translates\<close>

text \<open>Two complex vector spaces \<open>V\<close> and \<open>W\<close>.\<close>
locale two_complex_spaces = V: vector_space sV + W: vector_space sW
  for sV :: "complex \<Rightarrow> 'v::ab_group_add \<Rightarrow> 'v" and sW :: "complex \<Rightarrow> 'w::ab_group_add \<Rightarrow> 'w"
begin

text \<open>
  Lean \<open>IsSpread B \<eta>\<close>. For every subspace \<open>F\<close> of \<open>W\<close> some index \<open>s\<close> has
  \<open>dim (B s)\<inverse>F \<le> ((1 + \<phi>)/2 + \<eta>) dim V\<close>, where \<open>\<phi> = dim F / dim W\<close>.
  (Dimensions are Mathlib's \<open>finrank\<close>, which is 0 for spaces of infinite dimension; so is \<open>dim\<close>
  of HOL, the cardinality of a basis.)
\<close>
definition is_spread :: "('s \<Rightarrow> 'v \<Rightarrow> 'w) \<Rightarrow> real \<Rightarrow> bool" where
  "is_spread B \<eta> \<longleftrightarrow>
     (\<forall>F. W.subspace F \<longrightarrow>
        (\<exists>s. real (V.dim {v. B s v \<in> F}) \<le>
               ((1 + real (W.dim F) / real (W.dim UNIV)) / 2 + \<eta>) * real (V.dim UNIV)))"

text \<open>
  Lean \<open>exists_few_translates\<close>. Few translates. If \<open>\<eta> > 0\<close>, \<open>V \<noteq> 0\<close> and \<open>B\<close> is spread, some
  finite set \<open>t\<close> of indices has \<open>#t dim V \<le> 5 dim W log(1 + 1/\<eta>)\<close>, and the images of the \<open>B s\<close>,
  \<open>s \<in> t\<close>, span dimension \<open>\<ge> (1 - 4\<eta>) dim W\<close>. \<open>V\<close> and \<open>W\<close> are finite-dimensional. (Lean also
  fixes an inner product on \<open>W\<close>, which the statement does not mention.)
\<close>
lemma exists_few_translates:
  fixes B :: "'s \<Rightarrow> 'v \<Rightarrow> 'w" and \<eta> :: real
  assumes "\<exists>S. finite S \<and> V.span S = UNIV" "\<exists>S. finite S \<and> W.span S = UNIV"
    and "\<And>s. Vector_Spaces.linear sV sW (B s)"
    and "0 < \<eta>" "is_spread B \<eta>" "\<exists>v :: 'v. v \<noteq> 0"
  shows "\<exists>t. finite t \<and>
           real (card t) * real (V.dim UNIV) \<le> 5 * real (W.dim UNIV) * ln (1 + inverse \<eta>) \<and>
           (1 - 4 * \<eta>) * real (W.dim UNIV) \<le> real (W.dim (W.span (\<Union>s \<in> t. range (B s))))"
  sorry

end

text \<open>
  Lean \<open>exists_extend_basis_of_span_eq_top\<close>. In a finite-dimensional complex vector space \<open>V\<close>, a
  linearly independent family \<open>y\<close> of \<open>n\<close> vectors extends to a basis by adding finitely many
  members of a spanning set \<open>S\<close>. Families indexed by \<open>Fin n\<close> are functions on \<open>{..<n}\<close>; the
  family \<open>y \<oplus> z\<close> is \<open>y\<close> followed by \<open>z\<close>; a family is linearly independent if it is injective
  with independent range.
\<close>
lemma (in vector_space) exists_extend_basis_of_span_eq_top:
  fixes y :: "nat \<Rightarrow> 'b" and S :: "'b set" and n :: nat
  assumes "\<exists>S'. finite S' \<and> span S' = UNIV"
    and "inj_on y {..<n}" "independent (y ` {..<n})"
    and "span S = UNIV"
  shows "\<exists>k z. (\<forall>a < k. z a \<in> S) \<and>
           inj_on (\<lambda>i. if i < n then y i else z (i - n)) {..<n + k} \<and>
           independent ((\<lambda>i. if i < n then y i else z (i - n)) ` {..<n + k}) \<and>
           dim UNIV = n + k"
  sorry

section \<open>One determinant\<close>

text \<open>Two complex inner product spaces \<open>W\<close> and \<open>H\<close>.\<close>
locale two_cinner_spaces = W: cinner_space sW ipW + H: cinner_space sH ipH
  for sW :: "complex \<Rightarrow> 'w::ab_group_add \<Rightarrow> 'w" and ipW :: "'w \<Rightarrow> 'w \<Rightarrow> complex"
    and sH :: "complex \<Rightarrow> 'h::ab_group_add \<Rightarrow> 'h" and ipH :: "'h \<Rightarrow> 'h \<Rightarrow> complex"

text \<open>
  Lean \<open>one_determinant\<close>. One determinant. Let \<open>x\<close> be a basis of \<open>W\<close>, \<open>u o\<close> injective, all
  conjugates of the Gram determinant of \<open>u o \<circ> x\<close> of modulus \<open>\<le> exp \<alpha>\<close>, \<open>\<gamma>\<close> nonzero with
  \<open>|\<gamma>|\<^sup>-\<^sup>2\<close> of height \<open>\<le> g\<close>, all finite sums of \<open>e\<close> at most \<open>\<delta>\<close>. If for all \<open>\<iota>\<close> at \<open>l\<close> and
  \<open>j : \<complex> \<rightarrow> \<complex>\<^sub>l\<close> the pairing of \<open>\<Lambda> \<iota> (j \<circ> conj)\<close> with \<open>\<Lambda> \<iota> j\<close> is \<open>j\<close>-integral and a complex matrix
  \<open>m\<close> with \<open>|j(Determinants.det m)| \<ge> exp(-e l) |j(\<gamma> \<iota>)|\<^sup>k\<close> recombines \<open>u (\<theta> \<iota>) \<circ> x\<close> into \<open>\<Lambda> \<iota> j\<close>, then the
  squared-volume ratios of \<open>u (\<theta> \<iota>)\<close> to \<open>u o\<close> have height \<open>\<le> \<alpha> + 2\<delta> + k g\<close>.

  Encoding. Lean has a family \<open>H \<vartheta>\<close> of inner product spaces; here all \<open>H \<vartheta>\<close> are one space \<open>H\<close>
  (any family embeds isometrically in its orthogonal direct sum, and the statement only pairs
  vectors of the same \<open>H \<vartheta>\<close>). Mathlib's \<open>(u \<vartheta>).normDet ^ 2\<close> is the determinant of the Gram matrix
  of \<open>u \<vartheta> \<circ> e\<close> for any orthonormal basis \<open>e\<close> of \<open>W\<close> (Mathlib \<open>LinearMap.normDet_sq_eq_det_gram\<close>);
  the conclusion is stated for every orthonormal basis \<open>e\<close> of \<open>W\<close> indexed by \<open>S\<close> (one exists, as
  \<open>dim W = card S\<close>). In Lean the prime of \<open>j\<close> is that of \<open>\<iota>\<close> by typing.
\<close>
lemma (in two_cinner_spaces) one_determinant:
  fixes \<theta> :: "prime_padic_iso \<Rightarrow> 't" and u :: "'t \<Rightarrow> 'w \<Rightarrow> 'h" and o' :: 't
    and x :: "'s::finite \<Rightarrow> 'w" and \<alpha> \<delta> g :: real and \<gamma> :: "prime_padic_iso \<Rightarrow> complex"
    and e :: "nat \<Rightarrow> real" and \<Lambda> :: "prime_padic_iso \<Rightarrow> cp_hom \<Rightarrow> 'h set" and k :: nat
    and b :: "'s \<Rightarrow> 'w"
  assumes "\<exists>S'. finite S' \<and> W.span S' = UNIV"
    and "\<And>t. Vector_Spaces.linear sW sH (u t)"
    and "inj (u o')"
    and "inj x" "W.independent (range x)"
    and "W.dim UNIV = CARD('s)"
    and "\<And>\<sigma>. \<sigma> \<in> complex_ring_auts \<Longrightarrow> norm (\<sigma> (Determinants.det (H.gram (u o' \<circ> x)))) \<le> exp \<alpha>"
    and "\<And>\<iota>. \<gamma> \<iota> \<noteq> 0"
    and "height_le g (\<lambda>\<iota>. of_real (inverse ((norm (\<gamma> \<iota>)) ^ 2)))"
    and "\<And>U. finite U \<Longrightarrow> (\<Sum>l \<in> U. e l) \<le> \<delta>"
    and "\<And>\<iota> j x' y'. cp_hom_prime j = ppi_prime \<iota> \<Longrightarrow> x' \<in> \<Lambda> \<iota> (cp_hom_conj j) \<Longrightarrow> y' \<in> \<Lambda> \<iota> j \<Longrightarrow>
           cp_hom_norm j (ipH x' y') \<le> 1"
    and "\<And>\<iota> j. cp_hom_prime j = ppi_prime \<iota> \<Longrightarrow>
           \<exists>m :: ((complex, 's) vec, 's) vec.
             exp (- e (ppi_prime \<iota>)) * cp_hom_norm j (\<gamma> \<iota>) ^ k \<le> cp_hom_norm j (Determinants.det m) \<and>
             (\<forall>i. (\<Sum>l \<in> UNIV. sH (m $ i $ l) (u (\<theta> \<iota>) (x l))) \<in> \<Lambda> \<iota> j)"
    and "W.orthonormal_basis b"
  shows "height_le (\<alpha> + 2 * \<delta> + real k * g)
           (\<lambda>\<iota>. of_real (Re (Determinants.det (H.gram (u (\<theta> \<iota>) \<circ> b))) /
                         Re (Determinants.det (H.gram (u o' \<circ> b)))))"
  sorry

end
