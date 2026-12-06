(*  Port of New/Trace/BadShare.lean (statements): primitive labels, good tuples, cubic twists of
    cuspidal characters, and the bound for the share of bad types.

    Encodings.
    - A finite field is a type 'k of classes field and finite; polynomials are 'k poly.
    - GL_n(k) is the set of invertible matrices in 'k^'n^'n; an element of the group algebra
      \<complex>[GL_n(k)] is the function of its coefficients, a function on matrices (only its values on
      invertible matrices matter). An element of \<complex>[\<Prod>\<^sub>w GL_n(k\<^sub>w)] is a function on tuples.
    - Lean's families (k\<^sub>w) of finite fields indexed by w are families of ONE field 'k here: HOL
      cannot vary the type with w. In bad_share_le all k\<^sub>w have the same cardinality, hence are
      isomorphic; in the proof's use of goodTuples (Data.goodTupleFamilies) the k\<^sub>w are the residue
      fields at the places above one prime g\<^sub>i that splits completely.
    - Roots in the algebraic closure are avoided: see is_primitive_label. *)
theory Bad_Share
  imports
    "../Data/Parameters"
    "HOL-Computational_Algebra.Computational_Algebra"
    "HOL-Analysis.Determinants"
begin

section \<open>Placeholders\<close>

text \<open>
  Lean \<open>(labelChar (faithfulChar k) c).evalGL (n := n) : GL n k \<rightarrow> \<complex>\<close>
  (Lib/LocalGL/Green/FrobeniusOrbits.lean, MackeyFormula.lean): the value on \<open>g \<in> GL\<^sub>n(k)\<close> of the
  class function \<open>\<Xi>\<^sub>c\<close>, the product by parabolic induction of Green's cuspidal class functions
  \<open>\<tau>\<^sub>P\<close> over the monic irreducible factors \<open>P\<close> of \<open>c\<close> with multiplicity (\<open>\<Xi>\<^sub>0 = 0\<close>), formed with a
  chosen injective character of the multiplicative group of the algebraic closure of \<open>k\<close>.
  To define it one needs the Hall algebra of class functions on \<open>GL\<^sub>n(\<bbbF>\<^sub>q)\<close>, parabolic induction
  and Green's cuspidal characters. AFP checked: none (no character theory of \<open>GL\<^sub>n(\<bbbF>\<^sub>q)\<close>; the entry
  Finite_Fields has the fields only).
\<close>
consts label_char_gl :: "'k::{field,finite} poly \<Rightarrow> 'k^'n::finite^'n \<Rightarrow> complex"

section \<open>Labels\<close>

text \<open>
  Lean \<open>IsLabel r c\<close> (Lib/LocalGL/Green/FrobeniusOrbits.lean): \<open>c\<close> is a label of degree \<open>r\<close>, a
  monic squarefree polynomial over \<open>k\<close> of degree \<open>r\<close> with nonzero constant term.
\<close>
definition is_label :: "nat \<Rightarrow> 'k::{field,finite} poly \<Rightarrow> bool" where
  "is_label r c \<longleftrightarrow> monic c \<and> squarefree c \<and> degree c = r \<and> coeff c 0 \<noteq> 0"

text \<open>
  Lean \<open>labelIdem n c\<close> (same file): the element \<open>e\<^sub>c = \<Sum>\<^sub>g (\<Xi>\<^sub>c(1)/|G|) conj \<Xi>\<^sub>c(g) g\<close> of \<open>\<complex>[G]\<close>,
  \<open>G = GL\<^sub>n(k)\<close>, if \<open>c\<close> is a label of degree \<open>|n|\<close>; zero otherwise. Given by its coefficients.
\<close>
definition label_idem :: "'k::{field,finite} poly \<Rightarrow> 'k^'n::finite^'n \<Rightarrow> complex" where
  "label_idem c g =
     (if is_label CARD('n) c \<and> invertible g then
        label_char_gl c (mat 1 :: 'k^'n^'n) / of_nat (card {h :: 'k^'n^'n. invertible h}) *
          cnj (label_char_gl c g)
      else 0)"

text \<open>
  Lean \<open>tupleIdem n c\<close> (Lib/LocalGL/Green/LabelIdempotents.lean): the pure tensor \<open>\<Otimes>\<^sub>w e\<^bsub>c\<^sub>w\<^esub>\<close> in
  the group algebra of \<open>\<Prod>\<^sub>w GL\<^sub>n(k\<^sub>w)\<close>; its coefficient at \<open>(s\<^sub>w)\<close> is the product of the
  coefficients of the \<open>e\<^bsub>c\<^sub>w\<^esub>\<close> at \<open>s\<^sub>w\<close> (Lean \<open>piTensorElem\<close>).
\<close>
definition tuple_idem ::
    "('i::finite \<Rightarrow> 'k::{field,finite} poly) \<Rightarrow> ('i \<Rightarrow> 'k^'n::finite^'n) \<Rightarrow> complex" where
  "tuple_idem c s = (\<Prod>w \<in> UNIV. label_idem (c w) (s w))"

text \<open>
  Mathlib \<open>Polynomial.scaleRoots p s\<close>: the polynomial \<open>\<Sum>\<^sub>i p\<^sub>i s\<^bsup>deg p - i\<^esup> X\<^sup>i\<close>, whose roots are
  \<open>s\<close> times those of \<open>p\<close>.
\<close>
definition scale_roots :: "'a::comm_semiring_1 poly \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "scale_roots p s = (\<Sum>i \<le> degree p. monom (coeff p i * s ^ (degree p - i)) i)"

text \<open>
  The characteristic polynomial \<open>det(X - g)\<close> of a square matrix (Mathlib \<open>Matrix.charpoly\<close>).
  (AFP: \<open>char_poly\<close> in Jordan_Normal_Form.Char_Poly, for the matrix type of that entry.)
\<close>
definition charpoly_mat :: "'a::comm_ring_1^'n::finite^'n \<Rightarrow> 'a poly" where
  "charpoly_mat g =
     Determinants.det (vec_lambda (\<lambda>i. vec_lambda (\<lambda>j. (if i = j then [:0, 1:] else 0) - [:g $ i $ j:])))"

section \<open>Primitive labels\<close>

text \<open>
  Lean \<open>IsPrimitiveLabel r c\<close>. \<open>c\<close> is a primitive label of degree \<open>r\<close>: an irreducible label of
  degree \<open>r\<close> with a root of multiplicative order \<open>q\<^sup>r - 1\<close> in the algebraic closure, \<open>q = |k|\<close>.

  The root is avoided as follows. Let \<open>c\<close> be irreducible and \<open>\<xi>\<close> a root of \<open>c\<close> in the algebraic
  closure (one exists). Then \<open>c\<close> is an associate of the minimal polynomial of \<open>\<xi>\<close>, so
  \<open>\<xi>\<^sup>l = 1\<close> iff \<open>c\<close> divides \<open>X\<^sup>l - 1\<close>, for every \<open>l\<close>. Mathlib's \<open>IsPrimitiveRoot \<xi> N\<close> says
  \<open>\<xi>\<^sup>N = 1\<close> and \<open>N\<close> divides every \<open>l\<close> with \<open>\<xi>\<^sup>l = 1\<close>; hence it holds for some root iff
  \<open>c\<close> divides \<open>X\<^sup>N - 1\<close> and \<open>N\<close> divides every \<open>l\<close> such that \<open>c\<close> divides \<open>X\<^sup>l - 1\<close>
  (this covers \<open>N = 0\<close>, the case \<open>r = 0\<close>, too).
\<close>
definition is_primitive_label :: "nat \<Rightarrow> 'k::{field,finite} poly \<Rightarrow> bool" where
  "is_primitive_label r c \<longleftrightarrow>
     is_label r c \<and> irreducible c \<and>
     c dvd monom 1 (CARD('k) ^ r - 1) - 1 \<and>
     (\<forall>l. c dvd monom 1 l - 1 \<longrightarrow> CARD('k) ^ r - 1 dvd l)"

text \<open>
  Lean \<open>IsPrimitiveLabel.scaleRoots\<close>. Let \<open>a \<in> k\<^sup>\<times>\<close> with \<open>a\<^sup>M = 1\<close>, and \<open>M\<^sup>2\<close> dividing \<open>|k| - 1\<close>.
  If \<open>c\<close> is primitive for \<open>r\<close> (irreducible, with a root of order \<open>|k|\<^sup>r - 1\<close>), so is the
  polynomial whose roots are \<open>a\<close> times those of \<open>c\<close>.
\<close>
lemma is_primitive_label_scale_roots:
  fixes a :: "'k::{field,finite}" and c :: "'k poly"
  assumes "a \<noteq> 0" "a ^ M = 1" "M ^ 2 dvd CARD('k) - 1" "is_primitive_label r c"
  shows "is_primitive_label r (scale_roots c a)"
  sorry

text \<open>
  Lean \<open>IsPrimitiveLabel.isPrimitiveRoot_prod_roots\<close>. The norm of a generator is a generator: for
  a primitive label \<open>c\<close> of degree \<open>r\<close>, the product of its roots has order \<open>|k| - 1\<close>, and for one
  exponent \<open>e\<close> it equals \<open>\<xi>\<^sup>e\<close> for every root \<open>\<xi>\<close>.

  Lean takes the roots in the algebraic closure, with multiplicity. For monic \<open>c\<close> their product is
  the image of \<open>(-1)\<^bsup>deg c\<^esup> c(0) \<in> k\<close>, and being a primitive root of order \<open>|k| - 1\<close> is the same in
  \<open>k\<close> and in the closure. For irreducible \<open>c\<close> and \<open>b \<in> k\<close>, every root \<open>\<xi>\<close> has \<open>\<xi>\<^sup>e = b\<close> iff \<open>c\<close>
  divides \<open>X\<^sup>e - b\<close>.
\<close>
lemma is_primitive_label_is_primitive_root_prod_roots:
  fixes c :: "'k::{field,finite} poly"
  assumes "is_primitive_label r c"
  defines "b \<equiv> (- 1) ^ degree c * coeff c 0"
  shows "b ^ (CARD('k) - 1) = 1 \<and> (\<forall>l. b ^ l = 1 \<longrightarrow> CARD('k) - 1 dvd l)"
    and "\<exists>e. c dvd monom 1 e - [:b:]"
  sorry

text \<open>
  Lean \<open>goodTuples M r\<close>. The set of tuples \<open>(c\<^sub>w)\<close> of monic polynomials of degree \<open>r\<close> over the
  finite fields \<open>k\<^sub>w\<close>, each an allowed label of degree \<open>r\<close> (no root \<open>x\<close> with \<open>x\<^sup>M = 1\<close>), with at
  least one \<open>c\<^sub>w\<close> irreducible with a primitive root. (Here all \<open>k\<^sub>w\<close> are the same field; see the
  header.)
\<close>
definition good_tuples :: "nat \<Rightarrow> nat \<Rightarrow> ('i::finite \<Rightarrow> 'k::{field,finite} poly) set" where
  "good_tuples M r =
     {c. (\<forall>w. monic (c w) \<and> degree (c w) = r) \<and>
         (\<forall>w. is_label r (c w) \<and> (\<forall>x. x ^ M = 1 \<longrightarrow> poly (c w) x \<noteq> 0)) \<and>
         (\<exists>w. is_primitive_label r (c w))}"

text \<open>
  Lean \<open>exists_labelIdem_eq_off_irreducible\<close>. Let \<open>|k| \<equiv> 1 mod 9\<close>, \<open>r = |n| = 3\<^bsup>a+1\<^esup>\<close>, and \<open>S\<close>,
  \<open>T\<close> have at most one element each. Some \<open>P\<close> has \<open>e\<^sub>P(g) = e\<^sub>c(g)\<close> for all \<open>g\<close> with reducible
  characteristic polynomial and, if \<open>c\<close> is a primitive label of degree \<open>r\<close>, is one outside
  \<open>S \<union> T\<close>.
\<close>
lemma exists_label_idem_eq_off_irreducible:
  fixes c :: "'k::{field,finite} poly" and S T :: "'k poly set"
  assumes "CARD('n::finite) = 3 ^ (a + 1)" "9 dvd CARD('k) - 1"
    and "\<And>x y. x \<in> S \<Longrightarrow> y \<in> S \<Longrightarrow> x = y" "\<And>x y. x \<in> T \<Longrightarrow> y \<in> T \<Longrightarrow> x = y"
  shows "\<exists>P. (is_primitive_label CARD('n) c \<longrightarrow> is_primitive_label CARD('n) P \<and> P \<notin> S \<union> T) \<and>
           (\<forall>g :: 'k^'n^'n. invertible g \<longrightarrow> \<not> irreducible (charpoly_mat g) \<longrightarrow>
              label_idem c g = label_idem P g)"
  sorry

text \<open>
  Lean \<open>bad_share_le\<close>. Bad share: take \<open>f\<close> fields of order \<open>q\<close>, \<open>1 < r = |n| < q\<close>, \<open>M \<ge> 1\<close>,
  \<open>(1 + M + 2r)/q \<le> \<epsilon> \<le> 1\<close>, \<open>2r (2r log q + 1) L \<le> f\<close>. For \<open>e\<close> the sum of \<open>tupleIdem\<close> over
  \<open>goodTuples M r\<close>, \<open>Re (1 - e)(1) \<le> f \<epsilon> + exp(-L)\<close>.
  Here \<open>q = |k|\<close>, \<open>r = |n|\<close> and \<open>f\<close> is the size of the index type of the family.
\<close>
lemma bad_share_le:
  fixes \<epsilon> L :: real and M :: nat
  defines "q \<equiv> CARD('k::{field,finite})" and "r \<equiv> CARD('n::finite)" and "f \<equiv> CARD('i::finite)"
  assumes "M \<noteq> 0" "1 < r" "r < q" "\<epsilon> \<le> 1"
    and "(1 + real M + 2 * real r) / real q \<le> \<epsilon>"
    and "2 * real r * (2 * (real r * ln (real q)) + 1) * L \<le> real f"
  shows "Re (1 - (\<Sum>c \<in> (good_tuples M r :: ('i \<Rightarrow> 'k poly) set).
                 tuple_idem c (\<lambda>_. mat 1 :: 'k^'n^'n))) \<le> real f * \<epsilon> + exp (- L)"
  sorry

end
