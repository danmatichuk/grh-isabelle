(*  Prerequisites for the port of New/Data/Different.lean and the files after it: the Mathlib
    notions for number fields that the statements use (ring of integers, embeddings, trace and norm,
    finite places, valuations, different, discriminant, class number), defined concretely for
    subfields of \<complex>. No Lean file of grh-compact corresponds to this theory.

    Conventions. A number field is a subset F of \<complex> (a subfield of finite degree over \<rat>); any
    abstract number field is isomorphic to one of these. Rings are turned into HOL-Algebra
    structures by complex_ring, so that ideals, prime ideals and quotients are the library ones
    (HOL-Algebra.Ideal, HOL-Algebra.QuotRing). *)
theory Number_Field_Prereqs
  imports
    Complex_Main
    "HOL-Algebra.Algebra"
    "HOL-Computational_Algebra.Computational_Algebra"
    "HOL-Combinatorics.Permutations"
begin

text \<open>
  HOL-Algebra declares constants whose base names shadow the ones used throughout this port; the
  short names are given back to the number-theoretic and polynomial ones.
\<close>
hide_const (open) Divisibility.prime Polynomials.degree

section \<open>Subrings and subfields of the complex numbers\<close>

text \<open>The ring structure of \<open>\<complex>\<close> on a carrier set \<open>S\<close>, as a HOL-Algebra ring.\<close>
definition complex_ring :: "complex set \<Rightarrow> complex ring" where
  "complex_ring S = \<lparr>carrier = S, monoid.mult = (*), one = 1, ring.zero = 0, add = (+)\<rparr>"

text \<open>
  Mathlib \<open>NumberField F\<close>, for a subfield of \<open>\<complex>\<close>: \<open>F\<close> is a subfield and is spanned over \<open>\<rat>\<close> by
  finitely many elements.
\<close>
definition number_field :: "complex set \<Rightarrow> bool" where
  "number_field F \<longleftrightarrow>
     subfield F (complex_ring UNIV) \<and>
     (\<exists>B. finite B \<and> F = {\<Sum>b\<in>B. of_rat (q b) * b | q :: complex \<Rightarrow> rat. True})"

text \<open>Mathlib \<open>\<O> F\<close>: the ring of integers, the elements of \<open>F\<close> that are algebraic integers.\<close>
definition ring_ints :: "complex set \<Rightarrow> complex set" where
  "ring_ints F = {x \<in> F. algebraic_int x}"

abbreviation ring_of_ints :: "complex set \<Rightarrow> complex ring" where
  "ring_of_ints F \<equiv> complex_ring (ring_ints F)"

text \<open>
  The ring homomorphisms \<open>F \<rightarrow> \<complex>\<close> that fix \<open>K\<close> pointwise (Mathlib \<open>F \<rightarrow>\<^sub>a[K] \<complex>\<close>), extended by \<open>0\<close>
  outside \<open>F\<close>. For \<open>K = \<rat>\<close> these are the complex embeddings of \<open>F\<close>.
\<close>
definition field_homs :: "complex set \<Rightarrow> complex set \<Rightarrow> (complex \<Rightarrow> complex) set" where
  "field_homs K F =
     {\<sigma> \<in> ring_hom (complex_ring F) (complex_ring UNIV). (\<forall>x\<in>K. \<sigma> x = x) \<and> (\<forall>x. x \<notin> F \<longrightarrow> \<sigma> x = 0)}"

text \<open>Mathlib \<open>Module.finrank \<rat> F\<close> for a number field \<open>F \<subseteq> \<complex>\<close>: the number of complex embeddings.\<close>
definition field_degree :: "complex set \<Rightarrow> nat" where
  "field_degree F = card (field_homs \<rat> F)"

text \<open>Mathlib \<open>Algebra.trace K F\<close> and \<open>Algebra.norm K F\<close> for subfields \<open>K \<subseteq> F\<close> of \<open>\<complex>\<close>.\<close>
definition field_trace :: "complex set \<Rightarrow> complex set \<Rightarrow> complex \<Rightarrow> complex" where
  "field_trace K F x = (\<Sum>\<sigma>\<in>field_homs K F. \<sigma> x)"

definition field_norm :: "complex set \<Rightarrow> complex set \<Rightarrow> complex \<Rightarrow> complex" where
  "field_norm K F x = (\<Prod>\<sigma>\<in>field_homs K F. \<sigma> x)"

text \<open>Mathlib \<open>IsOfFinOrder y\<close> in the multiplicative monoid of a field: \<open>y\<close> is a root of unity.\<close>
definition is_of_fin_order :: "complex \<Rightarrow> bool" where
  "is_of_fin_order y \<longleftrightarrow> (\<exists>n>0. y ^ n = 1)"

text \<open>
  Mathlib \<open>Algebra.adjoin A {z}\<close> (written \<open>A[z]\<close>) for a subring \<open>A\<close> of \<open>\<complex>\<close>: the polynomial
  expressions in \<open>z\<close> with coefficients in \<open>A\<close>.
\<close>
definition ring_adjoin :: "complex set \<Rightarrow> complex \<Rightarrow> complex set" where
  "ring_adjoin A z = {\<Sum>k<n. a k * z ^ k | (n :: nat) a. \<forall>k<n. a k \<in> A}"

text \<open>Automorphisms of the field \<open>\<complex>\<close> (Mathlib \<open>\<complex> \<simeq>+* \<complex>\<close>), and those fixing \<open>K\<close> (\<open>Gal(\<complex>/K)\<close>).\<close>
definition complex_auts :: "(complex \<Rightarrow> complex) set" where
  "complex_auts = {\<sigma>. bij \<sigma> \<and> (\<forall>x y. \<sigma> (x + y) = \<sigma> x + \<sigma> y \<and> \<sigma> (x * y) = \<sigma> x * \<sigma> y)}"

definition complex_auts_over :: "complex set \<Rightarrow> (complex \<Rightarrow> complex) set" where
  "complex_auts_over K = {\<sigma> \<in> complex_auts. \<forall>x\<in>K. \<sigma> x = x}"

section \<open>Ideals and finite places\<close>

text \<open>
  Mathlib \<open>Ideal.span {y}\<close> in \<open>\<O> F\<close>, the product of two ideals of \<open>\<O> F\<close>, and the powers of an
  ideal.
\<close>
definition principal_ideal :: "complex set \<Rightarrow> complex \<Rightarrow> complex set" where
  "principal_ideal F y = (\<lambda>x. y * x) ` ring_ints F"

definition ideal_mult :: "complex set \<Rightarrow> complex set \<Rightarrow> complex set" where
  "ideal_mult I J = {\<Sum>i<n. a i * b i | (n :: nat) a b. \<forall>i<n. a i \<in> I \<and> b i \<in> J}"

primrec ideal_pow :: "complex set \<Rightarrow> complex set \<Rightarrow> nat \<Rightarrow> complex set" where
  "ideal_pow F I 0 = ring_ints F"
| "ideal_pow F I (Suc n) = ideal_mult (ideal_pow F I n) I"

text \<open>Mathlib \<open>Submodule.IsPrincipal\<close> for an ideal of \<open>\<O> F\<close>.\<close>
definition is_principal_ideal :: "complex set \<Rightarrow> complex set \<Rightarrow> bool" where
  "is_principal_ideal F I \<longleftrightarrow> (\<exists>y\<in>ring_ints F. I = principal_ideal F y)"

text \<open>
  Lean \<open>FinPlace F\<close> (Lib/Adelic/Adeles/CoprimeValuation.lean; Mathlib
  \<open>HeightOneSpectrum (\<O> F)\<close>): the finite places of \<open>F\<close>, that is, the non-zero prime ideals of its
  ring of integers. A place is the ideal itself, a set of complex numbers.
\<close>
definition fin_places :: "complex set \<Rightarrow> complex set set" where
  "fin_places F = {w. primeideal w (ring_of_ints F) \<and> w \<noteq> {0}}"

text \<open>Lean \<open>FinPlace.q\<close>: the absolute norm of the place, the cardinality of \<open>\<O> F / w\<close>.\<close>
definition place_q :: "complex set \<Rightarrow> complex set \<Rightarrow> nat" where
  "place_q F w = card (carrier (ring_of_ints F Quot w))"

text \<open>
  The complex conjugate of a place of a field stable under complex conjugation (Lean: the instance
  \<open>InvolutiveStar (FinPlace E)\<close> for a CM field, the preimage under conjugation).
\<close>
definition place_star :: "complex set \<Rightarrow> complex set" where
  "place_star w = cnj ` w"

text \<open>
  The order of an integer \<open>x \<noteq> 0\<close> of \<open>F\<close> at the place \<open>w\<close>: the largest \<open>n\<close> with \<open>x \<in> w\<^sup>n\<close>; and its
  extension \<open>ord\<^sub>w(a/b) = ord\<^sub>w(a) - ord\<^sub>w(b)\<close> to \<open>F\<^sup>\<times>\<close>. Mathlib's \<open>w.intValuation x\<close> and
  \<open>w.valuation F x\<close> (and \<open>Valued.v\<close> on the completion, restricted to \<open>F\<close>) are \<open>exp (- ord\<^sub>w x)\<close> in
  \<open>\<int>\<^sub>m\<^sub>0\<close>; statements \<open>valuation = exp (-k)\<close> are ported as \<open>place_val = k\<close>. The value at \<open>x = 0\<close>
  (Mathlib: valuation \<open>0\<close>) is not meaningful here.
\<close>
definition place_ord :: "complex set \<Rightarrow> complex set \<Rightarrow> complex \<Rightarrow> nat" where
  "place_ord F w x = Max {n. x \<in> ideal_pow F w n}"

definition place_val :: "complex set \<Rightarrow> complex set \<Rightarrow> complex \<Rightarrow> int" where
  "place_val F w x =
     (THE k. \<exists>a\<in>ring_ints F - {0}. \<exists>b\<in>ring_ints F - {0}.
        x = a / b \<and> k = int (place_ord F w a) - int (place_ord F w b))"

text \<open>
  Mathlib \<open>MulChar (\<O> F / w) \<complex>\<close> (Lean: \<open>MulChar (ResField w) \<complex>\<close>): the multiplicative characters of
  the residue field at \<open>w\<close>, as functions on \<open>\<complex>\<close> that are multiplicative on \<open>\<O> F\<close>, constant on
  classes modulo \<open>w\<close>, and zero on \<open>w\<close> and outside \<open>\<O> F\<close>. The trivial character and the order of a
  character (Mathlib \<open>orderOf\<close>; \<open>0\<close> if no power is trivial).
\<close>
definition res_chars :: "complex set \<Rightarrow> complex set \<Rightarrow> (complex \<Rightarrow> complex) set" where
  "res_chars F w =
     {T. T 1 = 1 \<and> (\<forall>x\<in>ring_ints F. \<forall>y\<in>ring_ints F. T (x * y) = T x * T y) \<and>
         (\<forall>x\<in>ring_ints F. \<forall>y\<in>w. T (x + y) = T x) \<and> (\<forall>x. x \<in> w \<or> x \<notin> ring_ints F \<longrightarrow> T x = 0)}"

definition res_char_one :: "complex set \<Rightarrow> complex set \<Rightarrow> complex \<Rightarrow> complex" where
  "res_char_one F w = (\<lambda>x. if x \<in> ring_ints F - w then 1 else 0)"

definition res_char_order :: "complex set \<Rightarrow> complex set \<Rightarrow> (complex \<Rightarrow> complex) \<Rightarrow> nat" where
  "res_char_order F w T =
     (if \<exists>n>0. \<forall>x\<in>ring_ints F - w. T x ^ n = 1
      then LEAST n. 0 < n \<and> (\<forall>x\<in>ring_ints F - w. T x ^ n = 1) else 0)"

section \<open>Different, discriminant, class number\<close>

text \<open>
  Mathlib \<open>differentIdeal (\<O> K) (\<O> F)\<close> for subfields \<open>K \<subseteq> F\<close>: the ideal of the \<open>x\<close> with
  \<open>x \<CC> \<subseteq> \<O> F\<close>, where \<open>\<CC>\<close> is the dual of \<open>\<O> F\<close> for the trace form. \<open>differentIdeal \<int> (\<O> F)\<close> is the
  case \<open>K = \<rat>\<close>.
\<close>
definition codifferent :: "complex set \<Rightarrow> complex set \<Rightarrow> complex set" where
  "codifferent K F = {c \<in> F. \<forall>y\<in>ring_ints F. field_trace K F (c * y) \<in> ring_ints K}"

definition different_ideal :: "complex set \<Rightarrow> complex set \<Rightarrow> complex set" where
  "different_ideal K F = {x \<in> F. \<forall>c\<in>codifferent K F. x * c \<in> ring_ints F}"

text \<open>The determinant of an \<open>n \<times> n\<close> matrix indexed by \<open>{..<n}\<close> (Leibniz formula).\<close>
definition det_upto :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a :: comm_ring_1) \<Rightarrow> 'a" where
  "det_upto n M = (\<Sum>p | p permutes {..<n}. of_int (sign p) * (\<Prod>i<n. M i (p i)))"

text \<open>
  Mathlib \<open>NumberField.discr F\<close>: the determinant of the trace form in a \<open>\<int>\<close>-basis of \<open>\<O> F\<close>; and
  \<open>NumberField.rootDiscr F = |discr F|\<^bsup>1/[F:\<rat>]\<^esup>\<close>.
\<close>
definition integral_basis :: "complex set \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> bool" where
  "integral_basis F n b \<longleftrightarrow>
     ring_ints F = {\<Sum>i<n. of_int (c i) * b i | c :: nat \<Rightarrow> int. True} \<and>
     (\<forall>c :: nat \<Rightarrow> int. (\<Sum>i<n. of_int (c i) * b i) = 0 \<longrightarrow> (\<forall>i<n. c i = 0))"

definition discr :: "complex set \<Rightarrow> complex" where
  "discr F =
     (THE D. \<exists>n b. integral_basis F n b \<and> D = det_upto n (\<lambda>i j. field_trace \<rat> F (b i * b j)))"

definition root_discr :: "complex set \<Rightarrow> real" where
  "root_discr F = norm (discr F) powr (1 / real (field_degree F))"

text \<open>
  Mathlib \<open>NumberField.classNumber F\<close>: the number of classes of non-zero ideals of \<open>\<O> F\<close>, two
  ideals being equivalent if \<open>a I = b J\<close> for some non-zero integers \<open>a\<close>, \<open>b\<close>.
\<close>
definition class_number :: "complex set \<Rightarrow> nat" where
  "class_number F =
     card ({I. ideal I (ring_of_ints F) \<and> I \<noteq> {0}} //
       {(I, J). ideal I (ring_of_ints F) \<and> I \<noteq> {0} \<and> ideal J (ring_of_ints F) \<and> J \<noteq> {0} \<and>
          (\<exists>a\<in>ring_ints F - {0}. \<exists>b\<in>ring_ints F - {0}. (\<lambda>x. a * x) ` I = (\<lambda>x. b * x) ` J)})"

section \<open>Complex-valued functions as a vector space\<close>

text \<open>
  Linear algebra over \<open>\<complex>\<close> for spaces of complex-valued functions with pointwise operations
  (Mathlib \<open>Submodule.span \<complex>\<close>, \<open>LinearIndependent \<complex>\<close> for a family indexed by \<open>Fin n\<close>,
  \<open>Module.finrank \<complex>\<close>, which is \<open>0\<close> in infinite dimension, and linearity of a map on a subspace).
\<close>
definition cfun_span :: "('a \<Rightarrow> complex) set \<Rightarrow> ('a \<Rightarrow> complex) set" where
  "cfun_span S = {\<lambda>x. \<Sum>i<n. c i * y i x | (n :: nat) c y. \<forall>i<n. y i \<in> S}"

definition cfun_independent :: "nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> complex) \<Rightarrow> bool" where
  "cfun_independent n y \<longleftrightarrow> (\<forall>c. (\<forall>x. (\<Sum>i<n. c i * y i x) = 0) \<longrightarrow> (\<forall>i<n. c i = 0))"

definition cfun_finrank :: "('a \<Rightarrow> complex) set \<Rightarrow> nat" where
  "cfun_finrank V =
     (if \<exists>n y. cfun_independent n y \<and> cfun_span (y ` {..<n}) = V
      then THE n. \<exists>y. cfun_independent n y \<and> cfun_span (y ` {..<n}) = V else 0)"

definition cfun_linear_on :: "('a \<Rightarrow> complex) set \<Rightarrow> (('a \<Rightarrow> complex) \<Rightarrow> ('b \<Rightarrow> complex)) \<Rightarrow> bool" where
  "cfun_linear_on V T \<longleftrightarrow>
     (\<forall>\<phi>\<in>V. \<forall>\<psi>\<in>V. T (\<lambda>x. \<phi> x + \<psi> x) = (\<lambda>x. T \<phi> x + T \<psi> x)) \<and>
     (\<forall>c. \<forall>\<phi>\<in>V. T (\<lambda>x. c * \<phi> x) = (\<lambda>x. c * T \<phi> x))"

end
