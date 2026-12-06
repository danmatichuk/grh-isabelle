(*  Prerequisites of the port of src/New/TwistedHecke (Lean) that live in Mathlib or in src/Lib
    (unported). Nothing here ports a file of New/TwistedHecke itself.

    ENCODING (see notes/New_TwistedHecke_part.md).
    - Rings are types of a type class: [CommRing R] is 'r::comm_ring_1, [Field K] is 'k::field,
      [CommRing W] [IsLocalRing W] is 'w::local_ring (class below), [CommRing O] [IsDomain O]
      [ValuationRing O] is 'o::valuation_ring (class below). The residue field of a local ring is
      the type 'w residue_field (a quotient type, of class field), with the map residue.
      Ring homomorphisms W \<rightarrow>+* R are functions satisfying is_ring_hom.
    - Fin k is the set {..<k} of naturals; ZMod N (N > 0) is {..<N} with arithmetic modulo N:
      s + 1 is (s + 1) mod N, s - t is zsub N s t, .val is the identity.
      Fintype type variables of the Lean source that carry no order or arithmetic (\<sigma>, X, E, H, I)
      are Isabelle type variables of class finite, with carrier UNIV.
    - Matrix m n R is a function 'i \<Rightarrow> 'j \<Rightarrow> 'a together with index carriers I, J; all operations
      (mat_mul, mat_vec, det_on, \<dots>) take the carrier they sum over as an argument. Elements of
      GL (GL_on I) vanish outside the carrier, so equality in GL is equality of functions.
      Vectors are functions on the index type; subspaces of Lean function spaces consist of
      functions that vanish outside the carrier (vec_on), so dimensions are the Lean finranks.
    - MvPolynomial \<sigma> R is (\<sigma> \<Rightarrow>\<^sub>0 nat) \<Rightarrow>\<^sub>0 R (HOL-Library.Poly_Mapping), with its ring structure.
      When \<sigma> is a carrier (not a full type), the polynomials of Lean are those in mpolys_on \<sigma>.
    - Monomials \<sigma> a is the set monomials S a of exponent vectors on S of degree a; families
      ZMod N \<rightarrow> Monomials (Fin k) n are the extensional functions in
      PiE {..<N} (\<lambda>_. monomials {..<k} n) (abbreviation fam_idx).
    - Subgroups of GL are subsets; G / H is the set left_cosets of left cosets g H (as in Mathlib),
      index and relIndex are cardinalities of such sets (0 if infinite, as for Nat.card).
    - volume on a function space S \<rightarrow> \<real> is Pi\<^sub>M S (\<lambda>_. lborel) on extensional functions. *)
theory Twisted_Hecke_Prereqs
  imports
    "HOL-Analysis.Analysis"
    "HOL-Library.Poly_Mapping"
    "HOL-Library.FuncSet"
    "HOL-Computational_Algebra.Computational_Algebra"
begin

section \<open>Rings\<close>

text \<open>Mathlib \<open>RingHom\<close> (\<open>W \<rightarrow>+* R\<close>), as a predicate on functions between type-class rings.\<close>
definition is_ring_hom :: "('a::comm_ring_1 \<Rightarrow> 'b::comm_ring_1) \<Rightarrow> bool" where
  "is_ring_hom f \<longleftrightarrow>
     f 0 = 0 \<and> f 1 = 1 \<and> (\<forall>x y. f (x + y) = f x + f y) \<and> (\<forall>x y. f (x * y) = f x * f y)"

text \<open>Mathlib \<open>CharP R p\<close>: a natural number is zero in \<open>R\<close> exactly when \<open>p\<close> divides it.\<close>
definition ring_char_p :: "'a::semiring_1 itself \<Rightarrow> nat \<Rightarrow> bool" where
  "ring_char_p _ p \<longleftrightarrow> (\<forall>n::nat. (of_nat n :: 'a) = 0 \<longleftrightarrow> p dvd n)"

text \<open>
  Mathlib \<open>IsLocalRing\<close> for commutative rings: the ring is nontrivial and \<open>a + b = 1\<close> implies that
  \<open>a\<close> or \<open>b\<close> is a unit (\<open>IsLocalRing.of_isUnit_or_isUnit_of_add_one\<close>; units are the divisors of 1).
  AFP checked: Grothendieck_Schemes has \<open>local_ring\<close> in carrier style only; not in the base session.
\<close>
class local_ring = comm_ring_1 +
  assumes local_ring_add: "a + b = 1 \<Longrightarrow> a dvd 1 \<or> b dvd 1"

text \<open>
  Mathlib \<open>IsLocalRing.ResidueField W\<close>: the quotient of \<open>W\<close> by its maximal ideal, the set of
  non-units. Two elements are identified when their difference is a non-unit.
\<close>
quotient_type (overloaded) 'a residue_field = "'a::local_ring" / "\<lambda>a b. \<not> (a - b) dvd 1"
proof (rule equivpI)
  show "reflp (\<lambda>a b::'a. \<not> (a - b) dvd 1)" by (simp add: reflp_def)
  show "symp (\<lambda>a b::'a. \<not> (a - b) dvd 1)"
  proof (rule sympI)
    fix a b :: 'a assume "\<not> (a - b) dvd 1"
    moreover have "b - a = - (a - b)" by simp
    ultimately show "\<not> (b - a) dvd 1" by (metis minus_dvd_iff)
  qed
  show "transp (\<lambda>a b::'a. \<not> (a - b) dvd 1)"
  proof (rule transpI)
    fix a b c :: 'a assume ab: "\<not> (a - b) dvd 1" and bc: "\<not> (b - c) dvd 1"
    show "\<not> (a - c) dvd 1"
    proof
      assume "(a - c) dvd 1"
      then obtain u where u: "1 = (a - c) * u" by (elim dvdE)
      then have "(a - b) * u + (b - c) * u = 1" by (simp add: algebra_simps)
      then have "(a - b) * u dvd 1 \<or> (b - c) * u dvd 1" by (rule local_ring_add)
      then show False using ab bc by (auto dest: dvd_mult_left)
    qed
  qed
qed

text \<open>The field structure of the residue field (Mathlib instance \<open>IsLocalRing.ResidueField.field\<close>).
  The well-definedness proofs are sorried like all proofs of this port.\<close>
instantiation residue_field :: (local_ring) field
begin
lift_definition zero_residue_field :: "'a residue_field" is 0 .
lift_definition one_residue_field :: "'a residue_field" is 1 .
lift_definition plus_residue_field :: "'a residue_field \<Rightarrow> 'a residue_field \<Rightarrow> 'a residue_field"
  is "(+)" sorry
lift_definition times_residue_field :: "'a residue_field \<Rightarrow> 'a residue_field \<Rightarrow> 'a residue_field"
  is "(*)" sorry
lift_definition uminus_residue_field :: "'a residue_field \<Rightarrow> 'a residue_field" is uminus sorry
lift_definition minus_residue_field :: "'a residue_field \<Rightarrow> 'a residue_field \<Rightarrow> 'a residue_field"
  is "(-)" sorry
definition inverse_residue_field :: "'a residue_field \<Rightarrow> 'a residue_field" where
  "inverse_residue_field x = (if x = 0 then 0 else (THE y. x * y = 1))"
definition divide_residue_field :: "'a residue_field \<Rightarrow> 'a residue_field \<Rightarrow> 'a residue_field" where
  "divide_residue_field x y = x * inverse y"
instance sorry
end

text \<open>Mathlib \<open>IsLocalRing.residue W\<close>: the quotient map to the residue field.\<close>
definition residue :: "'a::local_ring \<Rightarrow> 'a residue_field" where
  "residue = abs_residue_field"

text \<open>
  Mathlib \<open>[CommRing O] [IsDomain O] [ValuationRing O]\<close>: a domain in which, of any two elements,
  one divides the other. Such a ring is local (Mathlib instance \<open>ValuationRing.isLocalRing\<close>).
  AFP checked: the entry Valuation treats valuations on fields in carrier style; no type class.
\<close>
class valuation_ring = idom +
  assumes dvd_total: "a dvd b \<or> b dvd a"
begin
subclass local_ring
proof
  fix a b :: 'a assume "a + b = 1"
  then show "a dvd 1 \<or> b dvd 1" using dvd_total[of a b] by (metis dvd_add dvd_refl)
qed
end

text \<open>Subtraction in \<open>ZMod N\<close> on representatives below \<open>N\<close> (\<open>N > 0\<close>).\<close>
definition zsub :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "zsub N s t = (s + (N - t mod N)) mod N"

text \<open>Mathlib \<open>AddSubgroup\<close>, as a predicate on sets.\<close>
definition add_subgroup :: "'a::ab_group_add set \<Rightarrow> bool" where
  "add_subgroup A \<longleftrightarrow> 0 \<in> A \<and> (\<forall>x\<in>A. \<forall>y\<in>A. x + y \<in> A) \<and> (\<forall>x\<in>A. - x \<in> A)"

section \<open>Exponent vectors (Mathlib \<open>Finsupp\<close>)\<close>

text \<open>Mathlib \<open>Finsupp.degree\<close>: the sum of the exponents.\<close>
definition fs_degree :: "('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> nat" where
  "fs_degree \<alpha> = (\<Sum>v\<in>Poly_Mapping.keys \<alpha>. Poly_Mapping.lookup \<alpha> v)"

text \<open>Mathlib \<open>Finsupp.weight c \<alpha> = \<Sum> \<alpha>(v) \<bullet> c(v)\<close>.\<close>
definition fs_weight :: "('v \<Rightarrow> 'm::comm_semiring_1) \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> 'm" where
  "fs_weight c \<alpha> = (\<Sum>v\<in>Poly_Mapping.keys \<alpha>. of_nat (Poly_Mapping.lookup \<alpha> v) * c v)"

text \<open>Mathlib \<open>Finsupp.multinomial\<close>: \<open>(\<Sum> \<alpha>(v))! / \<Prod> \<alpha>(v)!\<close>.\<close>
definition fs_multinomial :: "('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> nat" where
  "fs_multinomial \<alpha> = fact (fs_degree \<alpha>) div (\<Prod>v\<in>Poly_Mapping.keys \<alpha>. fact (Poly_Mapping.lookup \<alpha> v))"

text \<open>Mathlib \<open>Finsupp.curry\<close>: for \<open>\<nu>\<close> on pairs, \<open>\<nu>.curry j\<close> is \<open>x \<mapsto> \<nu> (j, x)\<close>.\<close>
definition fs_curry :: "('u \<times> 'v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> 'u \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat)" where
  "fs_curry \<nu> j = Abs_poly_mapping (\<lambda>x. Poly_Mapping.lookup \<nu> (j, x))"

text \<open>Lean \<open>Monomials \<sigma> a\<close> (Lib/General/Algebra/ZerosCostDegree.lean, l.220): the exponent
  vectors on \<open>\<sigma>\<close> of degree \<open>a\<close>; here \<open>\<sigma>\<close> is the carrier \<open>S\<close>.\<close>
definition monomials :: "'v set \<Rightarrow> nat \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat) set" where
  "monomials S a = {\<alpha>. Poly_Mapping.keys \<alpha> \<subseteq> S \<and> fs_degree \<alpha> = a}"

text \<open>Families \<open>ZMod N \<rightarrow> Monomials (Fin k) n\<close>: extensional functions on \<open>{..<N}\<close>.\<close>
abbreviation fam_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> (nat \<Rightarrow>\<^sub>0 nat)) set" where
  "fam_idx N k n \<equiv> PiE {..<N} (\<lambda>_. monomials {..<k} n)"

text \<open>Lean \<open>exponentOf\<close> (ZerosCostDegree.lean, l.256): for a family \<open>\<beta>\<close> of exponent vectors indexed
  by \<open>s \<in> S\<close>, the single exponent vector on variables \<open>(b, s)\<close> taking the value \<open>\<beta>\<^sub>s(b)\<close>.\<close>
definition exponent_of :: "'s set \<Rightarrow> ('s \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat)) \<Rightarrow> ('v \<times> 's \<Rightarrow>\<^sub>0 nat)" where
  "exponent_of S \<beta> = Abs_poly_mapping (\<lambda>x. if snd x \<in> S then Poly_Mapping.lookup (\<beta> (snd x)) (fst x) else 0)"

section \<open>Multivariate polynomials (Mathlib \<open>MvPolynomial\<close>)\<close>

text \<open>
  \<open>MvPolynomial \<sigma> R\<close> is \<open>(\<sigma> \<Rightarrow>\<^sub>0 nat) \<Rightarrow>\<^sub>0 R\<close>, a commutative ring by HOL-Library.Poly_Mapping.
  AFP checked: Polynomials.MPoly_Type wraps the same type for variables in \<open>nat\<close> only and is not in
  the base session; HOL-Library suffices.
\<close>
type_synonym ('v, 'a) mvpoly = "('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow>\<^sub>0 'a"

text \<open>\<open>MvPolynomial.C\<close>, \<open>MvPolynomial.X\<close>, \<open>MvPolynomial.monomial\<close>, \<open>MvPolynomial.coeff\<close>.\<close>
definition mp_C :: "'a::zero \<Rightarrow> ('v, 'a) mvpoly" where
  "mp_C c = Poly_Mapping.single 0 c"
definition mp_X :: "'v \<Rightarrow> ('v, 'a::{zero,one}) mvpoly" where
  "mp_X v = Poly_Mapping.single (Poly_Mapping.single v 1) 1"
definition mp_monomial :: "('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> 'a::zero \<Rightarrow> ('v, 'a) mvpoly" where
  "mp_monomial \<alpha> c = Poly_Mapping.single \<alpha> c"
definition mp_coeff :: "('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> ('v, 'a::zero) mvpoly \<Rightarrow> 'a" where
  "mp_coeff \<alpha> f = Poly_Mapping.lookup f \<alpha>"

text \<open>The variables occurring in a polynomial, and the polynomials in the variables of a carrier
  \<open>V\<close> (Lean's \<open>MvPolynomial V R\<close> when \<open>V\<close> is not a full type).\<close>
definition mp_vars :: "('v, 'a::zero) mvpoly \<Rightarrow> 'v set" where
  "mp_vars f = (\<Union>\<alpha>\<in>Poly_Mapping.keys f. Poly_Mapping.keys (\<alpha> :: 'v \<Rightarrow>\<^sub>0 nat))"
definition mpolys_on :: "'v set \<Rightarrow> ('v, 'a::zero) mvpoly set" where
  "mpolys_on V = {f. mp_vars f \<subseteq> V}"

text \<open>\<open>MvPolynomial.eval b f\<close>.\<close>
definition mp_eval :: "('v \<Rightarrow> 'a::comm_semiring_1) \<Rightarrow> ('v, 'a) mvpoly \<Rightarrow> 'a" where
  "mp_eval b f = (\<Sum>\<alpha>\<in>Poly_Mapping.keys f. Poly_Mapping.lookup f \<alpha> * (\<Prod>v\<in>Poly_Mapping.keys \<alpha>. b v ^ Poly_Mapping.lookup \<alpha> v))"

text \<open>\<open>MvPolynomial.aeval h\<close> / \<open>bind\<^sub>1 h\<close>: substitute the polynomial \<open>h v\<close> for the variable \<open>v\<close>.\<close>
definition mp_subst ::
  "('v \<Rightarrow> ('u, 'a::comm_semiring_1) mvpoly) \<Rightarrow> ('v, 'a) mvpoly \<Rightarrow> ('u, 'a) mvpoly" where
  "mp_subst h f = (\<Sum>\<alpha>\<in>Poly_Mapping.keys f. mp_C (Poly_Mapping.lookup f \<alpha>) * (\<Prod>v\<in>Poly_Mapping.keys \<alpha>. h v ^ Poly_Mapping.lookup \<alpha> v))"

text \<open>\<open>MvPolynomial.rename g\<close>.\<close>
definition mp_rename :: "('v \<Rightarrow> 'u) \<Rightarrow> ('v, 'a::comm_semiring_1) mvpoly \<Rightarrow> ('u, 'a) mvpoly" where
  "mp_rename g = mp_subst (\<lambda>v. mp_X (g v))"

text \<open>\<open>MvPolynomial.IsHomogeneous f e\<close>.\<close>
definition mp_homogeneous :: "('v, 'a::zero) mvpoly \<Rightarrow> nat \<Rightarrow> bool" where
  "mp_homogeneous f e \<longleftrightarrow> (\<forall>\<alpha>\<in>Poly_Mapping.keys f. fs_degree \<alpha> = e)"

text \<open>Linear forms (\<open>Module.Dual R (MvPolynomial V R)\<close>) on the polynomials in the variables of \<open>V\<close>.\<close>
definition mp_linear_on :: "'v set \<Rightarrow> (('v, 'a::comm_semiring_1) mvpoly \<Rightarrow> 'a) \<Rightarrow> bool" where
  "mp_linear_on V l \<longleftrightarrow>
     (\<forall>f\<in>mpolys_on V. \<forall>g\<in>mpolys_on V. l (f + g) = l f + l g) \<and>
     (\<forall>c. \<forall>f\<in>mpolys_on V. l (mp_C c * f) = c * l f)"

text \<open>Lean \<open>linSubst z\<close> (ZerosCostDegree.lean, l.207): for an \<open>m \<times> \<sigma>\<close> matrix \<open>z\<close> over \<open>R\<close>, the
  \<open>R\<close>-algebra map from polynomials in variables indexed by \<open>\<sigma>\<close> to those indexed by \<open>m\<close> sending
  \<open>X\<^sub>b\<close> to \<open>\<Sum>\<^sub>t z\<^sub>t\<^sub>b X\<^sub>t\<close>. The argument \<open>M\<close> is the carrier of \<open>m\<close>.\<close>
definition lin_subst ::
  "'m set \<Rightarrow> ('m \<Rightarrow> 'v \<Rightarrow> 'a::comm_semiring_1) \<Rightarrow> ('v, 'a) mvpoly \<Rightarrow> ('m, 'a) mvpoly" where
  "lin_subst M z = mp_subst (\<lambda>b. \<Sum>t\<in>M. mp_C (z t b) * mp_X t)"

text \<open>Lean \<open>polyOfCoeffs F\<close> (ZerosCostDegree.lean, l.261): for a coefficient function \<open>F\<close> on families
  \<open>\<beta>\<close> of exponents (in \<open>PiE S (\<lambda>_. I)\<close>), the polynomial \<open>\<Sum>\<^sub>\<beta> F(\<beta>) x^\<beta>\<close> in the variables \<open>(b,s)\<close>.\<close>
definition poly_of_coeffs ::
  "'s set \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat) set \<Rightarrow> (('s \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat)) \<Rightarrow> 'a::comm_semiring_1) \<Rightarrow> ('v \<times> 's, 'a) mvpoly" where
  "poly_of_coeffs S I F = (\<Sum>\<beta>\<in>PiE S (\<lambda>_. I). mp_monomial (exponent_of S \<beta>) (F \<beta>))"

section \<open>Matrices and vectors on index carriers (Mathlib \<open>Matrix\<close>)\<close>

text \<open>Functions vanishing outside the carrier.\<close>
definition mat_on :: "'i set \<Rightarrow> 'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a::zero) set" where
  "mat_on I J = {A. \<forall>i j. i \<notin> I \<or> j \<notin> J \<longrightarrow> A i j = 0}"
definition vec_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a::zero) set" where
  "vec_on I = {F. \<forall>i. i \<notin> I \<longrightarrow> F i = 0}"

text \<open>The identity matrix, \<open>Matrix.diagonal\<close>, product, \<open>mulVec\<close> (\<open>*\<^sub>v\<close>), \<open>dotProduct\<close> (\<open>\<bullet>\<^sub>v\<close>),
  transpose, \<open>Matrix.map\<close>, each with the carrier summed over.\<close>
definition one_mat :: "'i set \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a::{zero,one}" where
  "one_mat I = (\<lambda>i j. if i = j \<and> i \<in> I then 1 else 0)"
definition diag_mat :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a::zero) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "diag_mat I d = (\<lambda>i j. if i = j \<and> i \<in> I then d i else 0)"
definition mat_mul :: "'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a::semiring_0) \<Rightarrow> ('j \<Rightarrow> 'l \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'l \<Rightarrow> 'a" where
  "mat_mul J A B = (\<lambda>i l. \<Sum>j\<in>J. A i j * B j l)"
definition mat_vec :: "'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a::semiring_0) \<Rightarrow> ('j \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'a" where
  "mat_vec J A v = (\<lambda>i. \<Sum>j\<in>J. A i j * v j)"
definition dot_on :: "'j set \<Rightarrow> ('j \<Rightarrow> 'a::semiring_0) \<Rightarrow> ('j \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "dot_on J u v = (\<Sum>j\<in>J. u j * v j)"
definition transpose_mat :: "('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> 'j \<Rightarrow> 'i \<Rightarrow> 'a" where
  "transpose_mat A = (\<lambda>i j. A j i)"
definition map_mat :: "('a \<Rightarrow> 'b) \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'j \<Rightarrow> 'b" where
  "map_mat f A = (\<lambda>i j. f (A i j))"

text \<open>\<open>Matrix.det\<close> (Leibniz formula over the permutations of the carrier) and \<open>Matrix.adjugate\<close>
  (entry \<open>(i, j)\<close>: the determinant of \<open>A\<close> with row \<open>j\<close> replaced by the \<open>i\<close>-th unit vector).
  HOL-Analysis.Determinants has \<open>det\<close> only for the type \<open>'a^'n^'n\<close>; AFP Jordan_Normal_Form is not in
  the base session.\<close>
definition det_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'a" where
  "det_on I A = (\<Sum>p | p permutes I. of_int (sign p) * (\<Prod>i\<in>I. A i (p i)))"
definition adjugate_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "adjugate_on I A = (\<lambda>i j. if i \<in> I \<and> j \<in> I
     then det_on I (\<lambda>r c. if r = j then (if c = i then 1 else 0) else A r c) else 0)"

text \<open>The product \<open>\<psi> (m-1) * \<cdots> * \<psi> 0\<close> of the first \<open>m\<close> matrices of a sequence
  (Lean \<open>((List.range m).map \<psi>).reverse.prod\<close>).\<close>
primrec mat_prod_rev :: "'i set \<Rightarrow> (nat \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a::semiring_1) \<Rightarrow> nat \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "mat_prod_rev I \<psi> 0 = one_mat I"
| "mat_prod_rev I \<psi> (Suc m) = mat_mul I (\<psi> m) (mat_prod_rev I \<psi> m)"

text \<open>\<open>Matrix.blockDiagonal M\<close>, indices \<open>(i, s)\<close>: the entry at \<open>(i,s), (j,s')\<close> is \<open>M s i j\<close> if
  \<open>s = s'\<close> and 0 otherwise.\<close>
definition block_diag :: "('s \<Rightarrow> 'i \<Rightarrow> 'j \<Rightarrow> 'a::zero) \<Rightarrow> 'i \<times> 's \<Rightarrow> 'j \<times> 's \<Rightarrow> 'a" where
  "block_diag M = (\<lambda>x y. if snd x = snd y then M (snd x) (fst x) (fst y) else 0)"

text \<open>Lean \<open>symPowMatrix a A\<close> (ZerosCostDegree.lean, l.249): the \<open>a\<close>-th symmetric power, the matrix
  in the monomial basis of \<open>linSubst A\<close> on forms of degree \<open>a\<close>: the entry at \<open>(\<beta>, \<alpha>)\<close> is the
  coefficient of \<open>x^\<beta>\<close> in \<open>linSubst A (x^\<alpha>)\<close>.\<close>
definition sym_pow_matrix ::
  "'v set \<Rightarrow> nat \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> 'a::comm_semiring_1) \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> ('v \<Rightarrow>\<^sub>0 nat) \<Rightarrow> 'a" where
  "sym_pow_matrix S a A = (\<lambda>\<beta> \<alpha>. if \<beta> \<in> monomials S a \<and> \<alpha> \<in> monomials S a
     then mp_coeff \<beta> (lin_subst S A (mp_monomial \<alpha> 1)) else 0)"

text \<open>Lean \<open>kroneckerPi A\<close> (Lib/General/LinearAlgebra/ExtendColumns.lean, l.27): the Kronecker
  product of a finite family of matrices \<open>A s\<close>, \<open>s \<in> S\<close>, all with index carrier \<open>I\<close>: the entry at
  \<open>(\<beta>, \<alpha>)\<close> is the product over \<open>s\<close> of the entries of \<open>A s\<close> at \<open>(\<beta> s, \<alpha> s)\<close>.\<close>
definition kronecker_pi ::
  "'s set \<Rightarrow> 'i set \<Rightarrow> ('s \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a::comm_semiring_1) \<Rightarrow> ('s \<Rightarrow> 'i) \<Rightarrow> ('s \<Rightarrow> 'i) \<Rightarrow> 'a" where
  "kronecker_pi S I A = (\<lambda>\<beta> \<alpha>. if \<beta> \<in> PiE S (\<lambda>_. I) \<and> \<alpha> \<in> PiE S (\<lambda>_. I)
     then (\<Prod>s\<in>S. A s (\<beta> s) (\<alpha> s)) else 0)"

section \<open>General linear groups and their subgroups\<close>

text \<open>Mathlib \<open>GL n R\<close> (\<open>Matrix.GeneralLinearGroup\<close>): matrices on the carrier with a two-sided
  inverse on the carrier; \<open>inv_GL\<close> is that inverse (\<open>g\<inverse>\<^sup>1\<close>).\<close>
definition GL_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) set" where
  "GL_on I = {g \<in> mat_on I I. \<exists>h\<in>mat_on I I. mat_mul I g h = one_mat I \<and> mat_mul I h g = one_mat I}"
definition inv_GL :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "inv_GL I g = (THE h. h \<in> mat_on I I \<and> mat_mul I g h = one_mat I \<and> mat_mul I h g = one_mat I)"

text \<open>Lean \<open>transposeGL g\<close> (Lib/General/Groups/ValuationPair.lean, l.136): the transpose of \<open>g\<close>, as
  an element of \<open>GL\<close>.\<close>
abbreviation transpose_GL :: "('i \<Rightarrow> 'i \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "transpose_GL g \<equiv> transpose_mat g"

text \<open>Left cosets \<open>g H\<close> (Mathlib \<open>G / H\<close>, \<open>QuotientGroup.mk g\<close>), \<open>Subgroup.index\<close> and
  \<open>Subgroup.relIndex\<close> (\<open>H.relIndex K\<close> is the index of \<open>H \<inter> K\<close> in \<open>K\<close>); 0 if infinite.\<close>
definition left_coset :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::semiring_0) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) set" where
  "left_coset I g H = mat_mul I g ` H"
definition left_cosets :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::semiring_0) set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) set set" where
  "left_cosets I G H = (\<lambda>g. left_coset I g H) ` G"
definition group_index :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::semiring_0) set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) set \<Rightarrow> nat" where
  "group_index I G H = card (left_cosets I G H)"
definition rel_index :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::semiring_0) set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) set \<Rightarrow> nat" where
  "rel_index I H K = group_index I K (H \<inter> K)"

text \<open>Lean \<open>parabolic lev\<close> (ExtendColumns.lean, l.102): the subgroup of \<open>GL\<close> of matrices that are
  block upper triangular for the level function \<open>lev\<close> (Mathlib \<open>BlockTriangular\<close>: the entry
  \<open>(i, j)\<close> vanishes when \<open>lev j < lev i\<close>). \<open>parabolic_dual_on I lev\<close> is
  \<open>parabolic (OrderDual.toDual \<circ> lev)\<close>: the entry \<open>(i, j)\<close> vanishes when \<open>lev i < lev j\<close>.\<close>
definition parabolic_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'b::ord) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) set" where
  "parabolic_on I lev = {g \<in> GL_on I. \<forall>i\<in>I. \<forall>j\<in>I. lev j < lev i \<longrightarrow> g i j = 0}"
definition parabolic_dual_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'b::ord) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) set" where
  "parabolic_dual_on I lev = {g \<in> GL_on I. \<forall>i\<in>I. \<forall>j\<in>I. lev i < lev j \<longrightarrow> g i j = 0}"

text \<open>Lean \<open>levi W \<tau>\<close> (ExtendColumns.lean, l.175): the Levi subgroup of a labelling \<open>\<tau>\<close> of the
  indices: matrices in \<open>GL\<^sub>k(W)\<close> whose \<open>(i,j)\<close> entry vanishes whenever \<open>\<tau>(i) \<noteq> \<tau>(j)\<close>.\<close>
definition levi :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1) set" where
  "levi k \<tau> = {g \<in> GL_on {..<k}. \<forall>i<k. \<forall>j<k. \<tau> i \<noteq> \<tau> j \<longrightarrow> g i j = 0}"

text \<open>Lean \<open>parahoric W \<tau>\<close> (ExtendColumns.lean, l.180): the parahoric subgroup of a labelling \<open>\<tau>\<close>:
  matrices in \<open>GL\<^sub>k(W)\<close>, \<open>W\<close> local, whose \<open>(i,j)\<close> entry lies in the maximal ideal (is a non-unit)
  whenever \<open>\<tau>(i) < \<tau>(j)\<close>. (In Lean: the preimage under reduction to the residue field of
  \<open>parabolic (OrderDual.toDual \<circ> \<tau>)\<close>; unfolded here.)\<close>
definition parahoric :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a::local_ring) set" where
  "parahoric k \<tau> = {g \<in> GL_on {..<k}. \<forall>i<k. \<forall>j<k. \<tau> i < \<tau> j \<longrightarrow> \<not> g i j dvd 1}"

section \<open>Subspaces of function spaces, dimensions\<close>

text \<open>Mathlib \<open>Submodule R (I \<rightarrow> R)\<close> on a carrier \<open>I\<close>.\<close>
definition submodule_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a::comm_ring_1) set \<Rightarrow> bool" where
  "submodule_on I p \<longleftrightarrow> p \<subseteq> vec_on I \<and> (\<lambda>_. 0) \<in> p \<and> (\<forall>F\<in>p. \<forall>G\<in>p. (\<lambda>i. F i + G i) \<in> p) \<and>
     (\<forall>c. \<forall>F\<in>p. (\<lambda>i. c * F i) \<in> p)"

text \<open>Mathlib \<open>Module.finrank K V\<close> for a subspace \<open>V\<close> of a space of functions into the field \<open>K\<close>
  (pointwise operations): the cardinality of a finite basis, 0 if there is none. Written out
  (rather than with \<open>vector_space.dim\<close>) because function types carry no \<open>ab_group_add\<close> instance in
  the base session.\<close>
definition fun_basis :: "('i \<Rightarrow> 'a::field) set \<Rightarrow> ('i \<Rightarrow> 'a) set \<Rightarrow> bool" where
  "fun_basis B V \<longleftrightarrow> finite B \<and> B \<subseteq> V \<and>
     (\<forall>c. (\<forall>i. (\<Sum>b\<in>B. c b * b i) = 0) \<longrightarrow> (\<forall>b\<in>B. c b = 0)) \<and>
     (\<forall>F\<in>V. \<exists>c. \<forall>i. F i = (\<Sum>b\<in>B. c b * b i))"
definition fun_dim :: "('i \<Rightarrow> 'a::field) set \<Rightarrow> nat" where
  "fun_dim V = (if \<exists>B. fun_basis B V then card (SOME B. fun_basis B V) else 0)"

text \<open>The space \<open>X \<rightarrow> V\<close> of families in a subspace \<open>V\<close> of functions on \<open>I\<close>, as functions on pairs.\<close>
definition fam_space :: "('i \<Rightarrow> 'a) set \<Rightarrow> ('x \<times> 'i \<Rightarrow> 'a) set" where
  "fam_space V = {\<Phi>. \<forall>x. (\<lambda>i. \<Phi> (x, i)) \<in> V}"

section \<open>Lebesgue measure on function spaces\<close>

text \<open>Mathlib \<open>volume\<close> on \<open>S \<rightarrow> \<real>\<close> for a carrier \<open>S\<close>: the product of Lebesgue measures, on the
  extensional functions \<open>PiE S UNIV\<close>.\<close>
definition pi_lborel :: "'i set \<Rightarrow> ('i \<Rightarrow> real) measure" where
  "pi_lborel S = Pi\<^sub>M S (\<lambda>_. lborel)"

section \<open>Index of submodules\<close>

text \<open>\<open>Matrix.det\<close> on \<open>Fin n\<close>.\<close>
abbreviation det_fin :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'a" where
  "det_fin n \<equiv> det_on {..<n}"

text \<open>Lean \<open>IndexDvd M N z\<close> (New/Core/ModuleIndex.lean, l.20), for a module given by its scaling
  \<open>smul\<close>: every finite family \<open>(\<Phi>\<^sub>k)\<close> in \<open>M\<close> admits a square matrix \<open>m\<close> over \<open>O\<close> with \<open>det m\<close>
  dividing \<open>z\<close> and all combinations \<open>\<Sum>\<^sub>k m\<^sub>i\<^sub>k \<Phi>\<^sub>k\<close> in \<open>N\<close>.\<close>
(* DUPLICATE-OF: New/Core/ModuleIndex.lean (omodule.index_dvd in New/Core/Module_Index.thy) *)
definition index_dvd ::
  "('a::comm_ring_1 \<Rightarrow> 'b::ab_group_add \<Rightarrow> 'b) \<Rightarrow> 'b set \<Rightarrow> 'b set \<Rightarrow> 'a \<Rightarrow> bool" where
  "index_dvd smul M N z \<longleftrightarrow>
     (\<forall>n (\<Phi> :: nat \<Rightarrow> 'b). (\<forall>k<n. \<Phi> k \<in> M) \<longrightarrow>
        (\<exists>m. det_fin n m dvd z \<and> (\<forall>i<n. (\<Sum>k<n. smul (m i k) (\<Phi> k)) \<in> N)))"

text \<open>Lean \<open>HasType p M n y c\<close> (New/Core/ModuleIndex.lean, l.55): the endomorphism \<open>y\<close> preserves
  the submodule \<open>M\<close>, and the index of \<open>y M + p^n M\<close> in \<open>M\<close> divides \<open>p^l\<close>, in the sense of
  \<open>IndexDvd\<close>, for some natural \<open>l \<le> c\<close>.\<close>
(* DUPLICATE-OF: New/Core/ModuleIndex.lean (omodule.has_type in New/Core/Module_Index.thy) *)
definition has_type ::
  "('a::comm_ring_1 \<Rightarrow> 'b::ab_group_add \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b set \<Rightarrow> nat \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> real \<Rightarrow> bool" where
  "has_type smul p M n y c \<longleftrightarrow>
     y ` M \<subseteq> M \<and>
     (\<exists>l :: nat. real l \<le> c \<and>
        index_dvd smul M {y u + smul (p ^ n) v | u v. u \<in> M \<and> v \<in> M} (p ^ l))"

end
