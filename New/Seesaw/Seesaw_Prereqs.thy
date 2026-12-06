(*  Core placeholders and elementary encodings shared by the theories of New/Seesaw.
    Nothing here ports a file of New/Seesaw itself: the notions below belong to src/Lib (unported)
    or to Lean files owned by other components (marked DUPLICATE-OF).

    Encoding conventions (the same as in New/Exchange/Exchange_Prereqs.thy, so that a later pass can
    merge the two; see notes/New_Seesaw_TwistedHecke.md):
    - Lean index types (\<open>[Fintype n]\<close>) are finite SUBSETS of the universal type \<open>index\<close>. Lean
      \<open>Fin n\<close>, \<open>Unit\<close>, \<open>\<alpha> \<oplus> \<beta>\<close>, \<open>\<alpha> \<times> \<beta>\<close> are \<open>fin_index n\<close>, \<open>unit_index\<close>, \<open>sum_index A B\<close>,
      \<open>prod_index A B\<close>. A statement for all finite index types becomes a statement for all finite
      index sets (assumption \<open>finite I\<close>).
    - Lean types that depend on the CM field \<open>E\<close>, on an index type or on signs are ERASED to one
      HOL type each (\<open>fin_place\<close>, \<open>fin_adele\<close>, \<open>aut_char\<close>, \<open>herm_space\<close>, \<open>gfin\<close>, \<dots>). The field
      \<open>E\<close> of a generic Lean statement (\<open>{E} [Field E] [CMType E]\<close>) is then implicit in the objects
      of the statement. Typing side conditions that Lean gets from dependent types are stated
      with explicit predicates where a constant exists for them (index set and signs of a space,
      \<dots>), and are otherwise lost.
    - Lean instance arguments with data (\<open>[WeilData E]\<close>, \<open>[StablyUnram E]\<close>) are predicates on the
      erased field object \<open>cm_field\<close>; their fields are constants taking the field object.
    - Erased rings (\<open>fin_adele\<close>, \<dots>) get the SYNTACTIC classes only (\<open>zero\<close>, \<open>one\<close>, \<open>plus\<close>, \<open>times\<close>,
      \<dots>), so that statements can be written with the usual notation; no ring law is asserted.
      Matrix operations over such rings are therefore placeholders as well (\<open>mmul\<close>, \<open>mdet\<close>, \<dots>).
    - A matrix \<open>Matrix m n R\<close> is a function \<open>index \<Rightarrow> index \<Rightarrow> 'r\<close>; a vector is \<open>index \<Rightarrow> 'r\<close>.
    - Placeholders that depend on the admissible data \<open>D\<close> take the tuple \<open>\<DD>\<close> of all fields of
      \<open>D\<close> as their first argument.
    - Infinite places of \<open>E\<close> are natural numbers (for the field of the data: the classes modulo
      \<open>N\<^sub>1\<close> of Admissible_Data). *)
theory Seesaw_Prereqs
  imports "../Data/Admissible_Data"
begin

section \<open>Elementary encodings\<close>

text \<open>
  The universal index type. (* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy *)
\<close>
datatype index = IFin nat | IUnit | IInl index | IInr index | IPair index index

definition fin_index :: "nat \<Rightarrow> index set" where "fin_index n = IFin ` {..<n}"
definition unit_index :: "index set" where "unit_index = {IUnit}"
definition sum_index :: "index set \<Rightarrow> index set \<Rightarrow> index set" where
  "sum_index A B = IInl ` A \<union> IInr ` B"
definition prod_index :: "index set \<Rightarrow> index set \<Rightarrow> index set" where
  "prod_index A B = (\<lambda>(a, b). IPair a b) ` (A \<times> B)"

text \<open>Lean \<open>Sum.elim f g\<close> on the universal index type (value \<open>undefined\<close> off sums).\<close>
definition sum_elim :: "(index \<Rightarrow> 'a) \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> 'a" where
  "sum_elim f g x = (case x of IInl a \<Rightarrow> f a | IInr b \<Rightarrow> g b | _ \<Rightarrow> undefined)"

text \<open>Signs \<open>n \<rightarrow> \<int>\<^sup>\<times>\<close> are integer functions with values \<open>\<plusminus>1\<close>.\<close>
type_synonym signs = "index \<Rightarrow> int"

text \<open>Lean \<open>negCount s\<close>: the number of indices of sign \<open>-1\<close> (on the index set \<open>A\<close>).\<close>
definition neg_count :: "index set \<Rightarrow> signs \<Rightarrow> nat" where
  "neg_count A s = card {x \<in> A. s x = -1}"

text \<open>Ring endomorphisms of \<open>\<complex>\<close> (Lean \<open>\<complex> \<rightarrow>+* \<complex>\<close>) and ring automorphisms (\<open>\<complex> \<simeq>+* \<complex>\<close>).\<close>
definition complex_ring_hom :: "(complex \<Rightarrow> complex) \<Rightarrow> bool" where
  "complex_ring_hom \<sigma> \<longleftrightarrow> \<sigma> 1 = 1 \<and> (\<forall>x y. \<sigma> (x + y) = \<sigma> x + \<sigma> y) \<and> (\<forall>x y. \<sigma> (x * y) = \<sigma> x * \<sigma> y)"
definition complex_ring_aut :: "(complex \<Rightarrow> complex) \<Rightarrow> bool" where
  "complex_ring_aut \<sigma> \<longleftrightarrow> complex_ring_hom \<sigma> \<and> bij \<sigma>"

text \<open>Mathlib \<open>IsOfFinOrder \<zeta>\<close> for a complex number: a root of unity.\<close>
definition is_of_fin_order :: "complex \<Rightarrow> bool" where
  "is_of_fin_order \<zeta> \<longleftrightarrow> (\<exists>n>0. \<zeta> ^ n = 1)"

text \<open>
  The tuple of all fields of the admissible data (Lean \<open>D : Data P\<close> together with \<open>P\<close>).
  (* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy *)
\<close>
type_synonym data =
  "nat \<times> nat \<times> real \<times> real \<times> real \<times> nat \<times> nat \<times> nat \<times> nat set \<times> (nat \<Rightarrow> nat) \<times> complex"

definition (in grh_data) \<DD> :: data where
  "\<DD> = (N\<^sub>0, d, logX, logB, logX\<^sub>1, s, m, r, thick, g, piG)"

section \<open>Placeholders\<close>

subsection \<open>The CM field\<close>

text \<open>
  A CM number field with a CM type (Lean \<open>{E} [Field E] [CMType E]\<close>,
  Lib/Adelic/Adeles/CoprimeValuation.lean), as an object. The erased types below do not mention
  it; it is an explicit argument only where a notion depends on nothing else.
  AFP checked: none (HOL-Algebra \<open>Finite_Extensions\<close> has finite field extensions in carrier
  style, but no number fields, places or CM types).
\<close>
typedecl cm_field

text \<open>The field \<open>E = D.E = K(\<zeta>)\<close> of the data, \<open>\<zeta>\<close> of order \<open>N\<^sub>1\<close> (Lean \<open>Parameters.E\<close>, \<open>Data.E\<close>).
  (* DUPLICATE-OF: New/Data/Different.lean *)\<close>
consts data_field :: "data \<Rightarrow> cm_field"

text \<open>Lean class \<open>StablyUnram E\<close> (Lib/General/NumberTheory): \<open>E\<close> is stably unramified.\<close>
consts stably_unram :: "cm_field \<Rightarrow> bool"

text \<open>
  Lean class \<open>WeilData E\<close> (Lib/General/NumberTheory/UpsilonValues.lean), which extends
  \<open>StablyUnram E\<close> and \<open>SplittingChar E\<close>: \<open>\<j> = -\<j>\<^bold>\<bar>\<close> in \<open>E\<close> with \<open>Im \<tau>\<j> > 0\<close>, a finite idele \<open>\<alpha>\<close> and a
  splitting character \<open>\<upsilon>\<close>. The predicate says that such data are fixed on \<open>E\<close> (in Lean: an
  instance); the data are the constants \<open>weil_alpha\<close>, \<open>upsilon_U1\<close>, \<dots> below.
\<close>
consts weil_data :: "cm_field \<Rightarrow> bool"

subsection \<open>Finite places and residue characters\<close>

text \<open>Lean \<open>FinPlace E = HeightOneSpectrum (\<O> E)\<close>: finite places (nonzero primes of \<open>\<O>\<^sub>E\<close>).
  AFP checked: none (AFP \<open>Valuation\<close> has valuations of abstract fields, not the set of places of
  a number field). (* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy *)\<close>
typedecl fin_place
text \<open>The finite places of the field \<open>E\<close>.\<close>
consts fin_places_of :: "cm_field \<Rightarrow> fin_place set"
text \<open>The finite places of \<open>E = D.E\<close>.\<close>
abbreviation fin_places :: "data \<Rightarrow> fin_place set" where
  "fin_places DD \<equiv> fin_places_of (data_field DD)"
text \<open>Lean \<open>FinPlace.q w = w.1.absNorm : \<nat>\<close>: the absolute norm of the place.\<close>
consts fp_q :: "fin_place \<Rightarrow> nat"
text \<open>Lean \<open>star w\<close> for \<open>w : FinPlace E\<close>: the complex conjugate place.\<close>
consts fp_star :: "fin_place \<Rightarrow> fin_place"
text \<open>Lean \<open>(n : \<O> E) \<in> w.1\<close> for a natural number \<open>n\<close>: the place \<open>w\<close> divides \<open>n\<close>.\<close>
consts fp_dvd :: "fin_place \<Rightarrow> nat \<Rightarrow> bool"

text \<open>Lean \<open>ResField w\<close> (for any place \<open>w\<close>): elements of residue fields.\<close>
typedecl res_elem
instantiation res_elem :: "{zero,one,plus,minus,uminus,times}" begin instance .. end

text \<open>Lean \<open>MulChar (ResField w) \<complex>\<close> (for any place \<open>w\<close>): characters of residue fields, a group.
  AFP checked: \<open>Dirichlet_L.Multiplicative_Characters\<close> has characters of finite abelian groups in
  carrier style; usable once residue fields exist.
  (* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy *)\<close>
typedecl res_char
instantiation res_char :: "{one,times,inverse}" begin instance .. end
text \<open>The value \<open>\<psi> x\<close> of a character at an element of the residue field.\<close>
consts res_char_apply :: "res_char \<Rightarrow> res_elem \<Rightarrow> complex"
text \<open>Lean \<open>\<psi> ^ n\<close> for an integer \<open>n\<close> (the group of characters).\<close>
consts res_char_zpow :: "res_char \<Rightarrow> int \<Rightarrow> res_char"
text \<open>Lean \<open>orderOf \<psi>\<close> in the group \<open>MulChar (ResField w) \<complex>\<close> (0 for infinite order).\<close>
consts res_char_order :: "res_char \<Rightarrow> nat"

subsection \<open>Finite adeles\<close>

text \<open>
  Lean \<open>\<bbbA>f E = FiniteAdeleRing (\<O> E) E\<close>: the ring of finite adeles. Units \<open>(\<bbbA>f E)\<^sup>\<times>\<close> are elements
  \<open>x\<close> with \<open>adele_unit x\<close>. AFP checked: none (\<open>Padic_Field\<close>, \<open>Computational_pAdics\<close> have \<open>\<rat>\<^sub>p\<close>
  only).
\<close>
typedecl fin_adele
instantiation fin_adele :: "{zero,one,plus,minus,uminus,times,inverse}" begin instance .. end

text \<open>Membership in \<open>(\<bbbA>f E)\<^sup>\<times>\<close> (concretely: \<open>\<exists>y. x * y = 1\<close>, once the ring exists).\<close>
consts adele_unit :: "fin_adele \<Rightarrow> bool"
text \<open>Lean \<open>star x\<close> on \<open>\<bbbA>f E\<close>: complex conjugation of \<open>E\<close>, extended to the adeles.\<close>
consts adele_star :: "fin_adele \<Rightarrow> fin_adele"
text \<open>
  Lean \<open>Valued.v (x w)\<close> for \<open>x : \<bbbA>f E\<close>, \<open>w : FinPlace E\<close>, a value in \<open>\<int>\<^sup>m\<^sup>0\<close>: here the real number
  \<open>exp (- ord\<^sub>w x)\<close>, and 0 if \<open>x\<^sub>w = 0\<close>. (So Lean \<open>exp (-1)\<close> is \<open>exp (-1)\<close>, and \<open>\<le> 1\<close> is integrality.)
\<close>
consts adele_v :: "fin_adele \<Rightarrow> fin_place \<Rightarrow> real"
text \<open>Lean \<open>\<^bold>\<Ocirc> E\<close> (Lib/Adelic/Adeles/CoprimeValuation.lean): the integral finite adeles.\<close>
consts int_adeles :: "fin_adele set"
text \<open>The coercion \<open>\<nat> \<rightarrow> \<bbbA>f E\<close>.\<close>
consts adele_of_nat :: "nat \<Rightarrow> fin_adele"

subsection \<open>Characters of \<open>U(1)\<close>\<close>

text \<open>
  Lean \<open>AutChar E\<close> (Lib/ClassField/HeckeCharacter/CharacterDefs.lean): the group of continuous
  unitary characters of \<open>U(1)(\<bbbA>)\<close> trivial on rational points. AFP checked: none.
  (* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy *)
\<close>
typedecl aut_char
instantiation aut_char :: "{one,times,inverse}" begin instance .. end
text \<open>Lean \<open>\<mu> ^ n\<close> for an integer \<open>n\<close>.\<close>
consts aut_char_zpow :: "aut_char \<Rightarrow> int \<Rightarrow> aut_char"

text \<open>
  Lean class \<open>AutChar.HasWeight \<mu> e \<psi>\<close> with \<open>e : InfinitePlace E \<rightarrow> \<int>\<close> and
  \<open>\<psi> : \<forall>w, MulChar (ResField w) \<complex>\<close>: \<open>\<mu>\<close> has weight \<open>e\<close> and tame part \<open>\<psi>\<close> (finitely many
  \<open>\<psi> w \<noteq> 1\<close>, and \<open>\<mu>(u) = \<Prod>\<^sub>v u\<^sub>v\<^bsup>e v\<^esup> \<Prod>\<^sub>w \<psi>\<^sub>w(u\<^sub>w mod w)\<close> on integral ideles \<open>u\<close>). Places are numbers.
  (* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy *)
\<close>
consts has_weight :: "aut_char \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> (fin_place \<Rightarrow> res_char) \<Rightarrow> bool"

text \<open>Lean \<open>WeilData.upsilonU1 : AutChar E\<close> (Lib/Weil/Construction/PairDefs.lean): the restriction
  of the splitting character \<open>\<upsilon>\<close> to the norm-one ideles.\<close>
consts upsilon_U1 :: "cm_field \<Rightarrow> aut_char"

text \<open>Lean \<open>rankTwist a n = a * \<upsilon>^\<lfloor>|n|/2\<rfloor>\<close> for a character \<open>a\<close> and a finite index type \<open>n\<close>
  (Lib/Weil/Construction/PairDefs.lean); the index type is given by its cardinality.\<close>
consts rank_twist :: "aut_char \<Rightarrow> nat \<Rightarrow> aut_char"

subsection \<open>Unitary groups and spaces\<close>

text \<open>
  Lean \<open>Gf E n\<close> (Lib/Adelic/Unitary/SpaceDefs.lean): the finite adelic unitary group, matrices
  \<open>g\<close> in \<open>GL\<^sub>n(\<bbbA>f)\<close> with \<open>g\<^sup>H g = 1\<close>; a group. The index set is erased. AFP checked: none.
\<close>
typedecl gfin
instantiation gfin :: "{one,times,inverse}" begin instance .. end
text \<open>The matrix of an element of \<open>G\<^sub>f\<close> (Lean coercion to \<open>Matrix n n (\<bbbA>f E)\<close>).\<close>
consts gfin_mat :: "gfin \<Rightarrow> index \<Rightarrow> index \<Rightarrow> fin_adele"
text \<open>The elements of \<open>Gf E n\<close> for the index set \<open>n\<close>.\<close>
consts Gf_of :: "index set \<Rightarrow> gfin set"

text \<open>Lean \<open>GInf E s = InfinitePlace E \<rightarrow> USign s\<close>: the archimedean unitary group for signs \<open>s\<close>.\<close>
typedecl ginf
instantiation ginf :: "{one,times,inverse}" begin instance .. end

text \<open>Lean \<open>G E s = GInf E s \<times> Gf E n\<close>: the adelic unitary group. Lean pairs \<open>(x, y)\<close> and the
  projections \<open>.1\<close>, \<open>.2\<close> are \<open>g_mk\<close>, \<open>g_inf\<close>, \<open>g_fin\<close>; the coercion \<open>Gf \<rightarrow> G\<close> is \<open>g_mk 1\<close>.\<close>
typedecl gadele
instantiation gadele :: "{one,times,inverse}" begin instance .. end
consts g_mk :: "ginf \<Rightarrow> gfin \<Rightarrow> gadele"
consts g_inf :: "gadele \<Rightarrow> ginf"
consts g_fin :: "gadele \<Rightarrow> gfin"

text \<open>Lean \<open>Kf E n : Subgroup (Gf E n)\<close>: the stabiliser \<open>K\<^sub>0 = G\<^sub>f \<inter> GL\<^sub>n(\<^bold>\<Ocirc>)\<close> of the standard lattice.\<close>
consts Kf :: "index set \<Rightarrow> gfin set"
text \<open>Lean class \<open>IsLevel K\<close> for a subgroup \<open>K\<close> of \<open>Gf E n\<close>: open and contained in \<open>K\<^sub>0\<close>.
  Subgroups are sets; \<open>is_level n K\<close> includes that \<open>K\<close> is a subgroup of \<open>Gf E n\<close>.\<close>
consts is_level :: "index set \<Rightarrow> gfin set \<Rightarrow> bool"
text \<open>Lean \<open>stdLevelIndex K : \<nat>\<close>: the index \<open>[K\<^sub>0 : K \<inter> K\<^sub>0]\<close> (0 if infinite).\<close>
consts std_level_index :: "index set \<Rightarrow> gfin set \<Rightarrow> nat"

text \<open>
  Lean \<open>Space E n s\<close> (Lib/Adelic/Unitary/SpaceDefs.lean): a hermitian space with a point, that is
  a matrix \<open>J\<close> over \<open>E\<close> and \<open>x\<close> in \<open>GL\<^sub>n(\<bbbA>)\<close> with \<open>x\<^sup>H J x\<close> equal to \<open>diag s\<close> at the infinite places
  and 1 at the finite ones. Index set and signs are \<open>space_index\<close> and \<open>space_signs\<close>.
  (* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy (herm_space) *)
\<close>
typedecl herm_space
consts space_index :: "herm_space \<Rightarrow> index set"
consts space_signs :: "herm_space \<Rightarrow> signs"
text \<open>Lean \<open>stdSpace E n\<close>: the standard positive definite space on the index set \<open>n\<close>.\<close>
consts std_space :: "cm_field \<Rightarrow> index set \<Rightarrow> herm_space"

text \<open>Lean \<open>V : Space E n s\<close> as a typing judgement.\<close>
definition is_space :: "herm_space \<Rightarrow> index set \<Rightarrow> signs \<Rightarrow> bool" where
  "is_space V n s \<longleftrightarrow> space_index V = n \<and> (\<forall>i\<in>n. space_signs V i = s i)"

subsection \<open>Matrices over erased rings\<close>

text \<open>
  Mathlib \<open>Matrix.mul\<close>, \<open>mulVec\<close>, \<open>conjTranspose\<close>, \<open>det\<close>, \<open>1\<close>, \<open>diagonal\<close>, for matrices indexed by
  subsets of \<open>index\<close> (the first arguments are the index sets summed over). Placeholders because
  the coefficient rings may be erased rings without ring laws. AFP candidates once the rings
  exist: \<open>Jordan_Normal_Form.Matrix\<close> (\<open>mat\<close>, \<open>(*)\<close>, \<open>*\<^sub>v\<close>, \<open>det\<close>) or HOL-Analysis
  \<open>Finite_Cartesian_Product\<close>/\<open>Determinants\<close>.
\<close>
consts mmul :: "index set \<Rightarrow> (index \<Rightarrow> index \<Rightarrow> 'a) \<Rightarrow> (index \<Rightarrow> index \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> index \<Rightarrow> 'a"
consts mvec :: "index set \<Rightarrow> (index \<Rightarrow> index \<Rightarrow> 'a) \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> 'a"
consts mconj :: "(index \<Rightarrow> index \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> index \<Rightarrow> 'a"
consts mdet :: "index set \<Rightarrow> (index \<Rightarrow> index \<Rightarrow> 'a) \<Rightarrow> 'a"
consts mone :: "index \<Rightarrow> index \<Rightarrow> 'a"
consts mdiag :: "(index \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> index \<Rightarrow> 'a"

end
