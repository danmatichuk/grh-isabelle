(*  Prerequisites of the port of New/Selmer: concrete encodings of the notions of src/Lib that the
    statements of New/Selmer use most (the field \<Omega>, its Galois group, number fields inside \<Omega>,
    finite places, places of \<Omega>, Frobenius and inertia, cosets and cocycles with values in a
    quotient ring, lengths), and placeholders for the l-adic numbers.

    Conventions (binding for all theories of New/Selmer):
    \<^item> \<Omega> (Lean: AlgebraicClosure \<rat>) is the set of algebraic complex numbers. This fixes an embedding
      of Lean's \<Omega> in \<complex>; Lean's chosen complex conjugation cmConj becomes cnj.
    \<^item> An embedded number field (Lean: a type E with [Field E] [EmbeddedNumberField E]) is its image,
      a subset E of \<Omega>. Lean's Gal(\<Omega>/E) is the set \<open>Gal E\<close> of elements of type \<open>gal\<close> fixing E.
    \<^item> A finite place of E (Lean: FinPlace E = HeightOneSpectrum (\<O> E)) is a nonzero prime ideal of
      the ring of integers, a set of complex numbers. \<open>star v\<close> is \<open>cnj ` v\<close>.
    \<^item> A place of \<Omega> (Lean: ClosurePlace = ValuationSubring \<Omega>) is a valuation subring, a set.
    \<^item> A commutative ring (Lean: a type O with [CommRing O]) is a carrier set \<open>O :: 'a set\<close> in a
      type \<open>'a :: comm_ring_1\<close>; take \<open>O = UNIV\<close> for a ring that is a whole type. Ideals are sets;
      elements of O/I are cosets (sets). Matrix n n O is \<open>'a^'n^'n\<close> with entries in O.
    \<^item> Submodules are sets. Functions on a subgroup G (cocycles) are functions on the whole type
      that take the zero value outside G.
    \<^item> The algebraic closure of \<rat>\<^sub>l (Lean: PadicAlgCl l) is, for every l, a copy of one abstract
      field \<open>padic_alg_cl\<close> (all of them are isomorphic to \<complex> as fields); what depends on l is the
      norm \<open>padic_norm l\<close> and the subfield \<open>padic_rat l\<close>, which are placeholders. *)
theory Selmer_Prereqs
  imports "../Data/Admissible_Data" "HOL-Analysis.Analysis"
begin

section \<open>The field \<Omega> and its Galois group\<close>

text \<open>Lean \<open>\<Omega> = AlgebraicClosure \<rat>\<close>, as the set of algebraic numbers in \<open>\<complex>\<close>.\<close>
definition \<Omega> :: "complex set" where "\<Omega> = {z. algebraic z}"

text \<open>
  Lean \<open>Gal(\<Omega>/\<rat>)\<close> (\<open>\<Omega> \<simeq>\<^sub>a[\<rat>] \<Omega>\<close>): the field automorphisms of \<open>\<Omega>\<close>, extended by the identity
  outside \<open>\<Omega>\<close>.
\<close>
typedef gal = "{\<sigma> :: complex \<Rightarrow> complex. bij_betw \<sigma> \<Omega> \<Omega> \<and>
    (\<forall>x\<in>\<Omega>. \<forall>y\<in>\<Omega>. \<sigma> (x + y) = \<sigma> x + \<sigma> y \<and> \<sigma> (x * y) = \<sigma> x * \<sigma> y) \<and> (\<forall>x. x \<notin> \<Omega> \<longrightarrow> \<sigma> x = x)}"
  morphisms gal_apply Abs_gal
  by (rule exI[of _ id]) auto

setup_lifting type_definition_gal

text \<open>Multiplicative groups as a type class (Lean \<open>[Group G]\<close>); HOL has only the additive one.\<close>
class group_mult = monoid_mult + inverse +
  assumes group_left_inverse: "inverse a * a = 1"
    and group_div_inv: "a / b = a * inverse b"

instantiation gal :: group_mult
begin
lift_definition one_gal :: gal is id sorry
lift_definition times_gal :: "gal \<Rightarrow> gal \<Rightarrow> gal" is "\<lambda>\<sigma> \<tau>. \<sigma> \<circ> \<tau>" sorry
lift_definition inverse_gal :: "gal \<Rightarrow> gal" is "\<lambda>\<sigma>. inv_into UNIV \<sigma>" sorry
definition divide_gal :: "gal \<Rightarrow> gal \<Rightarrow> gal" where "divide_gal \<sigma> \<tau> = \<sigma> * inverse \<tau>"
instance sorry
end

text \<open>
  The Krull topology on \<open>gal\<close>: \<open>W\<close> is a neighbourhood of \<open>\<sigma>\<close> if it contains all \<open>\<tau>\<close> that agree
  with \<open>\<sigma>\<close> on some finite subset of \<open>\<Omega>\<close>. (Lean: the topology of \<open>Gal(\<Omega>/E)\<close>, \<open>W \<in> nhds \<sigma>\<close>.)
\<close>
definition gal_nhds :: "gal \<Rightarrow> gal set \<Rightarrow> bool" where
  "gal_nhds \<sigma> W \<longleftrightarrow> (\<exists>F. finite F \<and> F \<subseteq> \<Omega> \<and> {\<tau>. \<forall>x\<in>F. gal_apply \<tau> x = gal_apply \<sigma> x} \<subseteq> W)"

text \<open>Mathlib \<open>IsLocallyConstant f\<close> for \<open>f\<close> on the subgroup \<open>G\<close> of \<open>gal\<close>.\<close>
definition gal_locally_constant :: "gal set \<Rightarrow> (gal \<Rightarrow> 'b) \<Rightarrow> bool" where
  "gal_locally_constant G f \<longleftrightarrow> (\<forall>\<sigma>\<in>G. \<exists>W. gal_nhds \<sigma> W \<and> (\<forall>\<tau>\<in>W \<inter> G. f \<tau> = f \<sigma>))"

text \<open>The chosen complex conjugation (Lean \<open>cmConj\<close>): here the restriction of \<open>cnj\<close> to \<open>\<Omega>\<close>.\<close>
lift_definition cm_conj :: gal is cnj sorry

text \<open>Lean \<open>conjGal\<close>: \<open>g \<mapsto> g\<^sup>c = c g c\<close>.\<close>
definition conj_gal :: "gal \<Rightarrow> gal" where "conj_gal g = cm_conj * g * cm_conj"

text \<open>Lean \<open>idOrConjInv b g\<close>: \<open>g\<close> if \<open>b\<close> is true, \<open>(g\<^sup>c)\<inverse>\<close> otherwise.\<close>
definition id_or_conj_inv :: "bool \<Rightarrow> gal \<Rightarrow> gal" where
  "id_or_conj_inv b g = (if b then g else inverse (conj_gal g))"

text \<open>Lean \<open>withConjInv \<tau> k\<close> (New/Selmer/Corepresentable.lean is the user; defined here for all).\<close>
definition with_conj_inv :: "('j \<Rightarrow> gal) \<Rightarrow> 'j \<times> bool \<Rightarrow> gal" where
  "with_conj_inv \<tau> k = id_or_conj_inv (snd k) (\<tau> (fst k))"

section \<open>Number fields inside \<Omega>\<close>

definition complex_subfield :: "complex set \<Rightarrow> bool" where
  "complex_subfield F \<longleftrightarrow> 0 \<in> F \<and> 1 \<in> F \<and>
     (\<forall>x\<in>F. \<forall>y\<in>F. x + y \<in> F \<and> x - y \<in> F \<and> x * y \<in> F \<and> inverse x \<in> F)"

text \<open>The subfield of \<open>\<complex>\<close> generated by a set.\<close>
definition field_gen :: "complex set \<Rightarrow> complex set" where
  "field_gen S = \<Inter>{F. complex_subfield F \<and> S \<subseteq> F}"

text \<open>
  Lean \<open>[Field E] [EmbeddedNumberField E]\<close>: a number field with an embedding in \<open>\<Omega>\<close>, given by its
  image.
\<close>
definition number_field :: "complex set \<Rightarrow> bool" where
  "number_field E \<longleftrightarrow> (\<exists>S. finite S \<and> S \<subseteq> \<Omega> \<and> E = field_gen S)"

text \<open>Mathlib \<open>NumberField.IsCMField E\<close>: \<open>E\<close> is totally complex, a quadratic extension of a
  totally real subfield. For \<open>E \<subseteq> \<Omega>\<close>: for all \<open>\<sigma>\<close>, \<open>\<sigma> E\<close> is stable under \<open>cnj\<close> but not fixed by
  it, and \<open>cnj\<close> commutes with all \<open>\<sigma>\<close> on \<open>E\<close>.\<close>
definition is_cm_field :: "complex set \<Rightarrow> bool" where
  "is_cm_field E \<longleftrightarrow> (\<forall>\<sigma>. cnj ` gal_apply \<sigma> ` E = gal_apply \<sigma> ` E \<and>
     (\<exists>x\<in>E. cnj (gal_apply \<sigma> x) \<noteq> gal_apply \<sigma> x) \<and> (\<forall>x\<in>E. gal_apply \<sigma> (cnj x) = cnj (gal_apply \<sigma> x)))"

text \<open>Lean class \<open>StablyUnram E\<close>: \<open>E\<close> contains a primitive 5040-th root of unity.\<close>
definition stably_unram :: "complex set \<Rightarrow> bool" where
  "stably_unram E \<longleftrightarrow> (\<exists>w\<in>E. w \<in> primitive_roots 5040)"

text \<open>Lean class \<open>UnramCMField E\<close>.\<close>
definition unram_cm_field :: "complex set \<Rightarrow> bool" where
  "unram_cm_field E \<longleftrightarrow> number_field E \<and> is_cm_field E \<and> stably_unram E"

text \<open>Lean \<open>Gal(\<Omega>/E)\<close>.\<close>
definition Gal :: "complex set \<Rightarrow> gal set" where
  "Gal E = {\<sigma>. \<forall>x\<in>E. gal_apply \<sigma> x = x}"

text \<open>Mathlib \<open>\<O> E\<close>, the ring of integers.\<close>
definition ring_of_ints :: "complex set \<Rightarrow> complex set" where
  "ring_of_ints E = {x \<in> E. algebraic_int x}"

text \<open>Lean \<open>FinPlace E\<close>: the nonzero prime ideals of \<open>\<O> E\<close>.\<close>
definition fin_places :: "complex set \<Rightarrow> complex set set" where
  "fin_places E = {P. P \<subseteq> ring_of_ints E \<and> 0 \<in> P \<and> P \<noteq> {0} \<and> 1 \<notin> P \<and>
     (\<forall>x\<in>P. \<forall>y\<in>P. x + y \<in> P) \<and> (\<forall>r\<in>ring_of_ints E. \<forall>x\<in>P. r * x \<in> P) \<and>
     (\<forall>a\<in>ring_of_ints E. \<forall>b\<in>ring_of_ints E. a * b \<in> P \<longrightarrow> a \<in> P \<or> b \<in> P)}"

text \<open>Lean \<open>v.q\<close>: the norm of the place \<open>v\<close> of \<open>E\<close>, the order of its residue field.\<close>
definition place_q :: "complex set \<Rightarrow> complex set \<Rightarrow> nat" where
  "place_q E v = card ((\<lambda>x. {x + y | y. y \<in> v}) ` ring_of_ints E)"

text \<open>Lean \<open>star v\<close> for a place of a CM field.\<close>
definition place_star :: "complex set \<Rightarrow> complex set" where "place_star v = cnj ` v"

text \<open>Lean \<open>FinPlace.IsSplit w\<close>: \<open>star w \<noteq> w\<close>.\<close>
definition place_is_split :: "complex set \<Rightarrow> bool" where "place_is_split w \<longleftrightarrow> place_star w \<noteq> w"

text \<open>Lean \<open>Set.conjClosure S\<close>: \<open>S\<close> together with the conjugates of its members.\<close>
definition conj_closure :: "complex set set \<Rightarrow> complex set set" where
  "conj_closure S = S \<union> place_star ` S"

text \<open>Lean \<open>placesDividing E N\<close>.\<close>
definition places_dividing :: "complex set \<Rightarrow> nat \<Rightarrow> complex set set" where
  "places_dividing E N = {v \<in> fin_places E. of_nat N \<in> v}"

text \<open>Lean \<open>numInfPlaces E\<close>: the number of infinite places, i.e. of embeddings of \<open>E\<close> in \<open>\<complex>\<close>
  up to complex conjugation.\<close>
definition num_inf_places :: "complex set \<Rightarrow> nat" where
  "num_inf_places E = card ((\<lambda>\<sigma>. {restrict (gal_apply \<sigma>) E, restrict (cnj \<circ> gal_apply \<sigma>) E}) ` UNIV)"

text \<open>Lean \<open>cycloField n\<close>: the subfield \<open>\<rat>(\<mu>\<^sub>n)\<close> of \<open>\<Omega>\<close>.\<close>
definition cyclo_field :: "nat \<Rightarrow> complex set" where
  "cyclo_field n = field_gen {w. w ^ n = 1}"

section \<open>Places of \<Omega>, Frobenius, inertia\<close>

text \<open>Lean \<open>ClosurePlace = ValuationSubring \<Omega>\<close> (this includes \<open>\<Omega>\<close> itself).\<close>
definition closure_places :: "complex set set" where
  "closure_places = {A. A \<subseteq> \<Omega> \<and> 1 \<in> A \<and> (\<forall>x\<in>A. \<forall>y\<in>A. x - y \<in> A \<and> x * y \<in> A) \<and>
     (\<forall>x\<in>\<Omega>. x \<noteq> 0 \<longrightarrow> x \<in> A \<or> inverse x \<in> A)}"

text \<open>The maximal ideal of \<open>A\<close>: Lean \<open>A.valuation x < 1\<close>. (\<open>A.valuation x \<le> 1\<close> is \<open>x \<in> A\<close>.)\<close>
definition cp_max_ideal :: "complex set \<Rightarrow> complex set" where
  "cp_max_ideal A = {x \<in> A. x = 0 \<or> inverse x \<notin> A}"

text \<open>Lean \<open>IsPlaceOver A v\<close> (for the field \<open>E\<close>).\<close>
definition is_place_over :: "complex set \<Rightarrow> complex set \<Rightarrow> complex set \<Rightarrow> bool" where
  "is_place_over E A v \<longleftrightarrow> (\<forall>x\<in>ring_of_ints E. x \<in> cp_max_ideal A \<longleftrightarrow> x \<in> v)"

text \<open>Lean \<open>decompGroup \<Gamma> A\<close> for a subgroup \<open>\<Gamma>\<close> of \<open>gal\<close>.\<close>
definition decomp_group :: "gal set \<Rightarrow> complex set \<Rightarrow> gal set" where
  "decomp_group \<Gamma> A = {\<sigma> \<in> \<Gamma>. gal_apply \<sigma> ` A = A}"

text \<open>Lean \<open>IsFrob A q \<sigma>\<close> (in the group \<open>\<Gamma>\<close>).\<close>
definition is_frob :: "gal set \<Rightarrow> complex set \<Rightarrow> nat \<Rightarrow> gal \<Rightarrow> bool" where
  "is_frob \<Gamma> A q \<sigma> \<longleftrightarrow> \<sigma> \<in> decomp_group \<Gamma> A \<and> (\<forall>x\<in>A. gal_apply \<sigma> x - x ^ q \<in> cp_max_ideal A)"

text \<open>Lean \<open>inertiaGroup \<Gamma> A\<close>.\<close>
definition inertia_group :: "gal set \<Rightarrow> complex set \<Rightarrow> gal set" where
  "inertia_group \<Gamma> A = {\<sigma>. is_frob \<Gamma> A 1 \<sigma>}"

text \<open>Lean \<open>inertiaAbove S\<close> (in \<open>Gal(\<Omega>/E)\<close>, for a set \<open>S\<close> of places of \<open>E\<close>).\<close>
definition inertia_above :: "complex set \<Rightarrow> complex set set \<Rightarrow> gal set" where
  "inertia_above E S = {g. \<exists>v\<in>S. \<exists>A\<in>closure_places. is_place_over E A v \<and> g \<in> inertia_group (Gal E) A}"

text \<open>The complement of a set of places of \<open>E\<close> (Lean \<open>S\<^sup>c\<close> in \<open>Set (FinPlace E)\<close>).\<close>
abbreviation places_compl :: "complex set \<Rightarrow> complex set set \<Rightarrow> complex set set" where
  "places_compl E S \<equiv> fin_places E - S"

section \<open>Rings as carrier sets, quotients, cocycles, lengths\<close>

definition subring_set :: "'a::comm_ring_1 set \<Rightarrow> bool" where
  "subring_set R \<longleftrightarrow> 0 \<in> R \<and> 1 \<in> R \<and> (\<forall>x\<in>R. \<forall>y\<in>R. x - y \<in> R \<and> x * y \<in> R)"

text \<open>Mathlib \<open>Ideal.span {a}\<close> in the ring \<open>O\<close>.\<close>
definition span1 :: "'a::comm_ring_1 set \<Rightarrow> 'a \<Rightarrow> 'a set" where
  "span1 R a = {a * y | y. y \<in> R}"

text \<open>The class of \<open>x\<close> modulo the ideal \<open>I\<close>, and the set \<open>O/I\<close> of classes (Lean \<open>O \<^bold>/ I\<close>;
  \<open>QuotSpan a\<close> is \<open>quot_set O (span1 O a)\<close>).\<close>
definition qcls :: "'a::comm_ring_1 set \<Rightarrow> 'a \<Rightarrow> 'a set" where
  "qcls I x = {x + y | y. y \<in> I}"

definition quot_set :: "'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> 'a set set" where
  "quot_set R I = qcls I ` R"

definition qadd :: "'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> 'a set" where
  "qadd X Y = {x + y | x y. x \<in> X \<and> y \<in> Y}"

definition qsmul :: "'a::comm_ring_1 set \<Rightarrow> 'a \<Rightarrow> 'a set \<Rightarrow> 'a set" where
  "qsmul I r X = {r * x + y | x y. x \<in> X \<and> y \<in> I}"

text \<open>
  Functions \<open>c : G \<rightarrow> (O/I)\<^sup>n\<close> (Lean: \<open>G \<rightarrow> n \<rightarrow> O \<^bold>/ I\<close>) have type \<open>'g \<Rightarrow> 'n \<Rightarrow> 'a set\<close>; they are
  extended by the zero class \<open>I\<close> outside \<open>G\<close>.
\<close>
type_synonym ('g, 'n, 'a) cochain = "'g \<Rightarrow> 'n \<Rightarrow> 'a set"

definition cochains :: "'g set \<Rightarrow> 'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> ('g, 'n, 'a) cochain set" where
  "cochains G R I = {c. (\<forall>g\<in>G. \<forall>i. c g i \<in> quot_set R I) \<and> (\<forall>g. g \<notin> G \<longrightarrow> (\<forall>i. c g i = I))}"

definition czero :: "'a::comm_ring_1 set \<Rightarrow> ('g, 'n, 'a) cochain" where "czero I = (\<lambda>_ _. I)"
definition cadd :: "('g, 'n, 'a::comm_ring_1) cochain \<Rightarrow> ('g, 'n, 'a) cochain \<Rightarrow> ('g, 'n, 'a) cochain" where
  "cadd c c' = (\<lambda>g i. qadd (c g i) (c' g i))"
definition csmul :: "'a::comm_ring_1 set \<Rightarrow> 'a \<Rightarrow> ('g, 'n, 'a) cochain \<Rightarrow> ('g, 'n, 'a) cochain" where
  "csmul I r c = (\<lambda>g i. qsmul I r (c g i))"

text \<open>The zero vector of \<open>(O/I)\<^sup>n\<close>, and the action of a matrix on \<open>(O/I)\<^sup>n\<close>
  (Lean: \<open>m \<bullet> b\<close> for \<open>b : n \<rightarrow> O \<^bold>/ I\<close>).\<close>
definition qvzero :: "'a::comm_ring_1 set \<Rightarrow> 'n \<Rightarrow> 'a set" where "qvzero I = (\<lambda>_. I)"
definition qvadd :: "('n \<Rightarrow> 'a::comm_ring_1 set) \<Rightarrow> ('n \<Rightarrow> 'a set) \<Rightarrow> 'n \<Rightarrow> 'a set" where
  "qvadd b b' = (\<lambda>i. qadd (b i) (b' i))"
definition qmat_smul :: "'a::comm_ring_1 set \<Rightarrow> 'a^'n^'n \<Rightarrow> ('n \<Rightarrow> 'a set) \<Rightarrow> 'n \<Rightarrow> 'a set" where
  "qmat_smul I m b = (\<lambda>i. qcls I (\<Sum>j\<in>UNIV. m $ i $ j * (SOME x. x \<in> b j)))"

text \<open>
  Lean \<open>\<Gamma> \<rightarrow>\<^sub>0 Matrix n n O\<close>: finitely supported matrix-valued functions (relations), as functions
  with finite support. \<open>rel_single g m\<close> is Lean \<open>Finsupp.single g m\<close>.
\<close>
definition rel_single :: "'g \<Rightarrow> 'a::comm_ring_1^'n^'n \<Rightarrow> 'g \<Rightarrow> 'a^'n^'n" where
  "rel_single g m = (\<lambda>x. if x = g then m else 0)"

text \<open>Lean \<open>relEval B f c = \<Sum>\<^sub>\<gamma> f(\<gamma>) c(\<gamma>)\<close> in \<open>(O/I)\<^sup>n\<close>.\<close>
definition rel_eval :: "'a::comm_ring_1 set \<Rightarrow> ('g \<Rightarrow> 'a^'n^'n) \<Rightarrow> ('g, 'n, 'a) cochain \<Rightarrow> 'n \<Rightarrow> 'a set" where
  "rel_eval I f c = (\<lambda>i. qcls I (\<Sum>\<gamma> | f \<gamma> \<noteq> 0. \<Sum>j\<in>UNIV. f \<gamma> $ i $ j * (SOME x. x \<in> c \<gamma> j)))"

text \<open>Lean \<open>obeying R B\<close> for \<open>B = O/I\<close> and functions on \<open>G\<close>: the \<open>c\<close> with
  \<open>\<Sum>\<^sub>\<gamma> f(\<gamma>) c(\<gamma>) = 0\<close> for all \<open>f \<in> R\<close>.\<close>
definition obeying :: "'g set \<Rightarrow> 'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> ('g \<Rightarrow> 'a^'n^'n) set \<Rightarrow> ('g, 'n, 'a) cochain set" where
  "obeying G R I Rel = {c \<in> cochains G R I. \<forall>f\<in>Rel. rel_eval I f c = qvzero I}"

text \<open>Lean \<open>cocycleRels \<rho>\<close>: the relations \<open>c(gh) = c(g) + \<rho>(g) c(h)\<close>, for \<open>g, h \<in> G\<close>.\<close>
definition cocycle_rels :: "'g::times set \<Rightarrow> ('g \<Rightarrow> 'a::comm_ring_1^'n^'n) \<Rightarrow> ('g \<Rightarrow> 'a^'n^'n) set" where
  "cocycle_rels G \<rho> = {f. \<exists>g\<in>G. \<exists>h\<in>G.
     f = (\<lambda>x. rel_single (g * h) (mat 1) x - rel_single g (mat 1) x - rel_single h (\<rho> g) x)}"

text \<open>Lean \<open>relationsOn Z\<close> for a set \<open>Z\<close> of functions \<open>G \<rightarrow> O\<^sup>n\<close> (here with \<open>I = {0}\<close>).\<close>
definition relations_on :: "'g set \<Rightarrow> ('g, 'n, 'a::comm_ring_1) cochain set \<Rightarrow> ('g \<Rightarrow> 'a^'n^'n) set" where
  "relations_on G Z = {f. finite {\<gamma>. f \<gamma> \<noteq> 0} \<and> {\<gamma>. f \<gamma> \<noteq> 0} \<subseteq> G \<and> (\<forall>z\<in>Z. rel_eval {0} f z = qvzero {0})}"

text \<open>
  Lean \<open>selmerModule \<rho> S L B\<close> for the field \<open>E\<close> and \<open>B = O/I\<close>: locally constant cocycles of
  \<open>Gal(\<Omega>/E)\<close> for \<open>\<rho>\<close> with values in \<open>B\<^sup>n\<close>, unramified outside \<open>S\<close> and obeying the relations \<open>L\<close>.
\<close>
definition selmer_module ::
  "complex set \<Rightarrow> 'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> (gal \<Rightarrow> 'a^'n^'n) \<Rightarrow> complex set set \<Rightarrow>
   (gal \<Rightarrow> 'a^'n^'n) set \<Rightarrow> (gal, 'n, 'a) cochain set" where
  "selmer_module E R I \<rho> S L =
     obeying (Gal E) R I (cocycle_rels (Gal E) \<rho> \<union>
       (\<lambda>g. rel_single g (mat 1)) ` inertia_above E (places_compl E S) \<union> L) \<inter>
     {c. gal_locally_constant (Gal E) c}"

text \<open>
  Mathlib \<open>Module.length\<close> and Lean \<open>relLength S T\<close> (the length of \<open>S/(S \<inter> T)\<close>), for modules
  given by a carrier with explicit addition and scalar multiplication: the supremum of the
  lengths of chains of submodules between \<open>S \<inter> T\<close> and \<open>S\<close>.
\<close>
definition is_submodule :: "'r set \<Rightarrow> ('m \<Rightarrow> 'm \<Rightarrow> 'm) \<Rightarrow> ('r \<Rightarrow> 'm \<Rightarrow> 'm) \<Rightarrow> 'm set \<Rightarrow> bool" where
  "is_submodule R pls scl N \<longleftrightarrow> N \<noteq> {} \<and> (\<forall>x\<in>N. \<forall>y\<in>N. pls x y \<in> N) \<and> (\<forall>r\<in>R. \<forall>x\<in>N. scl r x \<in> N)"

definition rel_length_gen :: "'r set \<Rightarrow> ('m \<Rightarrow> 'm \<Rightarrow> 'm) \<Rightarrow> ('r \<Rightarrow> 'm \<Rightarrow> 'm) \<Rightarrow> 'm set \<Rightarrow> 'm set \<Rightarrow> enat" where
  "rel_length_gen R pls scl S T =
     (SUP k \<in> {k. \<exists>N :: nat \<Rightarrow> 'm set. (\<forall>i\<le>k. is_submodule R pls scl (N i) \<and> S \<inter> T \<subseteq> N i \<and> N i \<subseteq> S) \<and>
                 (\<forall>i<k. N i \<subset> N (Suc i))}. enat k)"

text \<open>Lengths of modules of cochains with values in \<open>O/I\<close>, and of submodules of \<open>(O/I)\<^sup>n\<close>.\<close>
definition coc_rel_length ::
  "'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> ('g, 'n, 'a) cochain set \<Rightarrow> ('g, 'n, 'a) cochain set \<Rightarrow> enat" where
  "coc_rel_length R I S T = rel_length_gen R cadd (csmul I) S T"

definition coc_length :: "'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> ('g, 'n, 'a) cochain set \<Rightarrow> enat" where
  "coc_length R I S = coc_rel_length R I S {czero I}"

definition qv_length :: "'a::comm_ring_1 set \<Rightarrow> 'a set \<Rightarrow> ('n \<Rightarrow> 'a set) set \<Rightarrow> enat" where
  "qv_length R I S = rel_length_gen R qvadd (\<lambda>r b i. qsmul I r (b i)) S {qvzero I}"

text \<open>Lean class \<open>DVR O\<close>: a discrete valuation ring (a local principal ideal domain, not a field).\<close>
definition is_dvr :: "'a::comm_ring_1 set \<Rightarrow> bool" where
  "is_dvr R \<longleftrightarrow> subring_set R \<and> (\<forall>x\<in>R. \<forall>y\<in>R. x * y = 0 \<longrightarrow> x = 0 \<or> y = 0) \<and>
     (\<exists>\<pi>\<in>R. \<pi> \<noteq> 0 \<and> (\<forall>u\<in>R. \<pi> * u \<noteq> 1) \<and>
        (\<forall>x\<in>R. x \<noteq> 0 \<longrightarrow> (\<exists>k. \<exists>u\<in>R. \<exists>u'\<in>R. u * u' = 1 \<and> x = \<pi> ^ k * u)))"

text \<open>Mathlib \<open>IsUnit\<close> in the ring \<open>O\<close>.\<close>
definition is_unit_in :: "'a::comm_ring_1 set \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_unit_in R x \<longleftrightarrow> x \<in> R \<and> (\<exists>y\<in>R. x * y = 1)"

text \<open>Mathlib \<open>IsDiscreteValuationRing.addVal O x\<close>: the normalised valuation, \<open>\<infinity>\<close> at 0.\<close>
definition add_val :: "'a::comm_ring_1 set \<Rightarrow> 'a \<Rightarrow> enat" where
  "add_val R x = (if x = 0 then \<infinity> else
     enat (Max {k. \<exists>\<pi>\<in>R. \<not> is_unit_in R \<pi> \<and> (\<exists>y\<in>R. x = \<pi> ^ k * y)}))"

section \<open>Placeholders: l-adic numbers\<close>

text \<open>
  Lean \<open>PadicAlgCl l\<close> (Mathlib: the algebraic closure of \<open>\<rat>\<^sub>l\<close>), for every prime \<open>l\<close>: one abstract
  field, a copy of the field \<open>\<complex>\<close>. AFP checked: \<open>Padic_Field\<close> has \<open>\<rat>\<^sub>p\<close> (carrier style) and
  HOL-Algebra \<open>Algebraic_Closure\<close> an algebraic closure construction; neither gives a type with a
  field instance, and both are outside the base session.
\<close>
typedef padic_alg_cl = "UNIV :: complex set" ..

setup_lifting type_definition_padic_alg_cl

instantiation padic_alg_cl :: field
begin
lift_definition zero_padic_alg_cl :: padic_alg_cl is 0 .
lift_definition one_padic_alg_cl :: padic_alg_cl is 1 .
lift_definition plus_padic_alg_cl :: "padic_alg_cl \<Rightarrow> padic_alg_cl \<Rightarrow> padic_alg_cl" is "(+)" .
lift_definition minus_padic_alg_cl :: "padic_alg_cl \<Rightarrow> padic_alg_cl \<Rightarrow> padic_alg_cl" is "(-)" .
lift_definition uminus_padic_alg_cl :: "padic_alg_cl \<Rightarrow> padic_alg_cl" is uminus .
lift_definition times_padic_alg_cl :: "padic_alg_cl \<Rightarrow> padic_alg_cl \<Rightarrow> padic_alg_cl" is "(*)" .
lift_definition inverse_padic_alg_cl :: "padic_alg_cl \<Rightarrow> padic_alg_cl" is inverse .
lift_definition divide_padic_alg_cl :: "padic_alg_cl \<Rightarrow> padic_alg_cl \<Rightarrow> padic_alg_cl" is "(/)" .
instance sorry
end

text \<open>Placeholder. Lean: the norm \<open>\<parallel>x\<parallel>\<close> of \<open>x : PadicAlgCl l\<close>, with \<open>\<parallel>l\<parallel> = 1/l\<close>.
  Needs: the l-adic absolute value on the algebraic closure of \<open>\<rat>\<^sub>l\<close>.\<close>
consts padic_norm :: "nat \<Rightarrow> padic_alg_cl \<Rightarrow> real"

text \<open>Placeholder. Lean: the image of \<open>\<rat>_[l]\<close> in \<open>PadicAlgCl l\<close>.\<close>
consts padic_rat :: "nat \<Rightarrow> padic_alg_cl set"

text \<open>Lean \<open>\<int>_[l]\<close> inside \<open>PadicAlgCl l\<close>.\<close>
definition padic_int :: "nat \<Rightarrow> padic_alg_cl set" where
  "padic_int l = {x \<in> padic_rat l. padic_norm l x \<le> 1}"

text \<open>The integers of \<open>PadicAlgCl l\<close> (norm at most 1).\<close>
definition padic_integers :: "nat \<Rightarrow> padic_alg_cl set" where
  "padic_integers l = {x. padic_norm l x \<le> 1}"

text \<open>Lean \<open>Gp l = Gal(PadicAlgCl l/\<rat>_[l])\<close>, as the set of field automorphisms fixing \<open>\<rat>\<^sub>l\<close>.\<close>
definition Gp :: "nat \<Rightarrow> (padic_alg_cl \<Rightarrow> padic_alg_cl) set" where
  "Gp l = {g. bij g \<and> (\<forall>x y. g (x + y) = g x + g y \<and> g (x * y) = g x * g y) \<and> (\<forall>x\<in>padic_rat l. g x = x)}"

text \<open>
  Lean \<open>CoeffRing l\<close>: the rings of integers of the finite Galois extensions of \<open>\<rat>\<^sub>l\<close> inside
  \<open>PadicAlgCl l\<close>. \<open>O : CoeffRing l\<close> becomes \<open>O \<in> coeff_rings l\<close>; Lean's order on \<open>CoeffRing l\<close> is
  inclusion.
\<close>
definition coeff_rings :: "nat \<Rightarrow> padic_alg_cl set set" where
  "coeff_rings l = {R. \<exists>S K. finite S \<and>
     K = \<Inter>{F. padic_rat l \<union> S \<subseteq> F \<and> (\<forall>x\<in>F. \<forall>y\<in>F. x - y \<in> F \<and> x * y \<in> F \<and> inverse x \<in> F)} \<and>
     (\<forall>g\<in>Gp l. g ` K = K) \<and> R = K \<inter> padic_integers l}"

text \<open>Lean \<open>\<forall>\<^sub>F O : CoeffRing l in atTop, P O\<close>.\<close>
definition eventually_coeff_ring :: "nat \<Rightarrow> (padic_alg_cl set \<Rightarrow> bool) \<Rightarrow> bool" where
  "eventually_coeff_ring l P \<longleftrightarrow> (\<exists>R\<^sub>0\<in>coeff_rings l. \<forall>R\<in>coeff_rings l. R\<^sub>0 \<subseteq> R \<longrightarrow> P R)"

text \<open>Lean \<open>ellVal x\<close>: \<open>-log\<^sub>l \<parallel>x\<parallel>\<close> in \<open>[0, \<infinity>]\<close>; \<open>\<infinity>\<close> at 0 and 0 for \<open>\<parallel>x\<parallel> \<ge> 1\<close>.\<close>
definition ell_val :: "nat \<Rightarrow> padic_alg_cl \<Rightarrow> ennreal" where
  "ell_val l x = (if padic_norm l x = 0 then \<infinity> else ennreal (- log (real l) (padic_norm l x)))"

text \<open>Lean class \<open>PadicIso l\<close> / the second component of \<open>PrimePadicIso\<close>: a ring isomorphism
  \<open>\<iota> : \<complex> \<simeq> PadicAlgCl l\<close>. (The type does not record \<open>l\<close>.)\<close>
definition padic_iso :: "(complex \<Rightarrow> padic_alg_cl) \<Rightarrow> bool" where
  "padic_iso \<iota> \<longleftrightarrow> bij \<iota> \<and> (\<forall>x y. \<iota> (x + y) = \<iota> x + \<iota> y \<and> \<iota> (x * y) = \<iota> x * \<iota> y)"

text \<open>Lean \<open>PrimePadicIso = \<Sigma> l : Nat.Primes, \<complex> \<simeq>+* PadicAlgCl l\<close>.
  (* DUPLICATE-OF: New/Heights/Heights.lean *)\<close>
definition prime_padic_isos :: "(nat \<times> (complex \<Rightarrow> padic_alg_cl)) set" where
  "prime_padic_isos = {(l, \<iota>). prime l \<and> padic_iso \<iota>}"

text \<open>Continuity of a function on the subgroup \<open>G\<close> of \<open>gal\<close> with values in \<open>PadicAlgCl l\<close>.\<close>
definition gal_padic_continuous :: "nat \<Rightarrow> gal set \<Rightarrow> (gal \<Rightarrow> padic_alg_cl) \<Rightarrow> bool" where
  "gal_padic_continuous l G f \<longleftrightarrow>
     (\<forall>\<sigma>\<in>G. \<forall>\<epsilon>>0. \<exists>W. gal_nhds \<sigma> W \<and> (\<forall>\<tau>\<in>W \<inter> G. padic_norm l (f \<tau> - f \<sigma>) < \<epsilon>))"

text \<open>
  Lean \<open>cycChar \<Omega> l\<close> (also \<open>cycCharIn O \<Omega> l\<close>, composed with \<open>\<int>\<^sub>l \<rightarrow> O\<close>): the l-adic cyclotomic
  character, with values in \<open>\<int>\<^sub>l\<^sup>\<times> \<subseteq> PadicAlgCl l\<close>: \<open>\<sigma> \<zeta> = \<zeta>\<^bsup>\<chi>(\<sigma>)\<^esup>\<close> for the \<open>l\<close>-power roots of unity.
\<close>
definition cyc_char :: "nat \<Rightarrow> gal \<Rightarrow> padic_alg_cl" where
  "cyc_char l \<sigma> = (THE x. x \<in> padic_int l \<and>
     (\<forall>n a. padic_norm l (x - of_nat a) \<le> 1 / real l ^ n \<longrightarrow>
        (\<forall>w. w ^ (l ^ n) = 1 \<longrightarrow> gal_apply \<sigma> w = w ^ a)))"

text \<open>Lean \<open>cycInv l E \<Lambda>\<close>: the inverse of the cyclotomic character (values read in
  \<open>PadicAlgCl l\<close>).\<close>
definition cyc_inv :: "nat \<Rightarrow> gal \<Rightarrow> padic_alg_cl" where
  "cyc_inv l \<sigma> = inverse (cyc_char l \<sigma>)"

text \<open>Lean \<open>cycCharMod \<Omega> N\<close>: the cyclotomic character modulo \<open>N\<close>; \<open>cycCharMod \<Omega> N \<sigma> = 1\<close> is
  stated as: \<open>\<sigma>\<close> fixes the \<open>N\<close>-th roots of unity.\<close>
definition cyc_char_mod_eq_one :: "nat \<Rightarrow> gal \<Rightarrow> bool" where
  "cyc_char_mod_eq_one N \<sigma> \<longleftrightarrow> (\<forall>w. w ^ N = 1 \<longrightarrow> gal_apply \<sigma> w = w)"

text \<open>Lean \<open>tateTwist l E \<Lambda> e\<close>: the character \<open>cyc\<^bsup>-e\<^esup>\<close> as a \<open>1 \<times> 1\<close> matrix.\<close>
definition tate_twist :: "nat \<Rightarrow> nat \<Rightarrow> gal \<Rightarrow> padic_alg_cl^unit^unit" where
  "tate_twist l e \<sigma> = mat (cyc_inv l \<sigma> ^ e)"

text \<open>
  Placeholder. Lean \<open>IsPlaceOver.tameGenerator (h : IsPlaceOver A w)\<close> : an element of
  \<open>inertiaGroup Gal(\<Omega>/E) A\<close>, a generator of tame inertia chosen by \<open>Classical.choose\<close>
  (Lib/ClassField/Local/ArtinMapAtPlace.lean). Arguments: \<open>E\<close>, \<open>A\<close>. AFP checked: none.
\<close>
consts tame_generator :: "complex set \<Rightarrow> complex set \<Rightarrow> gal"

text \<open>
  Placeholder. Lean \<open>IsFromU1 S I \<chi>\<close> for \<open>\<chi> : Gal(\<Omega>/E) \<rightarrow>* C\<close> (Lib/ClassField/Places/SelmerDefs.lean):
  \<open>\<chi>\<close> is locally constant and \<open>\<chi>(Art x) = \<eta>(x/x\<^bold>\<bar>)\<close> for a character \<open>\<eta>\<close> of finite ideles trivial on
  \<open>E\<^sup>\<times>\<close> and on ideles that off \<open>S \<union> S\<^bold>\<bar>\<close> are units and \<open>\<equiv> 1\<close> at the places of \<open>I\<close> outside \<open>S \<union> S\<^bold>\<bar>\<close>.
  Arguments: \<open>E\<close>, \<open>S\<close>, \<open>I\<close>, \<open>\<chi>\<close>. Needs ideles and the Artin map. AFP checked: none.
\<close>
consts is_from_U1 :: "complex set \<Rightarrow> complex set set \<Rightarrow> complex set set \<Rightarrow> (gal \<Rightarrow> 'c::monoid_mult) \<Rightarrow> bool"

section \<open>The field of the data\<close>

text \<open>
  Lean \<open>D.E\<close> (\<open>P.E s\<close>): the field \<open>E = K(\<zeta>)\<close>, \<open>K = \<rat>(\<surd>-d)\<close>, \<open>\<zeta>\<close> of order \<open>N\<^sub>1\<close>, with its embedding
  in \<open>\<Omega>\<close> (Lean instance \<open>UnramCMField D.E\<close>, through \<open>\<rat>(\<mu>\<^bsub>cond\<^esub>)\<close>).
  (* DUPLICATE-OF: New/Data/Different.lean *)
\<close>
definition (in grh_parameters) data_field :: "nat \<Rightarrow> complex set" where
  "data_field s = field_gen (insert (\<i> * of_real (sqrt (real d))) {w. w ^ N\<^sub>1 s = 1})"

abbreviation (in grh_data) E :: "complex set" where "E \<equiv> data_field s"

text \<open>Lean \<open>AbsGal D = Gal(\<Omega>/D.E)\<close> (New/Selmer/LevelPlacesChosen.lean).\<close>
abbreviation (in grh_data) abs_gal :: "gal set" where "abs_gal \<equiv> Gal E"

end
