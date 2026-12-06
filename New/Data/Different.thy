(*  Port of New/Data/Different.lean, the part after the elementary one in Parameters.thy: the
    fields K = \<rat>(\<surd>-d) and E = K(\<zeta>), the infinite places of E as a group, the dictionary between
    places, Galois elements and residue classes, roots of unity, the different of E and its
    purely imaginary generator.

    Model. K and E are subfields of \<complex>: K = \<rat>(i\<surd>d) (as in Lean) and E = K(\<zeta>) with
    \<zeta> = exp(2\<pi>i/N\<^sub>1). In Lean E is an abstract cyclotomic extension of K with a chosen K-embedding
    \<open>lift\<close> into \<complex>; here E is the image of \<open>lift\<close>, so \<open>lift\<close> is the inclusion, the chosen embedding
    \<Phi>\<^sub>v at a place v is the automorphism \<sigma>\<^sub>v of E over K (extended by 0 outside E), and \<open>star\<close> is
    complex conjugation. Places are residue classes modulo N\<^sub>1 as in Admissible_Data.thy: the place
    named by a has \<sigma>\<^sub>a \<zeta> = \<zeta>\<^sup>a. Elements of rings of integers are complex numbers; the coercions
    \<O> K \<rightarrow> \<O> E \<rightarrow> E \<rightarrow> \<complex> disappear. *)
theory Different
  imports Admissible_Data Number_Field_Prereqs
begin

section \<open>Notions from Mathlib and from Lib (unported), defined concretely\<close>

text \<open>
  Lean \<open>QuadField d\<close> (Lib/General/NumberTheory/QuadField.lean): the subfield \<open>\<rat>(i\<surd>d)\<close> of \<open>\<complex>\<close>;
  \<open>QuadField.sqrtNegD d\<close>: its generator \<open>\<surd>-d = i\<surd>d\<close> (also \<open>sqrtNegDInt\<close>, the same number as an
  integer of the field); \<open>QuadField.c\<^sub>0 d\<close>: the integer \<open>(1 + \<surd>-d)/2\<close>.
\<close>
definition sqrt_neg_d :: "nat \<Rightarrow> complex" where
  "sqrt_neg_d d = \<i> * of_real (sqrt (real d))"

definition quad_field :: "nat \<Rightarrow> complex set" where
  "quad_field d = {of_rat u + of_rat v * sqrt_neg_d d | u v :: rat. True}"

definition quad_c\<^sub>0 :: "nat \<Rightarrow> complex" where
  "quad_c\<^sub>0 d = (1 + sqrt_neg_d d) / 2"

text \<open>
  Mathlib \<open>Polynomial.cyclotomic n \<complex>\<close>: the product of \<open>X - w\<close> over the primitive \<open>n\<close>-th roots of
  unity \<open>w\<close> (\<open>1\<close> for \<open>n = 0\<close>), and \<open>Polynomial.cyclotomic n \<int>\<close>, the polynomial with integer
  coefficients that maps to it; \<open>cyclotomic n R\<close> is its image in \<open>R[X]\<close>.
\<close>
definition cyclotomic_poly :: "nat \<Rightarrow> complex poly" where
  "cyclotomic_poly n = (\<Prod>w\<in>primitive_roots n. [:- w, 1:])"

definition cyclotomic_int :: "nat \<Rightarrow> int poly" where
  "cyclotomic_int n = (THE p. map_poly of_int p = cyclotomic_poly n)"

text \<open>
  Lean \<open>cycloField n\<close> (Lib/ClassField/Places/CyclotomicCharacter.lean): the cyclotomic field
  \<open>\<rat>(\<zeta>\<^sub>n)\<close>, here as a subfield of \<open>\<complex>\<close>.
\<close>
definition cyclo_field :: "nat \<Rightarrow> complex set" where
  "cyclo_field n = ring_adjoin \<rat> (cis (2 * pi / real n))"

text \<open>Divisibility in the ring of integers of \<open>F\<close>.\<close>
definition int_dvd :: "complex set \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> bool" where
  "int_dvd F a b \<longleftrightarrow> (\<exists>u\<in>ring_ints F. b = a * u)"

section \<open>The fields \<open>K\<close> and \<open>E\<close>\<close>

context grh_parameters
begin

text \<open>Lean \<open>Parameters.K\<close>: the imaginary quadratic field \<open>K = \<rat>(i\<surd>d)\<close>, as a subfield of \<open>\<complex>\<close>.\<close>
definition K :: "complex set" where
  "K = quad_field d"

text \<open>
  Lean \<open>Parameters.E s\<close>: the field \<open>E = K(\<zeta>)\<close> obtained from \<open>K\<close> by adjoining a primitive root of
  unity \<open>\<zeta>\<close> of order \<open>N\<^sub>1 = 3\<^sup>c 2\<^sup>s N\<^sub>0\<close>. Here: the subfield of \<open>\<complex>\<close> generated over \<open>K\<close> by
  \<open>exp(2\<pi>i/N\<^sub>1)\<close>.
\<close>
definition E :: "nat \<Rightarrow> complex set" where
  "E s = {\<Sum>k<N\<^sub>1 s. a k * cis (2 * pi / real (N\<^sub>1 s)) ^ k | a. \<forall>k. a k \<in> K}"

text \<open>
  Lean: \<open>E\<close> derives \<open>Field\<close>, \<open>Algebra K\<close>, \<open>NumberField\<close> (and \<open>K\<close> is a number field).
\<close>
lemma number_field_K: "number_field K"
  sorry

lemma number_field_E: "number_field (E s)"
  sorry

lemma K_subset_E: "K \<subseteq> E s"
  sorry

text \<open>
  Lean \<open>Parameters.\<Phi> s\<close>: the infinite places of \<open>E\<close>; they carry the group structure of
  \<open>Gal(E/K)\<close>. This is \<^const>\<open>places\<close> in Admissible_Data.thy (classes modulo \<open>N\<^sub>1\<close>).
\<close>

text \<open>
  Lean \<open>Parameters.bigOmega s\<close>: the real number \<open>\<Omega> = exp(\<gamma> - Re L'/L(1, \<chi>\<^sub>K)) \<cdot> 2\<pi>/rd\<^sub>E\<close>, with
  \<open>\<gamma>\<close> Euler's constant and \<open>rd\<^sub>E\<close> the root discriminant of \<open>E\<close>.
\<close>
definition big_omega :: "nat \<Rightarrow> real" where
  "big_omega s = exp (chowla_selberg_const d) * (2 * pi / root_discr (E s))"

text \<open>
  Lean instance \<open>IsCyclotomicExtension {N\<^sub>1 s} K (E s)\<close>: \<open>E\<close> contains a primitive \<open>N\<^sub>1\<close>-th root
  of unity and is generated over \<open>K\<close> by the \<open>N\<^sub>1\<close>-th roots of unity.
\<close>
lemma is_cyclotomic_extension_E:
  "\<exists>z\<in>E s. z \<in> primitive_roots (N\<^sub>1 s) \<and> E s = ring_adjoin K z"
  sorry

text \<open>
  Lean \<open>Parameters.irreducible_cyclotomic\<close>: the \<open>N\<^sub>1\<close>-th cyclotomic polynomial is irreducible
  over \<open>K = \<rat>(\<surd>-d)\<close>: it has no factorisation into two non-constant polynomials with coefficients
  in \<open>K\<close>.
\<close>
lemma irreducible_cyclotomic:
  "(\<forall>k. coeff (cyclotomic_poly (N\<^sub>1 s)) k \<in> K) \<and> 0 < degree (cyclotomic_poly (N\<^sub>1 s)) \<and>
   \<not> (\<exists>p q. (\<forall>k. coeff p k \<in> K) \<and> (\<forall>k. coeff q k \<in> K) \<and> 0 < degree p \<and> 0 < degree q \<and>
        cyclotomic_poly (N\<^sub>1 s) = p * q)"
  sorry

text \<open>
  Lean \<open>Parameters.toCycloField\<close>: a chosen \<open>\<rat>\<close>-algebra embedding of \<open>E = K(\<zeta>)\<close>, \<open>\<zeta>\<close> of order
  \<open>N\<^sub>1\<close>, into the cyclotomic field \<open>\<rat>(\<zeta>\<^bsub>N\<^sub>1 d\<^esub>)\<close>.
\<close>
definition to_cyclo_field :: "nat \<Rightarrow> complex \<Rightarrow> complex" where
  "to_cyclo_field s = (SOME \<sigma>. \<sigma> \<in> field_homs \<rat> (E s) \<and> \<sigma> ` E s \<subseteq> cyclo_field (N\<^sub>1 s * d))"

text \<open>
  Lean instance \<open>IsAbelianGalois \<rat> (E s)\<close>: \<open>E/\<rat>\<close> is Galois (every complex embedding maps \<open>E\<close>
  onto itself) with abelian group.
\<close>
lemma is_abelian_galois_rat_E:
  "(\<forall>\<sigma>\<in>field_homs \<rat> (E s). \<sigma> ` E s = E s) \<and>
   (\<forall>\<sigma>\<in>field_homs \<rat> (E s). \<forall>\<tau>\<in>field_homs \<rat> (E s). \<forall>x\<in>E s. \<sigma> (\<tau> x) = \<tau> (\<sigma> x))"
  sorry

text \<open>Lean instance \<open>IsAbelianGalois K (E s)\<close>.\<close>
lemma is_abelian_galois_K_E:
  "(\<forall>\<sigma>\<in>field_homs K (E s). \<sigma> ` E s = E s) \<and>
   (\<forall>\<sigma>\<in>field_homs K (E s). \<forall>\<tau>\<in>field_homs K (E s). \<forall>x\<in>E s. \<sigma> (\<tau> x) = \<tau> (\<sigma> x))"
  sorry

text \<open>Lean instance \<open>IsTotallyComplex (E s)\<close>: no complex embedding of \<open>E\<close> is real.\<close>
lemma is_totally_complex_E: "\<forall>\<sigma>\<in>field_homs \<rat> (E s). \<not> \<sigma> ` E s \<subseteq> \<real>"
  sorry

text \<open>
  Lean \<open>Parameters.algHom_eq_of_mk_eq\<close>: two \<open>K\<close>-embeddings of \<open>E\<close> into \<open>\<complex>\<close> that define the same
  infinite place (the same absolute value) are equal.
\<close>
lemma alg_hom_eq_of_mk_eq:
  assumes "\<phi> \<in> field_homs K (E s)" "\<psi> \<in> field_homs K (E s)"
    and "\<And>x. x \<in> E s \<Longrightarrow> norm (\<phi> x) = norm (\<psi> x)"
  shows "\<phi> = \<psi>"
  sorry

text \<open>
  Lean instance \<open>CommGroup (P.\<Phi> s)\<close>: \<open>Gal(E/K)\<close> acts simply transitively on the infinite places,
  which makes them a commutative group. In the encoding by classes: the units modulo \<open>N\<^sub>1\<close> with
  \<^const>\<open>place_mult\<close>; the identity is the class \<open>1\<close>. The simply transitive action is
  \<open>gal_of_place_bij\<close> below.
\<close>
lemma comm_group_places:
  "comm_group \<lparr>carrier = places s, monoid.mult = place_mult s, one = 1\<rparr>"
  sorry

text \<open>The \<open>i\<close>-th power in the group of places.\<close>
definition place_pow :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "place_pow s \<sigma> i = \<sigma> ^ i mod N\<^sub>1 s"

text \<open>
  Lean \<open>Parameters.galOfPlace s\<close>: the isomorphism \<open>v \<mapsto> \<sigma>\<^sub>v\<close> from the group of infinite places of
  \<open>E\<close> to \<open>Gal(E/K)\<close>: the place named by \<open>a\<close> goes to the automorphism \<open>\<zeta> \<mapsto> \<zeta>\<^sup>a\<close>. Here \<open>\<sigma>\<^sub>v\<close> is a
  function on \<open>\<complex>\<close>, zero outside \<open>E\<close>; the two lemmas say that it is an isomorphism of groups onto
  the \<open>K\<close>-automorphisms of \<open>E\<close> (which, \<open>E/K\<close> being Galois, are the \<open>K\<close>-embeddings of \<open>E\<close> in \<open>\<complex>\<close>).
\<close>
definition gal_of_place :: "nat \<Rightarrow> nat \<Rightarrow> complex \<Rightarrow> complex" where
  "gal_of_place s v x =
     (if x \<in> E s then
        (THE y. \<exists>a. (\<forall>k. a k \<in> K) \<and> x = (\<Sum>k<N\<^sub>1 s. a k * cis (2 * pi / real (N\<^sub>1 s)) ^ k) \<and>
                    y = (\<Sum>k<N\<^sub>1 s. a k * cis (2 * pi / real (N\<^sub>1 s)) ^ (k * v)))
      else 0)"

lemma gal_of_place_bij: "bij_betw (gal_of_place s) (places s) (field_homs K (E s))"
  sorry

lemma gal_of_place_mult:
  assumes "v \<in> places s" "v' \<in> places s" "x \<in> E s"
  shows "gal_of_place s (place_mult s v v') x = gal_of_place s v (gal_of_place s v' x)"
  sorry

text \<open>
  Lean \<open>Parameters.placeMulEquiv s\<close>: the group isomorphism from the group \<open>\<Phi>\<close> of infinite places
  of \<open>E\<close> to \<open>(\<int>/N\<^sub>1)\<^sup>\<times>\<close>: the identification \<open>\<Phi> = Gal(E/K)\<close> followed by the cyclotomic character.
  With places encoded as classes it is the identity; its meaning is \<open>gal_of_place_zeta\<close> below.
\<close>
definition place_mul_equiv :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "place_mul_equiv s v = v"

text \<open>
  Lean \<open>Parameters.placeOfInt s \<nu>\<close> is \<^const>\<open>place_of_int\<close> in Admissible_Data.thy.

  Lean \<open>Parameters.placeClass (h : m \<bar> N\<^sub>1 s)\<close>: for a divisor \<open>m\<close> of \<open>N\<^sub>1\<close>, the homomorphism from
  the group of infinite places of \<open>E\<close>, identified with \<open>(\<int>/N\<^sub>1)\<^sup>\<times>\<close>, to \<open>(\<int>/m)\<^sup>\<times>\<close> given by reduction
  modulo \<open>m\<close>. Statements \<open>placeClass h \<sigma> = c\<close> are written as congruences
  \<open>[\<sigma> = c] (mod m)\<close>, as in Admissible_Data.thy.
\<close>
definition place_class :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "place_class m \<sigma> = \<sigma> mod m"

text \<open>Lean \<open>Parameters.\<zeta> s\<close>: a chosen primitive \<open>N\<^sub>1\<close>-th root of unity \<open>\<zeta>\<close> in \<open>E\<close>.\<close>
definition \<zeta> :: "nat \<Rightarrow> complex" where
  "\<zeta> s = cis (2 * pi / real (N\<^sub>1 s))"

text \<open>
  Lean instance \<open>CMType (P.E s)\<close>: the embeddings over \<open>K\<close>; \<open>\<Phi> v = lift \<circ> \<sigma>\<^sub>v\<close> is the chosen complex
  embedding of \<open>E\<close> that induces the place \<open>v\<close>. As \<open>lift\<close> is the inclusion, \<open>\<Phi> v\<close> is \<open>\<sigma>\<^sub>v\<close>. The value
  of the place \<open>v\<close> at \<open>x \<in> E\<close> (Lean \<open>v x\<close>) is \<open>norm (place_emb s v x)\<close>.
\<close>
definition place_emb :: "nat \<Rightarrow> nat \<Rightarrow> complex \<Rightarrow> complex" where
  "place_emb s v = gal_of_place s v"

text \<open>Lean \<open>Parameters.phi_algebraMap\<close>.\<close>
lemma phi_algebra_map:
  assumes "v \<in> places s" "x \<in> K"
  shows "place_emb s v x = x"
  sorry

end

text \<open>
  Lean \<open>Parameters.expand_pow_cyclotomic\<close>: for a prime \<open>p\<close> dividing \<open>N\<close>, the cyclotomic
  polynomials over any commutative ring satisfy \<open>\<Phi>\<^sub>N(X\<^bsup>p^k\<^esup>) = \<Phi>\<^bsub>N p^k\<^esub>(X)\<close>.
\<close>
lemma expand_pow_cyclotomic:
  fixes p N k :: nat
  assumes "prime p" "p dvd N"
  shows "pcompose (map_poly of_int (cyclotomic_int N)) (monom 1 (p ^ k)) =
           (map_poly of_int (cyclotomic_int (N * p ^ k)) :: 'a :: comm_ring_1 poly)"
  sorry

context grh_parameters
begin

text \<open>Lean \<open>Parameters.expand_towerDeg_cyclotomic\<close>.\<close>
lemma expand_tower_deg_cyclotomic:
  "pcompose (cyclotomic_poly N\<^sub>0) (monom 1 (tower_deg s)) = cyclotomic_poly (N\<^sub>1 s)"
  sorry

text \<open>
  Lean \<open>Parameters.card_infinitePlace_E\<close>: the number of infinite places of \<open>E\<close> is
  \<open>3\<^sup>c 2\<^sup>s \<phi>(N\<^sub>0)\<close>, where \<open>3\<^sup>c 2\<^sup>s\<close> is \<^const>\<open>tower_deg\<close> and \<open>\<phi>\<close> is Euler's totient function.
\<close>
lemma card_infinite_place_E: "card (places s) = tower_deg s * totient N\<^sub>0"
  sorry

text \<open>
  Lean \<open>Parameters.card_placeClass_eq\<close>: exactly \<open>N\<^sub>1/N\<^sub>0 = 3\<^sup>c 2\<^sup>s\<close> infinite places of \<open>E\<close>, read as
  elements of \<open>(\<int>/N\<^sub>1)\<^sup>\<times>\<close>, are congruent to 1 modulo \<open>N\<^sub>0\<close>.
\<close>
lemma card_place_class_eq: "card {v \<in> places s. [v = 1] (mod N\<^sub>0)} = tower_deg s"
  sorry

text \<open>
  Lean \<open>Parameters.isPrimitiveRoot_zeta\<close>: the chosen element \<open>\<zeta>\<close> of \<open>E\<close> is a primitive root of
  unity of order \<open>N\<^sub>1 = 3\<^sup>c 2\<^sup>s N\<^sub>0\<close>.
\<close>
lemma is_primitive_root_zeta: "\<zeta> s \<in> E s" "\<zeta> s \<in> primitive_roots (N\<^sub>1 s)"
  sorry

text \<open>Lean \<open>Parameters.phi_mul\<close>.\<close>
lemma phi_mul:
  assumes "v \<in> places s" "v' \<in> places s" "x \<in> E s"
  shows "place_emb s (place_mult s v v') x = place_emb s v (gal_of_place s v' x)"
  sorry

text \<open>Lean \<open>Parameters.star_\<zeta>\<close>.\<close>
lemma star_\<zeta>: "cnj (\<zeta> s) = inverse (\<zeta> s)"
  sorry

text \<open>Lean \<open>Parameters.galOfPlace_zeta\<close>.\<close>
lemma gal_of_place_zeta:
  assumes "v \<in> places s"
  shows "gal_of_place s v (\<zeta> s) = \<zeta> s ^ v"
  sorry

text \<open>
  Lean \<open>Parameters.two_pow_dvd_N\<^sub>1\<close>: for every natural number \<open>s\<close>, the power \<open>2\<^bsup>s+1\<^esup>\<close> divides
  \<open>N\<^sub>1 = 3\<^sup>c 2\<^sup>s N\<^sub>0\<close>.
\<close>
lemma two_pow_dvd_N\<^sub>1: "2 ^ (s + 1) dvd N\<^sub>1 s"
  sorry

text \<open>Lean \<open>Parameters.placeOfInt_pow\<close>.\<close>
lemma place_of_int_pow: "place_pow s (place_of_int s \<nu>) i = place_of_int s (\<nu> ^ i)"
  sorry

text \<open>Lean \<open>Parameters.placeClass_placeOfInt\<close>.\<close>
lemma place_class_place_of_int:
  assumes "coprime \<nu> (int N\<^sub>0)" "m dvd N\<^sub>1 s"
  shows "[int (place_of_int s \<nu>) = \<nu>] (mod int m)"
  sorry

text \<open>
  Lean \<open>Parameters.galOfPlace_placeOfInt_zeta\<close>: for an integer \<open>\<nu>\<close> prime to \<open>N\<^sub>0\<close>, the element of
  \<open>Gal(E/K)\<close> attached to the infinite place named by \<open>\<nu>\<close> sends the chosen primitive \<open>N\<^sub>1\<close>-th root
  of unity \<open>\<zeta>\<close> to \<open>\<zeta>\<^sup>\<nu>\<close>.
\<close>
lemma gal_of_place_place_of_int_zeta:
  assumes "coprime \<nu> (int N\<^sub>0)"
  shows "gal_of_place s (place_of_int s \<nu>) (\<zeta> s) = \<zeta> s powi \<nu>"
  sorry

text \<open>
  Lean \<open>Parameters.pow_d_ne_neg_one\<close>: no power \<open>d\<^sup>n\<close>, \<open>n \<ge> 0\<close>, is congruent to \<open>-1\<close> modulo \<open>N\<^sub>0\<close>.
\<close>
lemma pow_d_ne_neg_one: "\<not> [int d ^ n = - 1] (mod int N\<^sub>0)"
  sorry

text \<open>Lean \<open>Parameters.placeClass_placeOfInt_eq_neg_one\<close>.\<close>
lemma place_class_place_of_int_eq_neg_one:
  "[int (place_of_int s \<nu>) = - 1] (mod int N\<^sub>0) \<longleftrightarrow> [\<nu> = - 1] (mod int N\<^sub>0)"
  sorry

text \<open>
  Lean \<open>Parameters.placePerm s \<sigma>\<close>: for an automorphism \<open>\<sigma>\<close> of \<open>\<complex>\<close> fixing \<open>K\<close> pointwise, the
  permutation of the infinite places of \<open>E\<close> given by multiplication by the place of the embedding
  \<open>\<sigma> \<circ> \<Phi>\<^sub>1\<close>, that is, by the class \<open>a\<close> with \<open>\<sigma> \<zeta> = \<zeta>\<^sup>a\<close>.
\<close>
definition place_perm :: "nat \<Rightarrow> (complex \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat" where
  "place_perm s \<sigma> v = place_mult s (THE a. a \<in> places s \<and> \<sigma> (\<zeta> s) = \<zeta> s ^ a) v"

text \<open>
  Lean \<open>Parameters.placePerm_spec\<close>: let \<open>\<sigma>\<close> be a ring automorphism of \<open>\<complex>\<close> fixing \<open>K\<close> pointwise.
  For every infinite place \<open>v\<close> of \<open>E\<close> and \<open>x \<in> E\<close>, \<open>\<sigma>(\<Phi>\<^sub>v x) = \<Phi>\<^bsub>v'\<^esub> x\<close>, where \<open>\<Phi>\<^sub>v\<close> is the chosen
  embedding at \<open>v\<close> and \<open>v'\<close> the image of \<open>v\<close> under \<^const>\<open>place_perm\<close>.
\<close>
lemma place_perm_spec:
  assumes "\<sigma> \<in> complex_auts_over K" "v \<in> places s" "x \<in> E s"
  shows "\<sigma> (place_emb s v x) = place_emb s (place_perm s \<sigma> v) x"
  sorry

text \<open>
  Lean \<open>Parameters.exists_zeta_pow_eq\<close>: every root of unity \<open>y\<close> of \<open>E\<close> is a power \<open>\<zeta>\<^sup>k\<close>,
  \<open>k < N\<^sub>1\<close>, of the chosen primitive \<open>N\<^sub>1\<close>-th root of unity \<open>\<zeta>\<close>.
\<close>
lemma exists_zeta_pow_eq:
  assumes "y \<in> E s" "is_of_fin_order y"
  shows "\<exists>k<N\<^sub>1 s. \<zeta> s ^ k = y"
  sorry

text \<open>Lean \<open>Parameters.prod_phi_eq_norm\<close>.\<close>
lemma prod_phi_eq_norm:
  assumes "y \<in> E s"
  shows "(\<Prod>v\<in>places s. place_emb s v y) = field_norm K (E s) y"
  sorry

section \<open>The different of \<open>E\<close>\<close>

text \<open>
  Lean \<open>Parameters.zetaInt P s\<close>: the chosen primitive \<open>N\<^sub>1\<close>-th root of unity of \<open>E\<close>, regarded as an
  element of the ring of integers of \<open>E\<close>.
\<close>
abbreviation zeta_int :: "nat \<Rightarrow> complex" where
  "zeta_int \<equiv> \<zeta>"

text \<open>Lean \<open>Parameters.coe_zetaInt\<close> (\<open>rfl\<close> in Lean); here: \<open>\<zeta>\<close> is an integer of \<open>E\<close>.\<close>
lemma coe_zeta_int: "zeta_int s \<in> ring_ints (E s)"
  sorry

text \<open>Lean \<open>Parameters.isPrimitiveRoot_zetaInt\<close>.\<close>
lemma is_primitive_root_zeta_int: "zeta_int s \<in> primitive_roots (N\<^sub>1 s)"
  sorry

text \<open>
  Lean \<open>Parameters.c\<^sub>0InE P s\<close>: the image of \<open>c\<^sub>0 = (1 + \<surd>-d)/2\<close> under the inclusion of the ring of
  integers of \<open>K\<close> into that of \<open>E\<close>.
\<close>
definition c\<^sub>0_in_E :: "nat \<Rightarrow> complex" where
  "c\<^sub>0_in_E s = quad_c\<^sub>0 d"

text \<open>Lean \<open>Parameters.sqrtNegDInE P s\<close>: the element \<open>2 c\<^sub>0 - 1 = \<surd>-d\<close> of the ring of integers of \<open>E\<close>.\<close>
definition sqrt_neg_d_in_E :: "nat \<Rightarrow> complex" where
  "sqrt_neg_d_in_E s = sqrt_neg_d d"

text \<open>
  Lean \<open>Parameters.coe_sqrtNegDInE\<close>: the underlying element of \<open>E\<close> is the image of \<open>\<surd>-d \<in> K\<close>.
  Here the equality is the definition; what remains is that both \<open>c\<^sub>0\<close> and \<open>\<surd>-d\<close> are integers of
  \<open>E\<close> (implicit in the Lean types).
\<close>
lemma coe_sqrt_neg_d_in_E:
  "sqrt_neg_d_in_E s = sqrt_neg_d d" "sqrt_neg_d_in_E s \<in> ring_ints (E s)"
  "c\<^sub>0_in_E s \<in> ring_ints (E s)"
  sorry

text \<open>Lean \<open>Parameters.star_sqrtNegDInE\<close>.\<close>
lemma star_sqrt_neg_d_in_E: "cnj (sqrt_neg_d_in_E s) = - sqrt_neg_d_in_E s"
  sorry

text \<open>Lean \<open>Parameters.star_zetaInt_pow_mul\<close>.\<close>
lemma star_zeta_int_pow_mul: "cnj (zeta_int s) ^ c' * zeta_int s ^ c' = 1"
  sorry

text \<open>Lean \<open>Parameters.sqrtNegDInE_dvd\<close>: \<open>\<surd>-d\<close> divides \<open>d\<close> in \<open>\<O>\<^sub>E\<close>.\<close>
lemma sqrt_neg_d_in_E_dvd: "int_dvd (E s) (sqrt_neg_d_in_E s) (of_nat d)"
  sorry

text \<open>Lean \<open>Parameters.c\<^sub>0InE_mul_one_sub\<close>.\<close>
lemma c\<^sub>0_in_E_mul_one_sub: "c\<^sub>0_in_E s * (1 - c\<^sub>0_in_E s) = of_nat ((d + 1) div 4)"
  sorry

text \<open>Lean \<open>Parameters.star_c\<^sub>0InE\<close>.\<close>
lemma star_c\<^sub>0_in_E: "cnj (c\<^sub>0_in_E s) = 1 - c\<^sub>0_in_E s"
  sorry

text \<open>
  Lean instance \<open>StablyUnram (P.E s)\<close> (class in Lib/Adelic/Adeles/CoprimeValuation.lean): \<open>E\<close>
  contains a primitive root of unity of order 5040.
\<close>
lemma stably_unram_E: "\<exists>z\<in>E s. z \<in> primitive_roots 5040"
  sorry

text \<open>
  Lean \<open>Parameters.relDifferent_spec\<close>: let \<open>z \<in> \<O>\<^sub>E\<close> be a primitive \<open>N\<^sub>1\<close>-th root of unity and \<open>y\<close>
  the derivative of the \<open>N\<^sub>1\<close>-th cyclotomic polynomial at \<open>z\<close>. Then \<open>y\<close> divides \<open>N\<^sub>1\<close>, \<open>y\<close> generates
  the different of \<open>E/K\<close>, and \<open>\<O>\<^sub>E = \<O>\<^sub>K[z]\<close>.
\<close>
lemma rel_different_spec:
  assumes "z \<in> ring_ints (E s)" "z \<in> primitive_roots (N\<^sub>1 s)"
  defines "y \<equiv> poly (pderiv (cyclotomic_poly (N\<^sub>1 s))) z"
  shows "int_dvd (E s) y (of_nat (N\<^sub>1 s)) \<and> principal_ideal (E s) y = different_ideal K (E s) \<and>
         ring_adjoin (ring_ints K) z = ring_ints (E s)"
  sorry

text \<open>
  Lean \<open>Parameters.relDifferentGen P s\<close>: the integer \<open>P'(\<zeta>)\<close> of \<open>E\<close>, \<open>P\<close> the \<open>N\<^sub>1\<close>-th cyclotomic
  polynomial and \<open>\<zeta>\<close> the chosen root; it generates the different of \<open>E/K\<close>.
\<close>
definition rel_different_gen :: "nat \<Rightarrow> complex" where
  "rel_different_gen s = poly (pderiv (cyclotomic_poly (N\<^sub>1 s))) (zeta_int s)"

text \<open>Lean \<open>Parameters.relDifferentGen_dvd_N\<^sub>1\<close>.\<close>
lemma rel_different_gen_dvd_N\<^sub>1: "int_dvd (E s) (rel_different_gen s) (of_nat (N\<^sub>1 s))"
  sorry

text \<open>Lean \<open>Parameters.relDifferentGen_ne_zero\<close>.\<close>
lemma rel_different_gen_ne_zero: "rel_different_gen s \<noteq> 0"
  sorry

text \<open>Lean \<open>Parameters.different_eq_span_relDifferentGen_mul\<close>.\<close>
lemma different_eq_span_rel_different_gen_mul:
  "different_ideal \<rat> (E s) = principal_ideal (E s) (rel_different_gen s * sqrt_neg_d_in_E s)"
  sorry

text \<open>
  Lean \<open>Parameters.cycloConductor_mem_different\<close>: the integer \<open>N\<^sub>1 d\<close> lies in the different of
  \<open>E\<close> over \<open>\<rat>\<close>.
\<close>
lemma cyclo_conductor_mem_different: "of_nat (N\<^sub>1 s * d) \<in> different_ideal \<rat> (E s)"
  sorry

text \<open>Lean \<open>Parameters.exists_unit_mul_relDifferentGen_real\<close>.\<close>
lemma exists_unit_mul_rel_different_gen_real:
  "\<exists>u\<in>ring_ints (E s). cnj u * u = 1 \<and> cnj (u * rel_different_gen s) = u * rel_different_gen s"
  sorry

text \<open>
  Lean \<open>Parameters.\<varpi> P s\<close>: the integer \<open>\<varpi>\<^sub>E = c \<cdot> P'(\<zeta>) \<cdot> \<surd>-d\<close> of \<open>E\<close>, for a chosen \<open>c\<close> with
  \<open>c\<bar> c = 1\<close> and \<open>c \<cdot> P'(\<zeta>)\<close> real: a purely imaginary generator of the different of \<open>E\<close>.
\<close>
definition varpi :: "nat \<Rightarrow> complex" where
  "varpi s =
     (SOME u. u \<in> ring_ints (E s) \<and> cnj u * u = 1 \<and>
              cnj (u * rel_different_gen s) = u * rel_different_gen s) *
     (rel_different_gen s * sqrt_neg_d_in_E s)"

text \<open>
  Lean \<open>Parameters.star_\<varpi>\<close>: the integer \<open>\<varpi>\<^sub>E\<close> of \<open>E\<close> is purely imaginary: its complex conjugate is
  \<open>-\<varpi>\<^sub>E\<close>.
\<close>
lemma star_varpi: "cnj (varpi s) = - varpi s"
  sorry

text \<open>
  Lean \<open>Parameters.different_eq_span_varpi\<close>: the different of \<open>E\<close> over \<open>\<rat>\<close> is the principal ideal
  generated by \<open>\<varpi>\<^sub>E\<close>.
\<close>
lemma different_eq_span_varpi: "different_ideal \<rat> (E s) = principal_ideal (E s) (varpi s)"
  sorry

text \<open>
  Lean \<open>Parameters.prod_varpi_eq_rootDiscr_pow\<close>: the product of the absolute values of \<open>\<varpi>\<^sub>E\<close> over
  the infinite places of \<open>E\<close> equals \<open>rd\<^sub>E\<close> raised to the number of infinite places, \<open>rd\<^sub>E\<close> the root
  discriminant.
\<close>
lemma prod_varpi_eq_root_discr_pow:
  "(\<Prod>v\<in>places s. norm (place_emb s v (varpi s))) = root_discr (E s) ^ card (places s)"
  sorry

text \<open>Lean \<open>Parameters.infinitePlace_apply_varpi\<close>.\<close>
lemma infinite_place_apply_varpi:
  assumes "v \<in> places s"
  shows "norm (place_emb s v (varpi s)) = norm (place_emb s v (rel_different_gen s)) * sqrt (real d)"
  sorry

end

end
