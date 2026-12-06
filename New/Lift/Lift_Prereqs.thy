(*  Placeholder layer for the port of src/New/Lift (rank-free exponents for crystalline classes).
    Everything here stands for notions of src/Lib/PadicHodge (and a few of Lib/General) that have
    no Isabelle counterpart: Fontaine's period rings, Kummer charts, Galois lattices, Kisin
    modules. See notes/New_Curve_Columns_Lift.md, section New/Lift, for the list.

    Encoding. Lean's dependent families are replaced by one type each, with the indices erased:
    for instance \<open>ainf\<close> holds the elements of A_inf for every prime p, \<open>gal_elt\<close> the elements of every
    group \<Gamma>, \<open>amb\<close> the elements of every module W(C\<^sup>\<flat>) \<otimes> L. Carrier sets (\<open>ainf_ring p\<close>,
    \<open>gog_carrier G\<close>, \<open>ambient Y\<close>, \<dots>) say which elements belong to which index. The algebraic
    operations of these types are the type class operations (\<open>+\<close>, \<open>*\<close>, \<open>0\<close>, \<open>1\<close>, \<open>of_nat\<close>, \<dots>); the
    class instances are stated with \<open>sorry\<close>, like every proof of this port. Scalar actions are the
    polymorphic placeholder \<open>\<bullet>\<close>, canonical maps between the rings the polymorphic placeholder
    \<open>cast\<close>. A statement is meaningful only for elements of the carriers named in it. *)
theory Lift_Prereqs
  imports
    "HOL-Library.Log_Nat"
    "HOL-Library.Extended_Nat"
    "HOL-Computational_Algebra.Polynomial"
    "HOL-Computational_Algebra.Factorial_Ring"
    "HOL-Analysis.Abstract_Topology"
begin

section \<open>Placeholders: types\<close>

text \<open>Lean \<open>GroupOverGp p\<close> together with its prime: a prime \<open>p\<close> (class \<open>ThePrime p\<close>), a group
  \<open>\<Gamma>\<close> and a homomorphism \<open>j = toGp : \<Gamma> \<rightarrow> G\<^sub>p = Gal(\<rat>\<^sub>p-bar / \<rat>\<^sub>p)\<close> with open image. One value of this
  type is the whole triple.\<close>
typedecl group_over_gp

text \<open>Elements of the groups \<open>\<Gamma>\<close> (Lean \<open>Γ.G\<close>, any \<open>Γ : GroupOverGp p\<close>).\<close>
typedecl gal_elt

text \<open>Elements of \<open>G\<^sub>p\<close> (Lean \<open>Gp p = Gal(PadicAlgCl p/ℚ_[p])\<close>, any \<open>p\<close>).\<close>
typedecl gp_elt

text \<open>Elements of Lean \<open>Lift.FrobGroup Γ = Multiplicative ℤ × Γ\<close>.\<close>
typedecl frob_elt

text \<open>Lean \<open>Lift.KummerChart Γ\<close> together with \<open>p\<close> and \<open>\<Gamma>\<close>: a chart (a \<open>\<Lambda>\<close>-algebra map
  \<open>\<Lambda>[[X]] \<rightarrow> A\<^sub>i\<^sub>n\<^sub>f\<close>, \<open>\<Lambda> = W(\<bbbF>\<^bsub>p^f\<^esub>)\<close>, with image \<open>S\<close>, \<open>z\<close> the image of \<open>X\<close>, Eisenstein element \<open>E\<close>
  of degree \<open>e\<close>) and a subgroup \<open>\<Gamma>'\<close> of \<open>\<Gamma>\<close> of index prime to \<open>p\<close> fixing \<open>\<Lambda>\<close> and \<open>\<theta>(z)\<close>.\<close>
typedecl kummer_chart

text \<open>Elements of Lean \<open>Lift.KummerChart.Letter = (flatFq k.f)ˣ\<close>: units of the field with \<open>p^f\<close>
  elements inside \<open>O\<^sup>\<flat>\<close>.\<close>
typedecl letter

text \<open>Elements of \<open>A\<^sub>i\<^sub>n\<^sub>f = W(O\<^sup>\<flat>)\<close> (Lean \<open>Ainf\<close>); of \<open>W(C\<^sup>\<flat>)\<close> (Lean \<open>WittCFlat\<close>); of \<open>B\<^sub>d\<^sub>R\<close> (Lean
  \<open>BdR\<close>); of \<open>\<int>\<^sub>p\<close> (Mathlib \<open>ℤ_[p]\<close>); of the algebraic closure of \<open>\<rat>\<^sub>p\<close> (Lean \<open>PadicAlgCl p\<close>); of
  \<open>O\<^sup>\<flat>\<close> (Lean \<open>OFlat\<close>).\<close>
typedecl ainf
typedecl witt_cflat
typedecl bdr
typedecl zp
typedecl qpbar
typedecl oflat

text \<open>A coefficient ring: Lean \<open>(O : Type) [CommRing O] [Algebra ℤ_[p] O]\<close>, as one object; and the
  elements of such rings.\<close>
typedecl coef_ring
typedecl coef

text \<open>The \<open>\<int>\<^sub>p\<close>-algebra maps \<open>O \<rightarrow> \<complex>\<^sub>p\<close> (Lean \<open>O →ₐ[ℤ_[p]] ℂ_[p]\<close>), for all coefficient rings.\<close>
typedecl coef_emb

text \<open>Elements of the underlying modules of Galois lattices (Lean \<open>GalLattice.Carrier\<close>).\<close>
typedecl lat_elt

text \<open>Elements of the modules \<open>W(C\<^sup>\<flat>) \<otimes>\<^bsub>\<int>\<^sub>p\<^esub> T\<close> (Lean \<open>Lift.DiagTensor T\<close>, \<open>JumpLattice.Ambient\<close>).\<close>
typedecl amb

text \<open>Lean \<open>Lift.Pairing Y L\<close>, for all lattices \<open>Y\<close>, \<open>L\<close>: a pairing of \<open>Y\<close> and \<open>L\<close> modulo \<open>p^m\<close>, that
  is an \<open>O\<close>-linear \<open>\<psi>: Y \<otimes> L \<rightarrow> O(1)\<close> with \<open>g\<psi> - \<psi> = p^m c(g)\<close> for a crystalline cocycle \<open>c\<close>
  (\<open>thirdClass\<close>), and a \<open>\<int>\<^sub>p\<close>-linear \<open>f: O \<rightarrow> \<int>\<^sub>p\<close> (\<open>toZp\<close>).\<close>
typedecl pairing

text \<open>The algebraic structure of these types (Lean: the instances \<open>CommRing Ainf\<close>,
  \<open>CommRing WittCFlat\<close>, \<open>Field BdR\<close>, \<open>CommRing ℤ_[p]\<close>, \<open>Field (PadicAlgCl p)\<close>, \<open>CommRing O\<close>,
  \<open>Group Γ\<close>, \<open>Group (FrobGroup Γ)\<close>, \<open>Group (Gp p)\<close>, \<open>AddCommGroup\<close> on lattices and on
  \<open>DiagTensor\<close>).\<close>
instance ainf :: comm_ring_1 sorry
instance witt_cflat :: "{comm_ring_1,inverse}" sorry
instance bdr :: field sorry
instance zp :: comm_ring_1 sorry
instance qpbar :: field sorry
instance oflat :: comm_ring_1 sorry
instance coef :: comm_ring_1 sorry
instance gal_elt :: "{monoid_mult,inverse}" sorry
instance gp_elt :: "{monoid_mult,inverse}" sorry
instance frob_elt :: "{monoid_mult,inverse}" sorry
instance lat_elt :: ab_group_add sorry
instance amb :: ab_group_add sorry

section \<open>Placeholders: scalar actions and canonical maps\<close>

text \<open>
  Lean \<open>•\<close> (\<open>HSMul.hSMul\<close>), at the instances used in New/Lift:
  \<^item> \<open>witt_cflat\<close>, \<open>ainf\<close>, \<open>zp\<close> on \<open>amb\<close>: the module structures of \<open>DiagTensor\<close> (\<open>ainf\<close> and \<open>zp\<close> act
    through \<open>W(C\<^sup>\<flat>)\<close>);
  \<^item> \<open>frob_elt\<close> on \<open>amb\<close>: \<open>(n, g)(w \<otimes> t) = \<phi>\<^sup>n j(g) w \<otimes> \<rho>(g) t\<close>; \<open>frob_elt\<close> on \<open>ainf\<close> and on
    \<open>witt_cflat\<close>: \<open>(n, g) a = \<phi>\<^sup>n j(g) a\<close>; \<open>frob_elt\<close> on \<open>bdr\<close>: the action of \<open>\<Gamma>\<close> through \<open>j\<close> (used for
    elements of \<open>galMonoid\<close> only);
  \<^item> \<open>gp_elt\<close> on \<open>ainf\<close>, \<open>bdr\<close>, \<open>qpbar\<close>: the Galois actions of \<open>G\<^sub>p\<close>;
  \<^item> \<open>coef\<close>, \<open>zp\<close> on \<open>lat_elt\<close>: the module structures of a lattice.
\<close>
consts smul :: "'a \<Rightarrow> 'b \<Rightarrow> 'b"  (infixr \<open>\<bullet>\<close> 75)

text \<open>
  Lean coercions and \<open>algebraMap\<close>, at the instances used in New/Lift: \<open>ainf \<Rightarrow> witt_cflat\<close>
  (\<open>A\<^sub>i\<^sub>n\<^sub>f \<subseteq> W(C\<^sup>\<flat>)\<close>), \<open>zp \<Rightarrow> coef\<close>, \<open>zp \<Rightarrow> ainf\<close>, \<open>zp \<Rightarrow> witt_cflat\<close> (structure maps of
  \<open>\<int>\<^sub>p\<close>-algebras), \<open>coef \<Rightarrow> lat_elt\<close> (elements of \<open>O\<close> as elements of the lattices with carrier \<open>O\<close>),
  \<open>(gal_elt \<Rightarrow> lat_elt) \<Rightarrow> lat_elt\<close> (cocycles as elements of the lattice \<open>Z\<^sub>f(L)\<close>).
\<close>
consts cast :: "'a \<Rightarrow> 'b"

section \<open>Placeholders: groups over \<open>G\<^sub>p\<close> and period rings\<close>

text \<open>The prime of a group over \<open>G\<^sub>p\<close> (Lean: the index \<open>p\<close>), its set of elements, and the
  homomorphism \<open>j\<close> (Lean \<open>OverGp.toGp : Γ →* Gp p\<close>).\<close>
consts gog_prime :: "group_over_gp \<Rightarrow> nat"
consts gog_carrier :: "group_over_gp \<Rightarrow> gal_elt set"
consts to_gp :: "group_over_gp \<Rightarrow> gal_elt \<Rightarrow> gp_elt"

text \<open>The carriers of \<open>G\<^sub>p\<close>, \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>, \<open>\<int>\<^sub>p\<close>, \<open>B\<^sub>d\<^sub>R\<^sup>+\<close> for the prime \<open>p\<close> (Lean \<open>Gp p\<close>, \<open>Ainf\<close>, \<open>ℤ_[p]\<close>,
  \<open>BdRPlus\<close> as a subring of \<open>BdR\<close>).\<close>
consts gp_group :: "nat \<Rightarrow> gp_elt set"
consts ainf_ring :: "nat \<Rightarrow> ainf set"
consts zp_ring :: "nat \<Rightarrow> zp set"
consts bdr_plus :: "nat \<Rightarrow> bdr set"

text \<open>Lean \<open>IsOpenEmbedding Γ.overGp.toGp\<close> for a topology on \<open>\<Gamma>\<close>: \<open>j\<close> is an open embedding into
  \<open>G\<^sub>p\<close> with its Krull topology.\<close>
consts is_open_embedding_to_gp :: "group_over_gp \<Rightarrow> gal_elt topology \<Rightarrow> bool"

text \<open>Lean \<open>IsWeilPair (s : Gp p) m\<close>: \<open>s\<close> acts on the residue field of the integers of \<open>\<rat>\<^sub>p\<close>-bar as
  \<open>x \<mapsto> x^(1/p^m)\<close>; \<open>m = 0\<close> means inertia. Arguments: \<open>p\<close>, \<open>s\<close>, \<open>m\<close>.\<close>
consts is_weil_pair :: "nat \<Rightarrow> gp_elt \<Rightarrow> nat \<Rightarrow> bool"

text \<open>Lean \<open>χ : Γ →* ℤ_[p]ˣ\<close>: the \<open>p\<close>-adic cyclotomic character of \<open>\<Gamma>\<close> (through \<open>j\<close>), with values
  read in \<open>\<int>\<^sub>p\<close>.\<close>
consts cyclo_char :: "group_over_gp \<Rightarrow> gal_elt \<Rightarrow> zp"

text \<open>Lean \<open>FrobGroup.φ = (1, 1)\<close>, \<open>FrobGroup.inr : Γ →* FrobGroup Γ\<close>, \<open>FrobGroup.snd\<close>.\<close>
consts frob_phi :: frob_elt  (\<open>\<phi>\<close>)
consts frob_inr :: "gal_elt \<Rightarrow> frob_elt"
consts frob_snd :: "frob_elt \<Rightarrow> gal_elt"

text \<open>Lean \<open>tau : Ainf\<close>: the element \<open>\<tau> = [\<epsilon>^(1/p)] - 1\<close> of \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>, for the prime \<open>p\<close>.\<close>
consts tau :: "nat \<Rightarrow> ainf"

text \<open>Lean \<open>hodgeFil n = BdRPlus ∙ tⁿ\<close>: the step \<open>t\<^sup>n B\<^sub>d\<^sub>R\<^sup>+\<close> of the filtration of \<open>B\<^sub>d\<^sub>R\<close>, for the prime
  \<open>p\<close>.\<close>
consts hodge_fil :: "nat \<Rightarrow> int \<Rightarrow> bdr set"

text \<open>Lean \<open>phiInvToBdR a : Ainf →+* BdR\<close>: \<open>\<phi>\<^bsup>-a\<^esup>\<close> followed by the structure map.\<close>
consts phi_inv_to_bdr :: "nat \<Rightarrow> ainf \<Rightarrow> bdr"

text \<open>Lean \<open>theta : Ainf →+* OC\<close> (Fontaine's \<open>\<theta>\<close>), followed by the inclusion of \<open>O\<^sub>C\<close> in the field
  \<open>\<complex>\<^sub>p\<close>; the latter is represented inside \<open>bdr\<close>-free statements only through the constants below.\<close>

text \<open>Lean \<open>WittVector.coeff 0\<close> on \<open>W(\<bbbF>\<^bsub>p^f\<^esub>) \<subseteq> A\<^sub>i\<^sub>n\<^sub>f\<close>: the zeroth Witt component, in \<open>O\<^sup>\<flat>\<close>.\<close>
consts witt_coeff0 :: "ainf \<Rightarrow> oflat"

text \<open>Lean \<open>FixesLambda f (g : Gp p)\<close>: \<open>g\<close> fixes \<open>\<Lambda> = W(\<bbbF>\<^bsub>p^f\<^esub>)\<close> pointwise. Arguments \<open>p\<close>, \<open>f\<close>, \<open>g\<close>.\<close>
consts fixes_lambda :: "nat \<Rightarrow> nat \<Rightarrow> gp_elt \<Rightarrow> bool"

section \<open>Placeholders: Kummer charts\<close>

text \<open>The group over \<open>G\<^sub>p\<close> of a chart (Lean: the index \<open>Γ\<close> of \<open>KummerChart Γ\<close>).\<close>
consts kc_group :: "kummer_chart \<Rightarrow> group_over_gp"

text \<open>Lean \<open>Chart.f\<close> (as a natural number; a \<open>ℕ+\<close> in Lean) and \<open>Chart.e\<close>: residue degree and
  ramification index of the chart.\<close>
consts kc_f :: "kummer_chart \<Rightarrow> nat"
consts kc_e :: "kummer_chart \<Rightarrow> nat"

text \<open>Lean \<open>Chart.S\<close> (the image of \<open>\<Lambda>[[X]]\<close>, a subring of \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>), \<open>Chart.z\<close>, \<open>Chart.E\<close> (elements of
  \<open>S\<close>, read in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>), and the image of \<open>\<Lambda> = W(\<bbbF>\<^bsub>p^f\<^esub>)\<close> (Lean \<open>WittFq k.f\<close>) in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>.\<close>
consts kc_S :: "kummer_chart \<Rightarrow> ainf set"
consts kc_z :: "kummer_chart \<Rightarrow> ainf"
consts kc_E :: "kummer_chart \<Rightarrow> ainf"
consts kc_Lambda :: "kummer_chart \<Rightarrow> ainf set"

text \<open>Lean \<open>KummerChart.Γ'\<close>: the subgroup of \<open>\<Gamma>\<close> of the chart.\<close>
consts kc_Gamma' :: "kummer_chart \<Rightarrow> gal_elt set"

text \<open>Lean \<open>Chart.frobE n = φⁿ(E)\<close>, an element of \<open>S\<close>.\<close>
consts frobE :: "kummer_chart \<Rightarrow> nat \<Rightarrow> ainf"

text \<open>Lean \<open>Chart.coord₀ : Ainf →ₗ[S] S\<close>: the coordinate of 1 in an adic basis of \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> over \<open>S\<close>.\<close>
consts coord\<^sub>0 :: "kummer_chart \<Rightarrow> ainf \<Rightarrow> ainf"

text \<open>Lean \<open>KummerChart.valueField a\<close>: the subfield \<open>\<K>\<^sub>a\<close> of \<open>B\<^sub>d\<^sub>R\<close> generated by the
  \<open>phiInvToBdR a s\<close>, \<open>s \<in> S\<close>; and the image in \<open>B\<^sub>d\<^sub>R\<close> of Lean \<open>localFieldOf k.Γ'\<close>, the subfield of
  \<open>\<rat>\<^sub>p\<close>-bar fixed by \<open>j(\<Gamma>')\<close>.\<close>
consts value_field :: "kummer_chart \<Rightarrow> nat \<Rightarrow> bdr set"
consts local_field_bdr :: "kummer_chart \<Rightarrow> bdr set"

text \<open>The set of letters of a chart (Lean: the type \<open>Letter\<close>), the permutation \<open>i \<mapsto> i^p\<close> (Lean
  \<open>letterFrob\<close>).\<close>
consts letters :: "kummer_chart \<Rightarrow> letter set"
consts letter_frob :: "kummer_chart \<Rightarrow> letter \<Rightarrow> letter"

section \<open>Placeholders: coefficient rings and lattices\<close>

text \<open>The set of elements of a coefficient ring. Lean class \<open>PadicIntegerRing O p\<close>: \<open>O\<close> is the
  integer ring of a finite extension of \<open>\<rat>\<^sub>p\<close>.\<close>
consts ring_carrier :: "coef_ring \<Rightarrow> coef set"
consts padic_integer_ring :: "nat \<Rightarrow> coef_ring \<Rightarrow> bool"

text \<open>Lean \<open>Module.length O (O ⧸ Ideal.span {a})\<close>, in \<open>\<nat>\<^sub>\<infinity>\<close>.\<close>
consts quot_length :: "coef_ring \<Rightarrow> coef \<Rightarrow> enat"

text \<open>For a chart \<open>k\<close>, a coefficient ring \<open>O\<close> with element \<open>\<zeta>\<close> and a letter \<open>i\<close>: the set of algebra
  maps \<open>g: O \<rightarrow> \<complex>\<^sub>p\<close> with \<open>g(\<zeta>) = \<theta>(\<omega>(i))\<close> (Lean
  \<open>{g | g ζ = ↑(theta (k.letterTeich i))}\<close>, \<open>\<omega> = letterTeich\<close> the Teichm\"uller lift); and the set
  of all algebra maps \<open>O \<rightarrow> \<complex>\<^sub>p\<close>.\<close>
consts embs_above :: "kummer_chart \<Rightarrow> coef_ring \<Rightarrow> coef \<Rightarrow> letter \<Rightarrow> coef_emb set"
consts embs :: "nat \<Rightarrow> coef_ring \<Rightarrow> coef_emb set"

text \<open>Lean \<open>letterTeich : Letter →* k.S\<close>, read in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>.\<close>
consts letter_teich :: "kummer_chart \<Rightarrow> letter \<Rightarrow> ainf"

text \<open>
  Lean structure \<open>Lift.GalLattice O Γ\<close>: a finite free \<open>O\<close>-module with an \<open>O\<close>-linear representation
  \<open>\<rho>\<close> of \<open>\<Gamma>\<close>. Here: coefficient ring, group, set of elements, action; the module operations are
  those of \<open>lat_elt\<close>. \<open>is_gal_lattice\<close> stands for the remaining fields (finite, free, \<open>\<rho>\<close> a
  representation).
\<close>
datatype gal_lattice = Gal_Lattice (gl_ring: coef_ring) (gl_group: group_over_gp)
  (gl_carrier: "lat_elt set") (gl_rho: "gal_elt \<Rightarrow> lat_elt \<Rightarrow> lat_elt")

consts is_gal_lattice :: "gal_lattice \<Rightarrow> bool"

text \<open>Lean \<open>Module.finrank O L\<close>.\<close>
consts gl_rank :: "gal_lattice \<Rightarrow> nat"

text \<open>Constructions of lattices.
  \<^item> \<open>gl_ext Y C \<alpha>\<close>: Lean \<open>⟨_, extensionRep α⟩\<close>, the extension of the trivial module \<open>C\<close> by \<open>Y\<close>
    along \<open>\<alpha>: C \<rightarrow> Z\<^sub>f(Y)\<close>, on \<open>Y \<times> C\<close> with \<open>g(x, e) = (g x + \<alpha>(e)(g), e)\<close>; pairs are written
    \<open>lat_pair\<close>, with projections \<open>lat_fst\<close>, \<open>lat_snd\<close>.
  \<^item> \<open>gl_tensor Y L\<close>: Lean \<open>GalLattice.tensor\<close>, \<open>Y \<otimes>\<^sub>O L\<close> with the diagonal action; pure tensors
    are written \<open>lat_tmul\<close>.
  \<^item> \<open>gl_tate_dual L\<close>: Lean \<open>GalLattice.tateDual\<close>, \<open>Hom\<^sub>O(L, O(1))\<close>; \<open>lat_apply f x\<close> is the value
    of such a homomorphism (an element of \<open>O\<close>).
  \<^item> \<open>gl_unit O G\<close>, \<open>gl_tate O G\<close>: Lean \<open>⟨O, 1⟩\<close> and \<open>⟨O, actionRep O O χ⟩\<close>, the module \<open>O\<close> with
    trivial action and with action through the cyclotomic character; elements \<open>cast o\<close>.
  \<^item> \<open>gl_cocycles L\<close>: Lean \<open>⟨crysCocycles L.ρ, 1⟩\<close>, the module \<open>Z\<^sub>f(L)\<close> with trivial action;
    elements \<open>cast c\<close>.\<close>
consts gl_ext :: "gal_lattice \<Rightarrow> gal_lattice \<Rightarrow> (lat_elt \<Rightarrow> gal_elt \<Rightarrow> lat_elt) \<Rightarrow> gal_lattice"
consts lat_pair :: "lat_elt \<Rightarrow> lat_elt \<Rightarrow> lat_elt"
consts lat_fst :: "lat_elt \<Rightarrow> lat_elt"
consts lat_snd :: "lat_elt \<Rightarrow> lat_elt"
consts gl_tensor :: "gal_lattice \<Rightarrow> gal_lattice \<Rightarrow> gal_lattice"
consts lat_tmul :: "lat_elt \<Rightarrow> lat_elt \<Rightarrow> lat_elt"
consts gl_tate_dual :: "gal_lattice \<Rightarrow> gal_lattice"
consts lat_apply :: "lat_elt \<Rightarrow> lat_elt \<Rightarrow> coef"
consts gl_unit :: "coef_ring \<Rightarrow> group_over_gp \<Rightarrow> gal_lattice"
consts gl_tate :: "coef_ring \<Rightarrow> group_over_gp \<Rightarrow> gal_lattice"
consts gl_cocycles :: "gal_lattice \<Rightarrow> gal_lattice"

text \<open>The lattice \<open>C\<close> with trivial action (Lean \<open>⟨S.C, 1⟩\<close>).\<close>
definition gl_triv :: "gal_lattice \<Rightarrow> gal_lattice" where
  "gl_triv C = Gal_Lattice (gl_ring C) (gl_group C) (gl_carrier C) (\<lambda>_ x. x)"

text \<open>Lean \<open>crysCocycles L.ρ\<close>: \<open>Z\<^sub>f(L)\<close>, the maps \<open>c: \<Gamma> \<rightarrow> L\<close> such that some \<open>y \<in> B \<otimes> L\<close> has
  \<open>1 \<otimes> c(g) = g y - y\<close> for all \<open>g\<close>; for \<open>L\<close> free over \<open>\<int>\<^sub>p\<close>, the crystalline cocycles.\<close>
consts crys_cocycles :: "gal_lattice \<Rightarrow> (gal_elt \<Rightarrow> lat_elt) set"

text \<open>Lean \<open>jump L.ρ γ u\<close>: the multiplicity of the Hodge--Tate jump \<open>u\<close> of \<open>L\<close> at the embedding
  \<open>\<gamma>\<close>.\<close>
consts jump :: "gal_lattice \<Rightarrow> coef_emb \<Rightarrow> int \<Rightarrow> nat"

text \<open>Lean \<open>Lift.InClass F K U Y\<close>: \<open>Y\<close> is admissible for periods fixed both near 1 and
  \<open>F\<close>-almost everywhere (\<open>F\<close> a filter on \<open>\<Gamma>\<close>), has jumps in \<open>U(g)\<close> at each embedding \<open>g\<close>, and \<open>Q\<close>
  kills \<open>(s, 0)\<close> whenever \<open>K(s, Q)\<close> and \<open>j(s)\<close> is in inertia.\<close>
consts in_class ::
  "gal_elt filter \<Rightarrow> (gal_elt \<Rightarrow> coef poly \<Rightarrow> bool) \<Rightarrow> (coef_emb \<Rightarrow> int set) \<Rightarrow> gal_lattice \<Rightarrow> bool"

text \<open>Lean \<open>IsKilledBy L.ρ s m P\<close>: \<open>L\<close> is potentially crystalline and \<open>P(\<beta>\<^bsub>s,m\<^esub>) = 0\<close> on \<open>B \<otimes> L\<close>,
  \<open>\<beta>\<^bsub>s,m\<^esub> = linearFrob\<close>.\<close>
consts is_killed_by :: "gal_lattice \<Rightarrow> gal_elt \<Rightarrow> nat \<Rightarrow> coef poly \<Rightarrow> bool"

text \<open>Lean \<open>aeval (linearFrob L.ρ s m) q = 0\<close> for \<open>q \<in> \<int>\<^sub>p[X]\<close>, in the \<open>B\<close>-linear endomorphisms of
  \<open>B \<otimes> L\<close> (\<open>B = Bcris\<close>).\<close>
consts aeval_linear_frob_eq_zero :: "gal_lattice \<Rightarrow> gal_elt \<Rightarrow> nat \<Rightarrow> zp poly \<Rightarrow> bool"

text \<open>Lean \<open>relLength S T = Module.length A (S ⧸ T.submoduleOf S)\<close> for submodules \<open>S\<close>, \<open>T\<close> of an
  \<open>A\<close>-module, in \<open>\<nat>\<^sub>\<infinity>\<close>. The first argument is the set of scalars \<open>A\<close>.\<close>
consts rel_length :: "'r set \<Rightarrow> 'm set \<Rightarrow> 'm set \<Rightarrow> enat"

section \<open>Placeholders: pairings\<close>

text \<open>\<open>is_pairing Y L P\<close>: \<open>P\<close> is a pairing of the lattices \<open>Y\<close> and \<open>L\<close> (Lean \<open>P : Pairing Y L\<close>).\<close>
consts is_pairing :: "gal_lattice \<Rightarrow> gal_lattice \<Rightarrow> pairing \<Rightarrow> bool"

text \<open>Lean \<open>Pairing.thirdClass\<close>: the crystalline cocycle \<open>c\<close> of \<open>P\<close>, with values in
  \<open>(Y \<otimes> L)\<^sup>\<or>(1)\<close>.\<close>
consts third_class :: "pairing \<Rightarrow> gal_elt \<Rightarrow> lat_elt"

text \<open>Lean \<open>Pairing.CupBounds a c\<close> (for a topology on \<open>\<Gamma>\<close>): the cup product
  \<open>(g, h) \<mapsto> b(a(g), g c(h))\<close>, \<open>b\<close> the pairing modulo \<open>p^m\<close> of \<open>P\<close> and \<open>\<int>/p^m(1) \<subseteq> \<rat>\<^sub>p\<close>-bar\<open>\<^sup>\<times>\<close>, is the
  coboundary of a continuous cochain \<open>\<Gamma> \<rightarrow> \<rat>\<^sub>p\<close>-bar\<open>\<^sup>\<times>\<close>.\<close>
consts cup_bounds ::
  "gal_elt topology \<Rightarrow> pairing \<Rightarrow> (gal_elt \<Rightarrow> lat_elt) \<Rightarrow> (gal_elt \<Rightarrow> lat_elt) \<Rightarrow> bool"

text \<open>Lean \<open>DiagTensor.pair P.modPairing\<close> (\<open>Pairing.wittPairing\<close>): the \<open>W(C\<^sup>\<flat>)\<close>-bilinear extension
  of the pairing \<open>Y \<times> L \<rightarrow> \<int>/p^m(1)\<close> of \<open>P\<close>, with values in \<open>W(C\<^sup>\<flat>) \<otimes> \<int>/p^m(1)\<close>.\<close>
consts pairing_witt :: "pairing \<Rightarrow> amb \<Rightarrow> amb \<Rightarrow> amb"

text \<open>Lean \<open>smallPart m\<close>: the \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-submodule \<open>W(\<mm>\<^sup>\<flat>)\<cdot>(1 \<otimes> 1)\<close> of \<open>W(C\<^sup>\<flat>) \<otimes> \<int>/p^m(1)\<close>, for the modulus
  \<open>p^m\<close> of the pairing \<open>P\<close>.\<close>
consts small_part :: "pairing \<Rightarrow> amb set"

text \<open>Lean \<open>DiagTensor.map (mkQ _ ∘ₗ P.toZp)\<close>: the map \<open>W(C\<^sup>\<flat>) \<otimes> O(1) \<rightarrow> W(C\<^sup>\<flat>) \<otimes> \<int>/p^m(1)\<close> induced by
  the functional \<open>f: O \<rightarrow> \<int>\<^sub>p\<close> of \<open>P\<close> followed by reduction modulo \<open>p^m\<close>.\<close>
consts pairing_reduce :: "pairing \<Rightarrow> amb \<Rightarrow> amb"

text \<open>Lean \<open>Pairing.thirdPairing\<close>: the \<open>O\<close>-valued pairing \<open>((\<lambda>, o), t) \<mapsto> (p^m \<lambda> + o \<psi>)(t)\<close> of the
  extension of \<open>O\<close> by \<open>(Y \<otimes> L)\<^sup>\<or>(1)\<close> with \<open>Y \<otimes> L\<close>.\<close>
consts third_pairing :: "pairing \<Rightarrow> lat_elt \<Rightarrow> lat_elt \<Rightarrow> lat_elt"

section \<open>Placeholders: the modules \<open>W(C\<^sup>\<flat>) \<otimes> L\<close>\<close>

text \<open>Lean \<open>DiagTensor (.of (overZp L.ρ))\<close>: the set of elements of \<open>W(C\<^sup>\<flat>) \<otimes>\<^bsub>\<int>\<^sub>p\<^esub> L\<close>; and
  \<open>DiagTensor.mk a t = a \<otimes> t\<close>.\<close>
consts ambient :: "gal_lattice \<Rightarrow> amb set"
consts amb_mk :: "witt_cflat \<Rightarrow> lat_elt \<Rightarrow> amb"

text \<open>Lean \<open>DiagTensor.map F\<close> (\<open>JumpLattice.wittMap\<close>): the map \<open>1 \<otimes> F\<close> for a linear map \<open>F\<close> of
  lattices.\<close>
consts witt_map :: "(lat_elt \<Rightarrow> lat_elt) \<Rightarrow> amb \<Rightarrow> amb"

text \<open>Lean \<open>DiagTensor.pair b\<close> (\<open>JumpLattice.wittPairing\<close>): the \<open>W(C\<^sup>\<flat>)\<close>-bilinear extension of a
  bilinear map of lattices.\<close>
consts witt_pair :: "(lat_elt \<Rightarrow> lat_elt \<Rightarrow> lat_elt) \<Rightarrow> amb \<Rightarrow> amb \<Rightarrow> amb"

text \<open>Lean \<open>saturateBy M P\<close>: the \<open>x\<close> with \<open>r x \<in> P\<close> for some \<open>r \<in> M\<close>.\<close>
definition saturate_by :: "'r set \<Rightarrow> 'm set \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "saturate_by M X P = {x \<in> X. \<exists>r \<in> M. r \<bullet> x \<in> P}"

text \<open>\<open>submodule_on R X Q\<close>: \<open>Q\<close> is a submodule of the module with elements \<open>X\<close> and scalars \<open>R\<close>
  (Lean: \<open>Q : Submodule R X\<close>).\<close>
definition submodule_on :: "'r set \<Rightarrow> 'm::ab_group_add set \<Rightarrow> 'm set \<Rightarrow> bool" where
  "submodule_on R X Q \<longleftrightarrow>
     Q \<subseteq> X \<and> 0 \<in> Q \<and> (\<forall>x\<in>Q. \<forall>y\<in>Q. x + y \<in> Q) \<and> (\<forall>r\<in>R. \<forall>x\<in>Q. r \<bullet> x \<in> Q)"

section \<open>Elementary notions of Lib, defined\<close>

text \<open>The prime of a chart.\<close>
definition kc_prime :: "kummer_chart \<Rightarrow> nat" where
  "kc_prime k = gog_prime (kc_group k)"

text \<open>Lean \<open>padicValNat p n\<close> and \<open>padicValInt p n\<close> (both 0 at \<open>n = 0\<close> and for \<open>p = 1\<close>).\<close>
abbreviation padic_val_nat :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "padic_val_nat p n \<equiv> multiplicity p n"
abbreviation padic_val_int :: "nat \<Rightarrow> int \<Rightarrow> nat" where
  "padic_val_int p n \<equiv> multiplicity p (nat \<bar>n\<bar>)"

text \<open>Lean \<open>Nat.log b n\<close> (0 if \<open>b \<le> 1\<close> or \<open>n < b\<close>).\<close>
abbreviation nat_log :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "nat_log b n \<equiv> floorlog b n - 1"

text \<open>Lean \<open>KummerChart.differentExp\<close>: \<open>d = 0\<close> if the index \<open>e\<close> of the chart is 1, and
  \<open>d = v\<^sub>p(e) + 1\<close> otherwise.\<close>
definition different_exp :: "kummer_chart \<Rightarrow> nat" where
  "different_exp k = (if kc_e k = 1 then 0 else padic_val_nat (kc_prime k) (kc_e k) + 1)"

text \<open>Lean \<open>KummerChart.IsUnramified\<close>: \<open>E = z + p\<close>, the index \<open>e\<close> is 1, and \<open>d = 0\<close>.\<close>
definition is_unramified :: "kummer_chart \<Rightarrow> bool" where
  "is_unramified k \<longleftrightarrow>
     kc_E k = kc_z k + of_nat (kc_prime k) \<and> kc_e k = 1 \<and> different_exp k = 0"

text \<open>Lean \<open>KummerChart.galMonoid\<close>: the elements \<open>(0, g)\<close> of \<open>\<int> \<times> \<Gamma>\<close> with \<open>g \<in> \<Gamma>'\<close>.\<close>
definition gal_monoid :: "kummer_chart \<Rightarrow> frob_elt set" where
  "gal_monoid k = frob_inr ` kc_Gamma' k"

text \<open>Lean \<open>KummerChart.zTau\<close>: the element \<open>\<delta> = z \<tau>\<close> of \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>. Lean \<open>zTauUnit\<close>, \<open>frobEUnit a\<close>: the
  images of \<open>z \<tau>\<close> and of \<open>\<phi>\<^sup>a(E)\<close> in \<open>W(C\<^sup>\<flat>)\<close>, where they are units.\<close>
definition zTau :: "kummer_chart \<Rightarrow> ainf" where
  "zTau k = tau (kc_prime k) * kc_z k"

definition zTau_unit :: "kummer_chart \<Rightarrow> witt_cflat" where
  "zTau_unit k = cast (zTau k)"

definition frobE_unit :: "kummer_chart \<Rightarrow> nat \<Rightarrow> witt_cflat" where
  "frobE_unit k a = cast (frobE k a)"

text \<open>Lean \<open>Letter.stepBack a i = (letterFrob ^ a)⁻¹ i\<close>: the letter \<open>a\<close> steps before \<open>i\<close>.\<close>
definition step_back :: "kummer_chart \<Rightarrow> nat \<Rightarrow> letter \<Rightarrow> letter" where
  "step_back k a i = (THE j. j \<in> letters k \<and> (letter_frob k ^^ a) j = i)"

text \<open>Lean \<open>stdExponent l a u\<close>: 0 for \<open>a < l\<close> and \<open>-u\<close> for \<open>a \<ge> l\<close>.\<close>
definition std_exponent :: "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where
  "std_exponent l a u = (if a < l then 0 else - u)"

text \<open>
  Lean structure \<open>KummerChart.Coeffs\<close>: a coefficient ring \<open>O\<close>, the integer ring of a finite
  extension of \<open>\<rat>\<^sub>p\<close>, with an element \<open>\<zeta>\<close> satisfying \<open>\<zeta>^(p^f - 1) = 1\<close> (\<open>p^f - 1\<close> is the number of
  letters). Here: a pair \<open>(O, \<zeta>)\<close> and a predicate.
\<close>
type_synonym coeffs = "coef_ring \<times> coef"

definition is_coeffs :: "kummer_chart \<Rightarrow> coeffs \<Rightarrow> bool" where
  "is_coeffs k R \<longleftrightarrow>
     padic_integer_ring (kc_prime k) (fst R) \<and> snd R \<in> ring_carrier (fst R) \<and>
     snd R ^ card (letters k) = 1"

text \<open>
  Lean structure \<open>KummerChart.JumpLattice O\<close>: a lattice \<open>Y\<close>, crystalline over \<open>\<Gamma>'\<close>, with finite
  sets \<open>U\<^sub>i\<close> of integers containing its jumps at every embedding \<open>\<gamma>\<close> of \<open>O\<close> with
  \<open>\<gamma>(\<zeta>) = \<theta>(\<omega>(i))\<close>, for each letter \<open>i\<close>. The chart and the coefficients are stored in the value.
\<close>
datatype jump_lattice = Jump_Lattice (jl_chart: kummer_chart) (jl_coeffs: coeffs)
  (jl_gal: gal_lattice) (jl_U: "letter \<Rightarrow> int set") (jl_emb_jumps: "coef_emb \<Rightarrow> int set")

definition is_jump_lattice :: "jump_lattice \<Rightarrow> bool" where
  "is_jump_lattice L \<longleftrightarrow>
     is_coeffs (jl_chart L) (jl_coeffs L) \<and> is_gal_lattice (jl_gal L) \<and>
     gl_ring (jl_gal L) = fst (jl_coeffs L) \<and> gl_group (jl_gal L) = kc_group (jl_chart L) \<and>
     (\<forall>i. finite (jl_U L i)) \<and> (\<forall>g. finite (jl_emb_jumps L g)) \<and>
     in_class (principal (kc_Gamma' (jl_chart L))) (\<lambda>_ _. False) (jl_emb_jumps L) (jl_gal L) \<and>
     (\<forall>i \<in> letters (jl_chart L).
        \<forall>g \<in> embs_above (jl_chart L) (fst (jl_coeffs L)) (snd (jl_coeffs L)) i.
          jl_emb_jumps L g \<subseteq> jl_U L i)"

section \<open>Placeholders: Kisin modules of a jump lattice\<close>

text \<open>Lean \<open>JumpLattice.Ambient\<close>.\<close>
abbreviation jl_ambient :: "jump_lattice \<Rightarrow> amb set" where
  "jl_ambient L \<equiv> ambient (jl_gal L)"

text \<open>Lean \<open>JumpLattice.ainfLattice\<close>: the \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-submodule of \<open>W(C\<^sup>\<flat>) \<otimes> L\<close> spanned by the
  \<open>1 \<otimes> y\<close>.\<close>
consts ainf_lattice :: "jump_lattice \<Rightarrow> amb set"

text \<open>Lean \<open>JumpLattice.Functional = L.Ambient →ₗ[Ainf] BdR\<close>, as functions; and
  \<open>JumpLattice.forms\<close>: the functionals \<open>\<mu>\<close> that are \<open>\<Gamma>'\<close>-equivariant on \<open>1 \<otimes> L\<close>,
  \<open>\<mu>(1 \<otimes> g t) = g \<mu>(1 \<otimes> t)\<close>.\<close>
consts functionals :: "jump_lattice \<Rightarrow> (amb \<Rightarrow> bdr) set"
consts forms :: "jump_lattice \<Rightarrow> (amb \<Rightarrow> bdr) set"

text \<open>Lean \<open>JumpLattice.formsOfType i u\<close>: the forms sending the projection of \<open>1 \<otimes> L\<close> to the
  letter \<open>i\<close> into \<open>t\<^bsup>-u\<^esup> B\<^sub>d\<^sub>R\<^sup>+\<close>.\<close>
consts forms_of_type :: "jump_lattice \<Rightarrow> letter \<Rightarrow> int \<Rightarrow> (amb \<Rightarrow> bdr) set"

text \<open>Lean \<open>JumpLattice.valueAt a μ = μ ∘ φ\<^bsup>-a\<^esup>\<close>.\<close>
consts value_at :: "jump_lattice \<Rightarrow> nat \<Rightarrow> (amb \<Rightarrow> bdr) \<Rightarrow> amb \<Rightarrow> bdr"

text \<open>Lean \<open>JumpLattice.kisinAinf\<close>: the \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-module \<open>M\<close> of the \<open>x \<in> A\<^sub>i\<^sub>n\<^sub>f[1/\<tau>] \<otimes> L\<close> with
  \<open>\<mu>(\<phi>\<^sup>n x) \<in> B\<^sub>d\<^sub>R\<^sup>+\<close> for all \<open>n \<ge> 1\<close> and all forms \<open>\<mu>\<close>. \<open>frobKisinAinf l\<close>: \<open>\<phi>\<^sup>l(M)\<close>. \<open>kisinLocAinf\<close>:
  \<open>M\<close> with all \<open>\<phi>\<^sup>a E\<close> inverted. \<open>valueFieldPoints Q\<close>: the \<open>S\<close>-module of \<open>x \<in> Q\<close> with
  \<open>\<mu>(x) \<in> \<K>\<^sub>0\<close> for every form \<open>\<mu>\<close>. \<open>kisinModule = valueFieldPoints kisinAinf\<close> (the Kisin module
  \<open>N\<close>), \<open>kisinLoc = valueFieldPoints kisinLocAinf\<close> (\<open>\<N>\<close>: \<open>N\<close> with all \<open>\<phi>\<^sup>a E\<close> inverted).\<close>
consts kisin_ainf :: "jump_lattice \<Rightarrow> amb set"
consts frob_kisin_ainf :: "jump_lattice \<Rightarrow> nat \<Rightarrow> amb set"
consts kisin_loc_ainf :: "jump_lattice \<Rightarrow> amb set"
consts value_field_points :: "jump_lattice \<Rightarrow> amb set \<Rightarrow> amb set"

definition kisin_module :: "jump_lattice \<Rightarrow> amb set" where
  "kisin_module L = value_field_points L (kisin_ainf L)"

definition kisin_loc :: "jump_lattice \<Rightarrow> amb set" where
  "kisin_loc L = value_field_points L (kisin_loc_ainf L)"

text \<open>Lean \<open>JumpLattice.letterPart i\<close>: the \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-submodule of \<open>W(C\<^sup>\<flat>) \<otimes> L\<close> on which \<open>\<zeta>\<close> acts as
  the Teichm\"uller lift \<open>\<omega>(i)\<close>; \<open>letterProj i\<close>: the projector \<open>q\<inverse> \<Sum>\<^bsub>n<q\<^esub> (\<omega>(i)\<inverse> \<zeta>)\<^sup>n\<close> to it.\<close>
consts letter_part :: "jump_lattice \<Rightarrow> letter \<Rightarrow> amb set"
consts letter_proj :: "jump_lattice \<Rightarrow> letter \<Rightarrow> amb \<Rightarrow> amb"

text \<open>Lean \<open>JumpLattice.fracSpan\<close>: the \<open>x\<close> that some non-zero element of \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> multiplies into
  the \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-span of \<open>1 \<otimes> L\<close>.\<close>
consts frac_span :: "jump_lattice \<Rightarrow> amb set"

text \<open>Lean \<open>JumpLattice.jumpMultiplicity i u\<close>: the total multiplicity of the jump \<open>u\<close> of \<open>L\<close> over
  the embeddings above the letter \<open>i\<close>.\<close>
definition jump_multiplicity :: "jump_lattice \<Rightarrow> letter \<Rightarrow> int \<Rightarrow> nat" where
  "jump_multiplicity L i u =
     (\<Sum>\<gamma> \<in> embs_above (jl_chart L) (fst (jl_coeffs L)) (snd (jl_coeffs L)) i. jump (jl_gal L) \<gamma> u)"

text \<open>Lean \<open>JumpLattice.Hom L L' = L.ρ.IntertwiningMap L'.ρ\<close>: the \<open>\<Gamma>\<close>-equivariant \<open>O\<close>-linear
  maps, as functions.\<close>
definition jl_hom :: "jump_lattice \<Rightarrow> jump_lattice \<Rightarrow> (lat_elt \<Rightarrow> lat_elt) \<Rightarrow> bool" where
  "jl_hom L L' F \<longleftrightarrow>
     (\<forall>x \<in> gl_carrier (jl_gal L). F x \<in> gl_carrier (jl_gal L')) \<and>
     (\<forall>x \<in> gl_carrier (jl_gal L). \<forall>y \<in> gl_carrier (jl_gal L). F (x + y) = F x + F y) \<and>
     (\<forall>c \<in> ring_carrier (fst (jl_coeffs L)). \<forall>x \<in> gl_carrier (jl_gal L). F (c \<bullet> x) = c \<bullet> F x) \<and>
     (\<forall>g \<in> gog_carrier (kc_group (jl_chart L)). \<forall>x \<in> gl_carrier (jl_gal L).
        F (gl_rho (jl_gal L) g x) = gl_rho (jl_gal L') g (F x))"

section \<open>Auxiliary notions and contexts\<close>

text \<open>Divisibility in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> for the prime \<open>p\<close>.\<close>
definition ainf_dvd :: "nat \<Rightarrow> ainf \<Rightarrow> ainf \<Rightarrow> bool" where
  "ainf_dvd p a b \<longleftrightarrow> (\<exists>c \<in> ainf_ring p. b = a * c)"

text \<open>\<open>W\<close> is a \<open>B\<^sub>d\<^sub>R\<^sup>+\<close>-submodule of \<open>B\<^sub>d\<^sub>R\<close> (Lean \<open>W : Submodule BdRPlus BdR\<close>).\<close>
definition bdr_plus_submodule :: "nat \<Rightarrow> bdr set \<Rightarrow> bool" where
  "bdr_plus_submodule p W \<longleftrightarrow>
     0 \<in> W \<and> (\<forall>x\<in>W. \<forall>y\<in>W. x + y \<in> W) \<and> (\<forall>r \<in> bdr_plus p. \<forall>x\<in>W. r * x \<in> W)"

text \<open>\<open>r\<close> is additive and \<open>R\<close>-linear from the submodule \<open>X\<close> into \<open>Y\<close>.\<close>
definition linear_on :: "'r set \<Rightarrow> 'm::ab_group_add set \<Rightarrow> 'n::ab_group_add set \<Rightarrow> ('m \<Rightarrow> 'n) \<Rightarrow> bool"
  where
  "linear_on R X Y f \<longleftrightarrow>
     (\<forall>x\<in>X. f x \<in> Y) \<and> (\<forall>x\<in>X. \<forall>y\<in>X. f (x + y) = f x + f y) \<and>
     (\<forall>r\<in>R. \<forall>x\<in>X. f (r \<bullet> x) = r \<bullet> f x)"

text \<open>The submodule spanned by a set (Lean \<open>Submodule.span\<close>), inside the module with elements
  \<open>X\<close> and scalars \<open>R\<close>.\<close>
definition span_on :: "'r set \<Rightarrow> 'm::ab_group_add set \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "span_on R X A = \<Inter>{Q. submodule_on R X Q \<and> A \<subseteq> Q}"

text \<open>
  Context of the Lean variables \<open>{p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O}
  {L : JumpLattice O}\<close>: the chart and the prime are read off the lattice.
\<close>
locale jump_lat =
  fixes L :: jump_lattice
  assumes jump_lattice: "is_jump_lattice L"
begin

abbreviation k :: kummer_chart where "k \<equiv> jl_chart L"
abbreviation p :: nat where "p \<equiv> kc_prime k"
abbreviation Ainf :: "ainf set" where "Ainf \<equiv> ainf_ring p"
abbreviation Zp :: "zp set" where "Zp \<equiv> zp_ring p"
abbreviation amb :: "amb set" where "amb \<equiv> jl_ambient L"

end

text \<open>A second lattice datum over the same chart and coefficients (Lean
  \<open>L' : JumpLattice O\<close>).\<close>
definition same_base :: "jump_lattice \<Rightarrow> jump_lattice \<Rightarrow> bool" where
  "same_base L L' \<longleftrightarrow>
     is_jump_lattice L' \<and> jl_chart L' = jl_chart L \<and> jl_coeffs L' = jl_coeffs L"

end
