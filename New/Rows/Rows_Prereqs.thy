(*  Prerequisites of the port of New/Rows (Lean: src/New/Rows/*.lean).

    This theory contains no Lean file of its own. It collects
    (1) elementary linear algebra over \<complex> relative to explicit carrier sets (definitions), and
    (2) placeholders (typedecl / consts, no axioms) for the notions of other Lean folders that the
        statements of New/Rows mention.

    Encoding of the dependent types of Lean at the level of the data D : Data P.
    The Lean types TameChar D, D.Twist, D.MFoldTwist, the spaces of automorphic forms, the group
    algebra \<complex>[\<GG>] etc. depend on the value D. Here each family of such types is ONE opaque type
    (e.g. \<open>grh_twist\<close>, \<open>grh_form\<close>) and the Lean type at D is a carrier set that depends on the tuple
    \<open>\<D>\<close> of the parameters of locale \<open>grh_data\<close> (e.g. \<open>twists \<D>\<close>). Lean quantifiers over such a type
    become bounded quantifiers. Lean submodules are sets; Lean linear maps are functions, their
    domain being named where it matters. *)
theory Rows_Prereqs
  imports "../Data/Admissible_Data" "HOL-Analysis.Analysis"
begin

section \<open>Complex linear algebra on carrier sets\<close>

text \<open>
  Scalar multiplication by complex numbers and the complex inner product (conjugate-linear in the
  first argument, as Mathlib's \<open>inner \<complex>\<close>), as unspecified overloaded constants: they play the role
  of Mathlib's instances \<open>Module \<complex> V\<close> and \<open>Inner \<complex> V\<close>. AFP candidates (not in the base session):
  \<open>Complex_Bounded_Operators.Complex_Vector_Spaces0.scaleC\<close> and
  \<open>Complex_Bounded_Operators.Complex_Inner_Product0.cinner\<close>.
\<close>
consts csmul :: "complex \<Rightarrow> 'a \<Rightarrow> 'a"  (infixr \<open>*\<^sub>C\<close> 75)
consts cinner :: "'a \<Rightarrow> 'a \<Rightarrow> complex"

text \<open>\<open>U\<close> is a complex vector space under \<open>+\<close>, \<open>0\<close>, \<open>-\<close> and \<^const>\<open>csmul\<close>.\<close>
definition cvector_space :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> bool" where
  "cvector_space U \<longleftrightarrow>
     0 \<in> U \<and> (\<forall>x\<in>U. \<forall>y\<in>U. x + y \<in> U \<and> x + y = y + x \<and> x - y = x + - y) \<and>
     (\<forall>x\<in>U. \<forall>y\<in>U. \<forall>z\<in>U. (x + y) + z = x + (y + z)) \<and>
     (\<forall>x\<in>U. 0 + x = x \<and> - x \<in> U \<and> x + - x = 0 \<and> 1 *\<^sub>C x = x) \<and>
     (\<forall>a. \<forall>x\<in>U. a *\<^sub>C x \<in> U) \<and>
     (\<forall>a b. \<forall>x\<in>U. (a * b) *\<^sub>C x = a *\<^sub>C b *\<^sub>C x \<and> (a + b) *\<^sub>C x = a *\<^sub>C x + b *\<^sub>C x) \<and>
     (\<forall>a. \<forall>x\<in>U. \<forall>y\<in>U. a *\<^sub>C (x + y) = a *\<^sub>C x + a *\<^sub>C y)"

text \<open>\<open>L\<close> is a linear subspace of the complex vector space \<open>U\<close> (Mathlib \<open>Submodule \<complex> U\<close>).\<close>
definition csubspace :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> 'a set \<Rightarrow> bool" where
  "csubspace U L \<longleftrightarrow> L \<subseteq> U \<and> 0 \<in> L \<and> (\<forall>x\<in>L. \<forall>y\<in>L. x + y \<in> L) \<and> (\<forall>a. \<forall>x\<in>L. a *\<^sub>C x \<in> L)"

text \<open>The linear span of a set (Mathlib \<open>Submodule.span \<complex>\<close>), inside a vector space.\<close>
inductive_set cspan :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> 'a set" for B where
  zero: "0 \<in> cspan B"
| add: "x \<in> cspan B \<Longrightarrow> b \<in> B \<Longrightarrow> x + a *\<^sub>C b \<in> cspan B"

text \<open>
  The dimension of a vector space (Mathlib \<open>Module.finrank \<complex>\<close>): the least size of a finite spanning
  set, and 0 if there is none.
\<close>
definition cfinite_dim :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> bool" where
  "cfinite_dim U \<longleftrightarrow> (\<exists>B. finite B \<and> B \<subseteq> U \<and> cspan B = U)"

definition cdim :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> nat" where
  "cdim U = (if cfinite_dim U then LEAST n. \<exists>B. finite B \<and> card B = n \<and> B \<subseteq> U \<and> cspan B = U else 0)"

text \<open>
  \<open>U\<close> is a complex inner product space under \<^const>\<open>cinner\<close> (Mathlib \<open>InnerProductSpace \<complex> U\<close>; the
  norm is \<open>\<surd>\<langle>x, x\<rangle>\<close>).
\<close>
definition cinner_space :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> bool" where
  "cinner_space U \<longleftrightarrow> cvector_space U \<and>
     (\<forall>x\<in>U. \<forall>y\<in>U. \<forall>z\<in>U. cinner x (y + z) = cinner x y + cinner x z) \<and>
     (\<forall>a. \<forall>x\<in>U. \<forall>y\<in>U. cinner x (a *\<^sub>C y) = a * cinner x y) \<and>
     (\<forall>x\<in>U. \<forall>y\<in>U. cinner y x = cnj (cinner x y)) \<and>
     (\<forall>x\<in>U. Im (cinner x x) = 0 \<and> 0 \<le> Re (cinner x x) \<and> (cinner x x = 0 \<longrightarrow> x = 0))"

text \<open>Finite-dimensional complex inner product spaces (hence complete).\<close>
definition fd_cinner_space :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> bool" where
  "fd_cinner_space U \<longleftrightarrow> cinner_space U \<and> cfinite_dim U"

text \<open>\<open>f\<close> restricts to a linear map from \<open>U\<close> to \<open>V\<close> (Mathlib \<open>U \<rightarrow>\<^sub>l[\<complex>] V\<close>).\<close>
definition clinear_on ::
  "'a::{zero,plus,minus,uminus} set \<Rightarrow> 'b::{zero,plus,minus,uminus} set \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "clinear_on U V f \<longleftrightarrow> (\<forall>x\<in>U. f x \<in> V) \<and> (\<forall>x\<in>U. \<forall>y\<in>U. f (x + y) = f x + f y) \<and>
     (\<forall>a. \<forall>x\<in>U. f (a *\<^sub>C x) = a *\<^sub>C f x)"

text \<open>
  The adjoint of a linear map \<open>f : U \<rightarrow> V\<close> of finite-dimensional inner product spaces (Mathlib
  \<open>LinearMap.adjoint\<close>): the linear map \<open>g : V \<rightarrow> U\<close> with \<open>\<langle>f x, y\<rangle> = \<langle>x, g y\<rangle>\<close>. Its values off \<open>V\<close>
  are unspecified.
\<close>
definition adjoint_on ::
  "'a::{zero,plus,minus,uminus} set \<Rightarrow> 'b::{zero,plus,minus,uminus} set \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> 'a" where
  "adjoint_on U V f = (SOME g. clinear_on V U g \<and> (\<forall>x\<in>U. \<forall>y\<in>V. cinner (f x) y = cinner x (g y)))"

text \<open>The orthogonal complement of \<open>L\<close> in \<open>V\<close> (Mathlib \<open>L\<^sup>\<bottom>\<close>).\<close>
definition orth_compl :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" where
  "orth_compl V L = {y \<in> V. \<forall>z\<in>L. cinner z y = 0}"

text \<open>
  The orthogonal projection onto the finite-dimensional subspace \<open>L\<close> (Mathlib
  \<open>Submodule.orthogonalProjectionOnto\<close>, \<open>starProjection\<close>).
\<close>
definition orth_proj :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> 'a \<Rightarrow> 'a" where
  "orth_proj L v = (THE p. p \<in> L \<and> (\<forall>z\<in>L. cinner z (v - p) = 0))"

text \<open>
  Placeholder. Mathlib \<open>LinearMap.det : (U \<rightarrow>\<^sub>l[\<complex>] U) \<rightarrow> \<complex>\<close>: the determinant of an endomorphism \<open>f\<close> of
  the finite-dimensional space \<open>U\<close> (1 if \<open>U\<close> is not finite-dimensional). Definable as the
  determinant of the matrix of \<open>f\<close> in a basis. AFP checked: \<open>Jordan_Normal_Form.Determinant.det\<close>
  is for matrices only; no basis-free determinant of an endomorphism of an abstract space.
\<close>
consts lin_det :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> complex"

text \<open>
  Lean \<open>LinearMap.normDet u\<close> for \<open>u : U \<rightarrow> V\<close>: the non-negative real number with
  \<open>normDet(u)\<^sup>2 = det(u\<^sup>* u)\<close> (the volume of \<open>u\<close>; 0 unless \<open>u\<close> is injective).
\<close>
definition norm_det ::
  "'a::{zero,plus,minus,uminus} set \<Rightarrow> 'b::{zero,plus,minus,uminus} set \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> real" where
  "norm_det U V u = sqrt (Re (lin_det U (adjoint_on U V u \<circ> u)))"

section \<open>Placeholders: heights\<close>

text \<open>
  Lean \<open>PrimePadicIso := \<Sigma> l : Nat.Primes, \<complex> \<simeq>+* PadicAlgCl l\<close> (New/Heights/Heights.lean): pairs of a
  prime \<open>l\<close> and a field isomorphism from \<open>\<complex>\<close> to the algebraic closure of \<open>\<rat>\<^sub>l\<close>.
  \<open>ppi_prime \<iota>\<close> is the prime \<open>\<iota>.1\<close>; \<open>ppi_norm \<iota> z\<close> is \<open>\<parallel>\<iota>.2 z\<parallel>\<close>, the \<open>l\<close>-adic absolute value of the
  image of \<open>z\<close>. AFP candidates for a definition: \<open>Padic_Field\<close> (\<open>\<rat>\<^sub>p\<close>, no algebraic closure).
\<close>
typedecl prime_padic_iso  (* DUPLICATE-OF: New/Heights/Heights.lean *)
consts ppi_prime :: "prime_padic_iso \<Rightarrow> nat"  (* DUPLICATE-OF: New/Heights/Heights.lean *)
consts ppi_norm :: "prime_padic_iso \<Rightarrow> complex \<Rightarrow> real"  (* DUPLICATE-OF: New/Heights/Heights.lean *)

text \<open>
  Lean \<open>HeightLe c y\<close> for \<open>y : PrimePadicIso \<rightarrow> \<complex>\<close> (New/Heights/Heights.lean): some \<open>H \<noteq> 0\<close> and reals
  \<open>\<alpha>\<close>, \<open>e\<^sub>l\<close> have \<open>|\<sigma> H| \<le> exp \<alpha>\<close> for all field automorphisms \<open>\<sigma>\<close> of \<open>\<complex>\<close>,
  \<open>|\<iota>(H y\<^sub>\<iota>)| \<le> exp e\<^sub>l\<close> for all \<open>\<iota>\<close> over \<open>l\<close>, and \<open>\<alpha> + \<Sum>\<^bsub>primes l < M\<^esub> e\<^sub>l \<le> c\<close> for all large \<open>M\<close>.
\<close>
consts height_le :: "real \<Rightarrow> (prime_padic_iso \<Rightarrow> complex) \<Rightarrow> bool"  (* DUPLICATE-OF: New/Heights/Heights.lean *)

text \<open>The field automorphisms of \<open>\<complex>\<close> (Lean: \<open>\<sigma> : \<complex> \<simeq>+* \<complex>\<close>).\<close>
definition complex_aut :: "(complex \<Rightarrow> complex) \<Rightarrow> bool" where
  "complex_aut \<sigma> \<longleftrightarrow> bij \<sigma> \<and> \<sigma> 1 = 1 \<and> (\<forall>x y. \<sigma> (x + y) = \<sigma> x + \<sigma> y \<and> \<sigma> (x * y) = \<sigma> x * \<sigma> y)"

section \<open>Placeholders: objects attached to the data\<close>

text \<open>The tuple of the parameters of locale \<^locale>\<open>grh_data\<close>; it stands for Lean's \<open>D : Data P\<close>
  (together with \<open>P\<close>) as an argument of placeholders.\<close>
type_synonym grh_data_tuple =
  "nat \<times> nat \<times> real \<times> real \<times> real \<times> nat \<times> nat \<times> nat \<times> nat set \<times> (nat \<Rightarrow> nat) \<times> complex"

abbreviation (in grh_data) \<D> :: grh_data_tuple where
  "\<D> \<equiv> (N\<^sub>0, d, logX, logB, logX\<^sub>1, s, m, r, thick, g, piG)"

text \<open>Lean \<open>Data.LiftIndex := Set.Icc 1 D.m\<close> (New/Seesaw/IndexTypes.lean): the indices of the lifts.\<close>
definition (in grh_data) lift_index :: "nat set" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "lift_index = {1..m}"

subsection \<open>Twists\<close>

text \<open>
  Lean \<open>Data.TameChar\<close> (New/Seesaw/IndexTypes.lean): a character of \<open>U(1)(\<bbbA>)\<close> of weight 0 with tame
  part supported on a finite set \<open>Q\<close> of places of norm prime to \<open>g N\<close>, \<open>Q\<close> disjoint from its
  conjugate. \<open>Data.Twist\<close> (same file): a tame character whose tame part is non-trivial at every
  place of \<open>Q\<close>. \<open>Data.MFoldTwist\<close> (New/Exchange/LValueRatio.lean): a twist whose tame part has
  \<open>\<psi>\<^sub>w\<^sup>n \<noteq> 1\<close> for \<open>w \<in> Q\<close>, \<open>1 \<le> n \<le> m\<close>. One opaque type with three carriers.
  Needs: Hecke characters of the CM field \<open>E\<close> (no Isabelle library; AFP checked: none).
\<close>
typedecl grh_twist
consts tame_chars :: "grh_data_tuple \<Rightarrow> grh_twist set"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
consts twists :: "grh_data_tuple \<Rightarrow> grh_twist set"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
consts mfold_twists :: "grh_data_tuple \<Rightarrow> grh_twist set"  (* DUPLICATE-OF: New/Exchange/LValueRatio.lean *)

text \<open>Lean \<open>1 : D.TameChar\<close> / \<open>Data.TameChar.one\<close>: the trivial tame character (\<open>Q = \<emptyset>\<close>).\<close>
consts twist_one :: "grh_data_tuple \<Rightarrow> grh_twist"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>Lean \<open>Data.TameChar.pow \<theta> n\<close> (New/Exchange/LValueRatio.lean): the tame character \<open>\<theta>\<^sup>n\<close>, with
  the same \<open>Q\<close>. For an m-fold twist and \<open>1 \<le> n \<le> m\<close> it is a twist (Lean \<open>Data.MFoldTwist.powTwist\<close>).\<close>
consts twist_pow :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> nat \<Rightarrow> grh_twist"  (* DUPLICATE-OF: New/Exchange/LValueRatio.lean *)

text \<open>Lean \<open>Data.TameChar.levelNorm \<theta>\<close> (New/Seesaw/IndexTypes.lean): the product of the norms of
  the places in the set \<open>Q\<close> of \<open>\<theta>\<close>.\<close>
consts level_norm :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> nat"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>Lean \<open>\<theta>.Q = \<emptyset>\<close> for a tame character \<open>\<theta>\<close>: its set of places is empty.\<close>
consts twist_Q_empty :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> bool"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>
  Lean \<open>Data.IsFitFamily \<theta>\<close> for \<open>\<theta> : PrimePadicIso \<rightarrow> D.MFoldTwist\<close> (New/Selmer/FitTwists.lean):
  \<open>Q\<^sub>\<iota>\<close> is prime to \<open>l\<close>, and for \<open>1 \<le> j \<le> m\<close>, at the twists \<open>\<theta>\<^sub>\<iota>\<^sup>j\<close>, the images of the good lifts and
  the rank-one lines have bounded denominators and the inverse ratios of ramified pairs have
  height at most \<open>x\<^sup>9\<^sup>9\<^sup>9\<close>.
\<close>
consts is_fit_family :: "grh_data_tuple \<Rightarrow> (prime_padic_iso \<Rightarrow> grh_twist) \<Rightarrow> bool"  (* DUPLICATE-OF: New/Selmer/FitTwists.lean *)

subsection \<open>Spaces of forms\<close>

text \<open>
  One opaque type for the vectors of all spaces of automorphic forms attached to the data
  (Lean: \<open>D.principalForms V\<close>, \<open>(D.auxPair \<theta> j).FormV\<close>, \<open>LevelPlaces.LevelForm \<dots>\<close>; these are
  spaces of functions on adelic unitary groups). The operations \<open>0\<close>, \<open>+\<close>, \<open>-\<close> are unspecified
  constants on it, as are \<^const>\<open>csmul\<close> and \<^const>\<open>cinner\<close> (the Petersson products of Lean).
  Needs: adelic unitary groups over \<open>E\<close> and algebraic automorphic forms (AFP checked: none;
  \<open>Modular_Forms\<close> covers classical modular forms on the upper half-plane only).
\<close>
typedecl grh_form
instance grh_form :: "{zero,plus,minus,uminus}" ..

text \<open>
  Lean \<open>Space E n s\<close> for \<open>E = D.E\<close> (Lib/Adelic): hermitian spaces over \<open>E\<close> with an adelic frame.
  \<open>space_W \<D> j\<close> is Lean \<open>D.spaceW j\<close>, the diagonal hermitian space \<open>W\<^sub>j\<close> of rank \<open>r\<close> with signs
  \<open>D.signsW j\<close>; \<open>space_Y \<D> j\<close> is Lean \<open>D.spaceY j\<close> (New/Trace/GoodIdempotent.lean).
\<close>
typedecl grh_space
consts space_W :: "grh_data_tuple \<Rightarrow> nat \<Rightarrow> grh_space"  (* DUPLICATE-OF: New/Trace/GoodIdempotent.lean *)
consts space_Y :: "grh_data_tuple \<Rightarrow> nat \<Rightarrow> grh_space"  (* DUPLICATE-OF: New/Trace/GoodIdempotent.lean *)

text \<open>
  Lean \<open>D.principalForms V\<close> (New/Trace/GoodIdempotent.lean): the space of forms on \<open>V\<close> of parameter
  \<open>\<sigma>\<close> fixed by the principal level at the chosen places above \<open>g\<^sub>0\<close>, \<open>g\<^sub>1\<close>.
\<close>
consts principal_forms :: "grh_data_tuple \<Rightarrow> grh_space \<Rightarrow> grh_form set"  (* DUPLICATE-OF: New/Trace/GoodIdempotent.lean *)

text \<open>
  Lean \<open>D.goodForms V\<close> (New/Trace/GoodIdempotent.lean): the good forms on \<open>V\<close>, the image of the
  idempotent \<open>e\<^sub>0\<close> of \<open>\<complex>[\<GG>]\<close> acting on \<open>D.principalForms V\<close>.
\<close>
consts good_forms :: "grh_data_tuple \<Rightarrow> grh_space \<Rightarrow> grh_form set"  (* DUPLICATE-OF: New/Trace/GoodIdempotent.lean *)

text \<open>
  Lean \<open>(D.auxPair \<theta> j).FormV\<close> (Rows/StackedDeterminants.lean, New/Trace/GoodIdempotent.lean): the
  algebraic forms on \<open>V\<^sub>j = I\<^bsub>r+t\<^esub>\<close> of the weight, level and character of the \<open>j\<close>-th auxiliary pair
  for \<open>\<theta>\<close>.
\<close>
consts aux_forms :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> nat \<Rightarrow> grh_form set"

text \<open>
  Lean \<open>LevelPlaces.LevelForm _ _ (lastLevelChar \<theta>) D.columnsY (D.lastEntry D.m)\<close>, the target of
  \<open>Data.iotaAtLevel\<close> (New/Seesaw/GradingsOfY.lean): algebraic forms on \<open>Y\<^sub>m\<close> of level
  \<open>Data.lastResLevel\<close> and character \<open>Data.lastLevelChar\<close>.
\<close>
consts last_level_forms :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> grh_form set"  (* DUPLICATE-OF: New/Seesaw/GradingsOfY.lean *)

text \<open>
  Lean \<open>Data.iotaAtLevel \<theta> : D.principalForms (D.spaceY 0) \<rightarrow>\<^sub>l[\<complex>] LevelForm \<dots>\<close>
  (New/Seesaw/GradingsOfY.lean): the composite \<open>\<iota>\<^sub>\<theta>\<close> of the \<open>m\<close> theta lifts for the twist \<open>\<theta>\<close>.
\<close>
consts iota_at_level :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> grh_form \<Rightarrow> grh_form"  (* DUPLICATE-OF: New/Seesaw/GradingsOfY.lean *)

text \<open>
  Lean \<open>Data.auxLift \<theta> j : D.principalForms (D.spaceW j) \<rightarrow>\<^sub>l[\<complex>] (D.auxPair \<theta> j).FormV\<close>
  (New/Selmer/FitTwists.lean): the map \<open>\<theta>\<^sub>j\<^sup>*\<close> for the tame character \<open>\<theta>\<close>.
\<close>
consts aux_lift :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> nat \<Rightarrow> grh_form \<Rightarrow> grh_form"  (* DUPLICATE-OF: New/Selmer/FitTwists.lean *)

subsection \<open>The group algebra and Hecke eigensystems\<close>

text \<open>
  Lean \<open>MonoidAlgebra \<complex> (\<Prod>\<^sub>w GL\<^sub>r(k\<^sub>w))\<close>, \<open>w\<close> over the chosen places above \<open>g\<close> (\<open>D.G\<close>) or the places
  of \<open>M\<close> of an auxiliary pair: the complex group algebra, with unspecified ring operations.
  \<open>grh_G\<close> is the group \<open>\<GG> = D.G\<close> itself (New/Seesaw/IndexTypes.lean), \<open>ga_coeff a t\<close> the coefficient
  of \<open>t\<close> in \<open>a\<close>, \<open>G_carrier \<D>\<close> the set of elements of \<open>\<GG>\<close>.
  AFP checked: no group algebras of finite groups in the base session
  (HOL-Algebra has no monoid algebra).
\<close>
typedecl grh_G
instance grh_G :: "{one,times,inverse}" ..
typedecl grh_group_alg
instance grh_group_alg :: "{zero,one,plus,times,minus,uminus}" ..
consts ga_coeff :: "grh_group_alg \<Rightarrow> grh_G \<Rightarrow> complex"
consts G_carrier :: "grh_data_tuple \<Rightarrow> grh_G set"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>
  Families \<open>(c\<^sub>w)\<close> of polynomials over the residue fields \<open>k\<^sub>w\<close> at the chosen places (labels).
  Lean \<open>Data.goodTupleFamilies\<close> (New/Seesaw/IndexTypes.lean): the finite set of families of
  monic polynomials of degree \<open>r\<close> that lie in \<open>goodTuples\<close> over each \<open>g\<^sub>i\<close>.
  Lean \<open>tupleIdem _ c\<close> (Lib/LocalGL/Green/LabelIdempotents.lean): the tensor product of the label
  idempotents \<open>e\<^bsub>c\<^sub>w\<^esub>\<close> in the group algebra. Lean \<open>Data.e\<^sub>0\<close> (New/Seesaw/IndexTypes.lean): the sum of
  \<open>tupleIdem c\<close> over the good families.
\<close>
typedecl grh_labels
consts good_tuple_families :: "grh_data_tuple \<Rightarrow> grh_labels set"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
consts tuple_idem :: "grh_data_tuple \<Rightarrow> grh_labels \<Rightarrow> grh_group_alg"
consts e\<^sub>0 :: "grh_data_tuple \<Rightarrow> grh_group_alg"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>
  \<open>f\<close> is a homomorphism of \<open>\<complex>\<close>-algebras from the group algebra to the endomorphisms of the vector
  space \<open>U\<close> (Lean \<open>f : MonoidAlgebra \<complex> _ \<rightarrow>\<^sub>a[\<complex>] End \<complex> U\<close>).
\<close>
definition group_alg_hom :: "'a::{zero,plus,minus,uminus} set \<Rightarrow> (grh_group_alg \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> bool" where
  "group_alg_hom U f \<longleftrightarrow> (\<forall>a. clinear_on U U (f a)) \<and> (\<forall>x\<in>U. f 1 x = x) \<and>
     (\<forall>a b. \<forall>x\<in>U. f (a * b) x = f a (f b x) \<and> f (a + b) x = f a x + f b x) \<and>
     (\<forall>c a. \<forall>x\<in>U. f (c *\<^sub>C a) x = c *\<^sub>C f a x)"

text \<open>
  Lean \<open>(D.principalRep V).asAlgebraHom\<close> (New/Trace/GoodIdempotent.lean): the action of the group
  algebra of \<open>\<GG>\<close> on the forms of principal level on \<open>V\<close>, through reduction at the chosen places.
\<close>
consts principal_rep :: "grh_data_tuple \<Rightarrow> grh_space \<Rightarrow> grh_group_alg \<Rightarrow> grh_form \<Rightarrow> grh_form"  (* DUPLICATE-OF: New/Trace/GoodIdempotent.lean *)

text \<open>
  Lean \<open>AuxPair.groupAlgAction (D.auxPair \<theta> j) e\<close> (New/Selmer/FitTwists.lean): the operator by
  which \<open>e\<close>, in the group algebra of \<open>\<Prod>\<^bsub>w \<in> M\<^esub> GL\<^sub>r(k\<^sub>w)\<close>, acts on the forms on \<open>V\<^sub>j\<close> through
  \<open>AuxPair.formAction\<close>.
\<close>
consts aux_group_alg_action :: "grh_data_tuple \<Rightarrow> grh_twist \<Rightarrow> nat \<Rightarrow> grh_group_alg \<Rightarrow> grh_form \<Rightarrow> grh_form"  (* DUPLICATE-OF: New/Selmer/FitTwists.lean *)

text \<open>
  Lean \<open>D.eigenPart V p\<close> for \<open>p : FinPlace D.E \<times> \<nat> \<rightarrow> \<complex>\<close> (New/Selmer/FitTwists.lean): the forms on
  \<open>V\<close> of principal level on which each Hecke element \<open>Data.heckeOperator x\<close> acts by \<open>p x\<close>.
  \<open>grh_fin_place\<close> stands for the finite places of \<open>E = D.E\<close> (non-zero primes of its ring of
  integers; AFP checked: no rings of integers of number fields).
\<close>
typedecl grh_fin_place
consts eigen_part :: "grh_data_tuple \<Rightarrow> grh_space \<Rightarrow> (grh_fin_place \<times> nat \<Rightarrow> complex) \<Rightarrow> grh_form set"  (* DUPLICATE-OF: New/Selmer/FitTwists.lean *)

context grh_data
begin

text \<open>Lean \<open>Data.rows := D.goodForms (D.spaceY 0)\<close> (New/Trace/GoodIdempotent.lean): the rows.\<close>
definition rows :: "grh_form set" where  (* DUPLICATE-OF: New/Trace/GoodIdempotent.lean *)
  "rows = good_forms \<D> (space_Y \<D> 0)"

text \<open>Lean \<open>Data.rowDim\<close> (New/Trace/GoodIdempotent.lean): the complex dimension of the space of rows.\<close>
definition row_dim :: nat where  (* DUPLICATE-OF: New/Trace/GoodIdempotent.lean *)
  "row_dim = cdim rows"

text \<open>
  Lean \<open>Data.goodLift \<theta> j := D.auxLift \<theta> j \<circ>\<^sub>l (D.goodForms (D.spaceW j)).subtype\<close>
  (New/Selmer/FitTwists.lean): the map \<open>\<theta>\<^sub>j\<^sup>*\<close> restricted to the good forms on \<open>W\<^sub>j\<close>. As a function
  it is \<^const>\<open>aux_lift\<close>; its domain is \<open>good_forms_W j\<close>.
\<close>
abbreviation good_forms_W :: "nat \<Rightarrow> grh_form set" where
  "good_forms_W j \<equiv> good_forms \<D> (space_W \<D> j)"

abbreviation good_lift :: "grh_twist \<Rightarrow> nat \<Rightarrow> grh_form \<Rightarrow> grh_form" where  (* DUPLICATE-OF: New/Selmer/FitTwists.lean *)
  "good_lift \<theta> j \<equiv> aux_lift \<D> \<theta> j"

text \<open>Lean \<open>Data.B\<^sub>0\<close> (New/Selmer/FitTwists.lean): the budget for congruences \<open>f a (log b)\<^sup>3 / (m k)\<close>.\<close>
definition B\<^sub>0 :: real where  (* DUPLICATE-OF: New/Selmer/FitTwists.lean *)
  "B\<^sub>0 = budget / (real m * real k)"

text \<open>
  Lean \<open>Data.CostsSquares n c\<close> for \<open>c : D.MFoldTwist \<rightarrow> \<complex>\<close> (New/Exchange/CostOfSquares.lean): for
  each family \<open>\<theta>\<close> of fit twists, the family \<open>|c(\<theta>\<^sub>\<iota>)/c(1)|\<^sup>-\<^sup>2\<close> has height at most \<open>2 n t x\<^sup>9\<^sup>9\<^sup>9\<close>.
\<close>
definition costs_squares :: "nat \<Rightarrow> (grh_twist \<Rightarrow> complex) \<Rightarrow> bool" where  (* DUPLICATE-OF: New/Exchange/CostOfSquares.lean *)
  "costs_squares nn cc \<longleftrightarrow>
     (\<forall>\<theta>. (\<forall>\<iota>. \<theta> \<iota> \<in> mfold_twists \<D>) \<longrightarrow> is_fit_family \<D> \<theta> \<longrightarrow>
        height_le (real nn * (2 * real t * x ^ 999))
          (\<lambda>\<iota>. of_real (inverse (norm (cc (\<theta> \<iota>) / cc (twist_one \<D>)) ^ 2))))"

end

end
