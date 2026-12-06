(*  Placeholders and elementary encodings shared by the theories of New/Exchange.
    Nothing here ports a file of New/Exchange itself: the notions below belong to src/Lib (unported)
    or to Lean files owned by other components (marked DUPLICATE-OF).

    Encoding conventions (see notes/New_Exchange.md):
    - Lean index types (Fintype n) are subsets of the universal type index.
    - Lean types that depend on the field E, on an index type or on signs are ERASED to one HOL type
      each (fin_place, aut_char, herm_space, ugroup, gfin, ...). Typing side conditions that Lean
      gets from dependent types are stated with explicit predicates where a constant exists for
      them, and are otherwise lost; see the notes.
    - Placeholders that depend on the admissible data D take the tuple \<DD> of all fields of D as
      their first argument. *)
theory Exchange_Prereqs
  imports "../Data/Admissible_Data"
begin

section \<open>Elementary encodings\<close>

text \<open>
  The universal index type. Lean's \<open>Fin n\<close>, \<open>Unit\<close>, \<open>\<alpha> \<oplus> \<beta>\<close>, \<open>\<alpha> \<times> \<beta>\<close> become the sets
  \<open>fin_index n\<close>, \<open>unit_index\<close>, \<open>sum_index A B\<close>, \<open>prod_index A B\<close>.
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

text \<open>Signs \<open>n \<rightarrow> \<int>\<^sup>\<times>\<close> are integer functions with values \<open>\<plusminus>1\<close>; Lean \<open>HCParam s = n \<rightarrow> \<int>\<close>.\<close>
type_synonym signs = "index \<Rightarrow> int"
type_synonym hc_param = "index \<Rightarrow> int"

text \<open>Lean \<open>negCount s\<close>: the number of indices of sign \<open>-1\<close> (on the index set \<open>A\<close>).\<close>
definition neg_count :: "index set \<Rightarrow> signs \<Rightarrow> nat" where
  "neg_count A s = card {x \<in> A. s x = -1}"

text \<open>Ring automorphisms of \<open>\<complex>\<close> (Lean \<open>\<complex> \<simeq>+* \<complex>\<close>) and ring endomorphisms (\<open>\<complex> \<rightarrow>+* \<complex>\<close>).\<close>
definition complex_ring_hom :: "(complex \<Rightarrow> complex) \<Rightarrow> bool" where
  "complex_ring_hom \<sigma> \<longleftrightarrow> \<sigma> 1 = 1 \<and> (\<forall>x y. \<sigma> (x + y) = \<sigma> x + \<sigma> y) \<and> (\<forall>x y. \<sigma> (x * y) = \<sigma> x * \<sigma> y)"
definition complex_ring_aut :: "(complex \<Rightarrow> complex) \<Rightarrow> bool" where
  "complex_ring_aut \<sigma> \<longleftrightarrow> complex_ring_hom \<sigma> \<and> bij \<sigma>"

text \<open>The tuple of all fields of the admissible data (Lean \<open>D : Data P\<close> together with \<open>P\<close>).\<close>
type_synonym data =
  "nat \<times> nat \<times> real \<times> real \<times> real \<times> nat \<times> nat \<times> nat \<times> nat set \<times> (nat \<Rightarrow> nat) \<times> complex"

definition (in grh_data) \<DD> :: data where
  "\<DD> = (N\<^sub>0, d, logX, logB, logX\<^sub>1, s, m, r, thick, g, piG)"

section \<open>Placeholders\<close>

subsection \<open>Erased types (core)\<close>

text \<open>Lean \<open>FinPlace E = HeightOneSpectrum (\<O> E)\<close>: the finite places of the field \<open>E\<close> of the data.\<close>
typedecl fin_place
text \<open>The finite places of \<open>E = D.E\<close>.\<close>
consts fin_places :: "data \<Rightarrow> fin_place set"
text \<open>Lean \<open>FinPlace.q w = w.1.absNorm : \<nat>\<close>: the absolute norm of the place.\<close>
consts fp_q :: "fin_place \<Rightarrow> nat"
text \<open>Lean \<open>star w\<close> for \<open>w : FinPlace E\<close>: the complex conjugate place.\<close>
consts fp_star :: "fin_place \<Rightarrow> fin_place"

(* === END SECTION types === *)

text \<open>Lean \<open>MulChar (ResField w) \<complex>\<close> (for any place \<open>w\<close>): characters of residue fields, a group.\<close>
typedecl res_char
instantiation res_char :: "{one,times,inverse}" begin instance .. end

text \<open>
  Lean \<open>AutChar E\<close> (Lib/ClassField/HeckeCharacter/CharacterDefs.lean): the group of unitary
  characters of \<open>U(1)(\<bbbA>)\<close> trivial on rational points.
\<close>
typedecl aut_char
instantiation aut_char :: "{one,times,inverse}" begin instance .. end

text \<open>
  Lean class \<open>AutChar.HasWeight \<mu> e \<psi>\<close> with \<open>e : InfinitePlace E \<rightarrow> \<int>\<close> and
  \<open>\<psi> : \<forall>w, MulChar (ResField w) \<complex>\<close>: \<open>\<mu>\<close> has weight \<open>e\<close> and tame part \<open>\<psi>\<close> (finitely many
  \<open>\<psi> w \<noteq> 1\<close>, and \<open>\<mu>(u) = \<Prod>\<^sub>v u\<^sub>v\<^bsup>e v\<^esup> \<Prod>\<^sub>w \<psi>\<^sub>w(u\<^sub>w mod w)\<close> on integral ideles \<open>u\<close>). Places are classes.
\<close>
consts has_weight :: "aut_char \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> (fin_place \<Rightarrow> res_char) \<Rightarrow> bool"

text \<open>
  Lean \<open>AutChar.L \<nu> S z\<close> (Lib/ClassField/HeckeL/AutCharLFunction.lean): the Hecke L-function of the
  base change of \<open>\<nu>\<close>, Euler factors removed at the conjugation closure of the set \<open>S\<close> of places.
\<close>
consts aut_char_L :: "aut_char \<Rightarrow> fin_place set \<Rightarrow> complex \<Rightarrow> complex"

text \<open>
  Lean \<open>ParamsCorrespond \<gamma> \<gamma>' l l' s t\<close> (Lib/Weil/Lift/Edge.lean), for index types \<open>n\<close>, \<open>n'\<close>:
  \<open>\<forall>w. IsMatch (.std t s (\<gamma> w) (-\<gamma>' w)) (l' w) (-l w)\<close>, the archimedean theta correspondence of
  Harish-Chandra parameters at every infinite place. Arguments: the set of infinite places, the
  index sets \<open>n\<close>, \<open>n'\<close>, then \<open>\<gamma> \<gamma>' l l' s t\<close>. (Concretely definable: IsMatch is elementary,
  Lib/DiscreteSeries/Theta/OscillatorDefs.lean.)
\<close>
consts params_correspond ::
  "nat set \<Rightarrow> index set \<Rightarrow> index set \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> hc_param) \<Rightarrow>
   (nat \<Rightarrow> hc_param) \<Rightarrow> signs \<Rightarrow> signs \<Rightarrow> bool"

text \<open>Lean \<open>MvPolynomial (InfinitePlace E \<times> \<iota>) \<complex>\<close>: polynomials in variables indexed by places.\<close>
typedecl place_poly

text \<open>
  Lean \<open>jointHarmonic \<gamma> \<gamma>' l l' s t\<close> (Lib/Weil/Lift/Edge.lean): the product over the infinite
  places of chosen joint harmonic polynomials (arbitrary where none exists). Same arguments as
  \<open>params_correspond\<close>.
\<close>
consts joint_harmonic ::
  "nat set \<Rightarrow> index set \<Rightarrow> index set \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> hc_param) \<Rightarrow>
   (nat \<Rightarrow> hc_param) \<Rightarrow> signs \<Rightarrow> signs \<Rightarrow> place_poly"

subsection \<open>Notions of the data owned by other components\<close>

text \<open>Lean \<open>Data.IsChosen w\<close>: the place \<open>w\<close> of \<open>E\<close> divides the conjugate of \<open>piG\<close>.\<close>
consts is_chosen :: "data \<Rightarrow> fin_place \<Rightarrow> bool"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>Lean \<open>Data.N : \<nat>\<close>: the level, a chosen prime \<open>\<equiv> 1 mod M\<^sub>\<omega>\<^sup>2\<close> with \<open>log N\<close> in a window.\<close>
consts level_prime :: "data \<Rightarrow> nat"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean (Data.N) *)

text \<open>Lean \<open>Data.\<mu>\<^sub>0 j : AutChar D.E\<close>: the character \<open>\<mu>\<^sub>j\<^sup>0 = \<mu>\<flat>(\<upsilon>\<^bsup>-h\<^esup>\<chi>)\<^sup>j\<close> of \<open>U(1)(\<bbbA>)\<close>.\<close>
consts mu0 :: "data \<Rightarrow> nat \<Rightarrow> aut_char"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean (Data.\<mu>\<^sub>0) *)

text \<open>
  Lean \<open>Data.basisNumber : D.RowIndex \<simeq> Fin D.r\<close>: a chosen numbering of the basis indices of
  \<open>Y\<^sub>0\<close> (a bijection from \<open>row_index\<close> to \<open>{..<r}\<close>).
\<close>
consts basis_number :: "data \<Rightarrow> index \<Rightarrow> nat"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>Lean \<open>BlockIndex S T j\<close>: the disjoint union of \<open>S\<close> and \<open>j\<close> copies of \<open>T\<close>.\<close>
primrec block_index :: "index set \<Rightarrow> index set \<Rightarrow> nat \<Rightarrow> index set" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "block_index S T 0 = S"
| "block_index S T (Suc j) = sum_index (block_index S T j) T"

text \<open>
  Lean \<open>BlockIndex.equivSum \<nu> j : BlockIndex S T j \<simeq> \<alpha> \<oplus> Fin j \<times> T\<close> for \<open>\<nu> : S \<simeq> \<alpha>\<close>: \<open>\<nu>\<close> for
  \<open>j = 0\<close>, and an arbitrarily chosen bijection for \<open>j > 0\<close>. (\<open>A\<close> is the set \<open>\<alpha>\<close>.)
\<close>
definition block_equiv_sum ::  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "index set \<Rightarrow> index set \<Rightarrow> index set \<Rightarrow> (index \<Rightarrow> index) \<Rightarrow> nat \<Rightarrow> index \<Rightarrow> index" where
  "block_equiv_sum S T A \<nu> j =
     (if j = 0 then (\<lambda>x. IInl (\<nu> x))
      else (SOME e. bij_betw e (block_index S T j) (sum_index A (prod_index (fin_index j) T))))"

text \<open>
  Lean \<open>Data.entrySign o j a : \<int>\<^sup>\<times>\<close>: the sign \<open>(-1)\<^bsup>o + a + min(a - o, j)\<^esup>\<close>, by the Lean recursion.
\<close>
fun entry_sign :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "entry_sign (Suc o') 0 a = - entry_sign o' 0 a"
| "entry_sign o' j a = (-1) ^ (o' + a + min (a - o') j)"

text \<open>Lean \<open>HCParam.HasGap l h\<close> for \<open>l : HCParam \<epsilon>\<close> on the index set \<open>A\<close>
  (Lib/DiscreteSeries/FlenstedJensen/RepresentationDefs.lean).\<close>
definition has_gap :: "index set \<Rightarrow> signs \<Rightarrow> hc_param \<Rightarrow> real \<Rightarrow> bool" where
  "has_gap A \<epsilon> l h \<longleftrightarrow> inj_on l A \<and> (\<forall>i\<in>A. even (l i + int (card A) - 1)) \<and>
     (\<forall>i\<in>A. \<forall>j\<in>A. \<epsilon> i \<noteq> \<epsilon> j \<longrightarrow> 2 * h \<le> \<bar>real_of_int (l i - l j)\<bar>)"

text \<open>Lean \<open>twoRho l r i\<close>: \<open>#{j | r i j \<and> l j < l i} - #{j | r i j \<and> l i < l j}\<close>.\<close>
definition two_rho :: "index set \<Rightarrow> hc_param \<Rightarrow> (index \<Rightarrow> index \<Rightarrow> bool) \<Rightarrow> index \<Rightarrow> int" where
  "two_rho A l R i = int (card {j \<in> A. R i j \<and> l j < l i}) - int (card {j \<in> A. R i j \<and> l i < l j})"

text \<open>Lean \<open>HCParam.lowestKType l\<close>: \<open>\<Lambda> = \<lambda> + \<rho> - 2\<rho>\<^sub>c\<close> for \<open>l = 2\<lambda>\<close>.\<close>
definition lowest_k_type :: "index set \<Rightarrow> signs \<Rightarrow> hc_param \<Rightarrow> hc_param" where
  "lowest_k_type A \<epsilon> l i = (l i + two_rho A l (\<lambda>_ _. True) i) div 2 - two_rho A l (\<lambda>i j. \<epsilon> i = \<epsilon> j) i"

text \<open>
  Lean structure \<open>IsSteep l B e\<close> (New/DiscreteSeries/TwoFactorSetup.lean) for \<open>l : HCParam \<epsilon>\<close> on the
  index set \<open>A\<close> and a bijection \<open>e : X \<oplus> Fin M \<simeq> A\<close>: sign \<open>+\<close> and \<open>\<Lambda> = 0\<close> on \<open>X\<close>; on the rest, signs
  \<open>(-1)\<^sup>i\<close> and \<open>\<Lambda>\<close> strictly decreasing within \<open>[-3B, -B]\<close>.
\<close>
definition is_steep ::  (* DUPLICATE-OF: New/DiscreteSeries/TwoFactorSetup.lean *)
  "index set \<Rightarrow> signs \<Rightarrow> index set \<Rightarrow> nat \<Rightarrow> hc_param \<Rightarrow> real \<Rightarrow> (index \<Rightarrow> index) \<Rightarrow> bool" where
  "is_steep A \<epsilon> X M l B e \<longleftrightarrow>
     (\<forall>x\<in>X. \<epsilon> (e (IInl x)) = 1) \<and> (\<forall>i<M. \<epsilon> (e (IInr (IFin i))) = (-1) ^ i) \<and>
     (\<forall>x\<in>X. lowest_k_type A \<epsilon> l (e (IInl x)) = 0) \<and>
     (\<forall>i<M. \<forall>j<M. i < j \<longrightarrow> lowest_k_type A \<epsilon> l (e (IInr (IFin j))) < lowest_k_type A \<epsilon> l (e (IInr (IFin i)))) \<and>
     (\<forall>i<M. real_of_int (lowest_k_type A \<epsilon> l (e (IInr (IFin i)))) \<in> {-3 * B .. -B})"

text \<open>Lean structure \<open>Data.Pair\<close>: fields \<open>\<nu>\<close>, \<open>c\<close>, \<open>\<psi>\<close>, \<open>z\<close> (the proofs are in \<open>is_pair\<close>).\<close>
record pair =  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  pair_\<nu> :: aut_char
  pair_c :: "nat \<Rightarrow> nat"
  pair_\<psi> :: "fin_place \<Rightarrow> res_char"
  pair_z :: nat

text \<open>Lean structure \<open>Data.TameChar\<close>: fields \<open>toAutChar\<close>, \<open>Q\<close>, \<open>\<psi>\<close> (the proofs are in
  \<open>is_tame_char\<close>). \<open>Data.Twist\<close> and \<open>Data.MFoldTwist\<close> have the same fields.\<close>
record tame_char =  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  tc_char :: aut_char
  tc_Q :: "fin_place set"
  tc_\<psi> :: "fin_place \<Rightarrow> res_char"

context grh_data
begin

text \<open>Lean \<open>Data.N\<close>.\<close>
abbreviation N :: nat where "N \<equiv> level_prime \<DD>"

text \<open>Lean \<open>Data.Pair\<close>. The function \<open>c\<close> is extended by 0 off the places.\<close>
definition is_pair :: "pair \<Rightarrow> bool" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "is_pair p \<longleftrightarrow> has_weight (pair_\<nu> p) (\<lambda>\<sigma>. - int (pair_c p \<sigma>)) (pair_\<psi> p) \<and>
     (\<forall>w. \<not> is_chosen \<DD> w \<longrightarrow> pair_\<psi> p w = 1) \<and> pair_z p \<in> {1..t} \<and>
     (\<forall>v\<in>\<Phi>. pair_z p \<le> pair_c p v \<and> real (pair_c p v) \<le> 4 * b) \<and> (\<forall>v. v \<notin> \<Phi> \<longrightarrow> pair_c p v = 0)"

text \<open>Lean \<open>Data.TameChar\<close>: weight 0, tame part supported on a finite set \<open>Q\<close> of places of norm
  prime to \<open>gN\<close>, \<open>Q\<close> disjoint from its conjugate.\<close>
definition is_tame_char :: "tame_char \<Rightarrow> bool" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "is_tame_char \<theta> \<longleftrightarrow> finite (tc_Q \<theta>) \<and> tc_Q \<theta> \<subseteq> fin_places \<DD> \<and>
     has_weight (tc_char \<theta>) (\<lambda>_. 0) (tc_\<psi> \<theta>) \<and> (\<forall>w. w \<notin> tc_Q \<theta> \<longrightarrow> tc_\<psi> \<theta> w = 1) \<and>
     (\<forall>w\<in>tc_Q \<theta>. fp_star w \<notin> tc_Q \<theta>) \<and> coprime (g_prod * N) (\<Prod>w\<in>tc_Q \<theta>. fp_q w)"

text \<open>Lean \<open>Data.TameChar.levelNorm\<close>.\<close>
definition level_norm :: "tame_char \<Rightarrow> nat" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "level_norm \<theta> = (\<Prod>w\<in>tc_Q \<theta>. fp_q w)"

text \<open>Lean \<open>Data.Twist\<close>.\<close>
definition is_twist :: "tame_char \<Rightarrow> bool" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "is_twist \<theta> \<longleftrightarrow> is_tame_char \<theta> \<and> (\<forall>w\<in>tc_Q \<theta>. tc_\<psi> \<theta> w \<noteq> 1)"

text \<open>Lean \<open>(1 : D.Twist)\<close> and \<open>TameChar.one\<close>.\<close>
definition one_twist :: tame_char where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "one_twist = \<lparr>tc_char = 1, tc_Q = {}, tc_\<psi> = (\<lambda>_. 1)\<rparr>"

text \<open>Lean \<open>Data.liftChar \<theta> j\<close>: the character \<open>\<mu>\<^sub>j\<^sup>0 \<theta>\<close>.\<close>
definition lift_char :: "tame_char \<Rightarrow> nat \<Rightarrow> aut_char" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "lift_char \<theta> j = mu0 \<DD> j * tc_char \<theta>"

text \<open>Lean \<open>Data.LiftIndex\<close>.\<close>
abbreviation lift_index :: "nat set" where "lift_index \<equiv> {1..m}"

text \<open>Lean \<open>Data.\<rho>\<close> (written \<open>\<varrho>\<close>): \<open>\<lfloor>m/2\<rfloor> - 1\<close>.\<close>
definition \<rho> :: nat where "\<rho> = m div 2 - 1"  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)

text \<open>Lean \<open>Data.InitIndex j = Fin (n\<^sub>j - 1)\<close> and \<open>Data.X j = InitIndex j \<oplus> Unit\<close>.\<close>
definition init_index :: "nat \<Rightarrow> index set" where "init_index j = fin_index (n j - 1)"
definition X :: "nat \<Rightarrow> index set" where "X j = sum_index (init_index j) unit_index"

text \<open>Lean \<open>Data.RowIndex = Fin \<varrho> \<oplus> ((X 0 \<oplus> Unit) \<oplus> Fin \<varrho>)\<close> (\<open>Shape.BesselIndex\<close>).\<close>
definition row_index :: "index set" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "row_index = sum_index (fin_index \<rho>) (sum_index (sum_index (X 0) unit_index) (fin_index \<rho>))"

text \<open>Lean \<open>Data.Y j\<close>: block \<open>R\<close> followed by \<open>j\<close> blocks of \<open>t\<close> indices.\<close>
definition Y :: "nat \<Rightarrow> index set" where "Y j = block_index row_index (fin_index t) j"

text \<open>Lean \<open>Data.rowParameter v i\<close>.\<close>
definition row_parameter :: "nat \<Rightarrow> nat \<Rightarrow> int" where  (* DUPLICATE-OF: New/Seesaw/IndexTypes.lean *)
  "row_parameter v i = (if i + 1 < k then int (k div 2) - 1 - int i else int h\<^sub>2 - int (w (i + 2 - k) v))"

end

(* === END SECTION core === *)

subsection \<open>Further placeholders, by group of theories\<close>

(* === END SECTION weil1 === *)

(* === END SECTION weil2 === *)

(* === END SECTION grid === *)

(* === END SECTION alg === *)

(* === END SECTION top === *)

end
