(*  Port of New/Core/ClassCountBound.lean (statement): crude explicit bound for the class number of
    the standard unimodular hermitian genus.

    Encoding. A CM field E (a Lean type with instances) is an element of the placeholder type
    cm_field; the Fintype index n of the standard hermitian space enters only through its
    cardinality, a natural number. *)
theory Class_Count_Bound
  imports "../Data/Parameters"
begin

section \<open>Placeholders\<close>

text \<open>
  Lean: a type \<open>E\<close> with \<open>[Field E] [CMType E]\<close> (Lib/Adelic/Adeles/CoprimeValuation.lean): a CM
  number field equipped with a CM type, that is, for each infinite place a chosen complex
  embedding inducing it. Needed to define it: number fields, complex conjugation on a CM field,
  infinite places. AFP checked: none for general number fields (Algebraic_Numbers and
  HOL-Algebra.Finite_Extensions give algebraic numbers and finite field extensions, but no rings
  of integers or places).
\<close>
typedecl cm_field  (* DUPLICATE-OF: New/Core/Adelic_Prereqs.thy *)

text \<open>
  Lean \<open>numInfPlaces E : \<nat>\<close> (Lib/General/Analysis/ZpowSum.lean): the number of infinite places of
  \<open>E\<close> (Mathlib \<open>Fintype.card (InfinitePlace E)\<close>), half the degree for a CM field.
  AFP checked: none.
\<close>
consts num_inf_places :: "cm_field \<Rightarrow> nat"  (* DUPLICATE-OF: New/Core/Adelic_Prereqs.thy *)

text \<open>
  Lean \<open>(\<up>N : \<O> E) \<in> differentIdeal \<int> (\<O> E)\<close> (Mathlib \<open>differentIdeal\<close>): the natural number \<open>N\<close>
  lies in the different of \<open>E\<close> over \<open>\<rat>\<close>, the inverse of the dual of the ring of integers for the
  trace form. Needed: ring of integers, trace form. AFP checked: none.
\<close>
consts nat_mem_different_ideal :: "cm_field \<Rightarrow> nat \<Rightarrow> bool"

text \<open>
  Lean \<open>Nat.card (StdClasses (Kf E n))\<close> for an index type \<open>n\<close> of the given cardinality
  (Lib/Adelic/CuspForms/ClassReps.lean, Lib/Adelic/Unitary/SpaceDefs.lean): the number of classes
  \<open>\<Gamma>\<backslash>G\<^sub>f/K\<close> of the standard definite hermitian space \<open>I\<^sub>n\<close> over \<open>E\<close>, where \<open>G\<^sub>f\<close> is the unitary group
  of the identity matrix over the finite adeles of \<open>E\<close>, \<open>\<Gamma>\<close> its subgroup of rational points and
  \<open>K = Kf\<close> the stabiliser of the standard lattice (the elements integral with their inverses).
  Needed: finite adeles of \<open>E\<close>, adelic unitary groups, double cosets. AFP checked: none (no adeles).
\<close>
consts std_class_number :: "cm_field \<Rightarrow> nat \<Rightarrow> nat"

section \<open>The bound\<close>

text \<open>
  Lean \<open>shortBasisConst E n N\<close> (Lib/Adelic/Transference/MassBasic.lean): the natural number
  \<open>6 N (f n)\<^sup>2\<close>, \<open>f\<close> the number of infinite places of \<open>E\<close> and \<open>n\<close> the rank.
\<close>
definition short_basis_const :: "cm_field \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "short_basis_const E n N = 6 * N * (num_inf_places E * n) ^ 2"

text \<open>
  Lean \<open>Space.card_classes_le\<close>. If \<open>N\<close> is a nonzero natural number in the different of \<open>E\<close> and
  \<open>f\<close> is the number of infinite places, then the standard definite hermitian space of rank \<open>n\<close>
  has at most \<open>(1 + 2 (6 N (f n)\<^sup>2)\<^sup>3)\<^bsup>4 f n\<^sup>2\<^esup>\<close> classes \<open>\<Gamma>\<backslash>G\<^sub>f/K\<close>, \<open>K = Kf\<close> the stabiliser of the
  standard lattice.
\<close>
lemma card_classes_le:
  assumes "N \<noteq> 0" "nat_mem_different_ideal E N"
  shows "std_class_number E n \<le>
           (1 + 2 * short_basis_const E n N ^ 3) ^ (4 * num_inf_places E * n ^ 2)"
  sorry

end
