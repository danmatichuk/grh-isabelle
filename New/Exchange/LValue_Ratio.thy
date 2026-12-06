(*  Port of New/Exchange/LValueRatio.lean (statements).
    Finitely many pairs (character, integer). Powers of tame characters, m-fold twists, characters
    of the chain. Ratio of twisted to untwisted Hecke L-value; the trivial twist.

    Lean structures TameChar / Twist / MFoldTwist are the record tame_char with the predicates
    is_tame_char / is_twist / is_mfold_twist (Exchange_Prereqs). *)
theory LValue_Ratio
  imports Exchange_Prereqs
begin

context grh_data
begin

(* Note: n, m, r, s, k, t, \<dots> are constants of the locale grh_data here; variables use other names
   (Lean's exponent n is written e). *)

text \<open>Lean instance \<open>Data.finite_pair : Finite (Pair)\<close>: pairs are finitely many.\<close>
lemma finite_pair: "finite {p. is_pair p}"
  sorry

text \<open>
  Lean \<open>Data.TameChar.pow \<theta> n\<close>: for a tame character \<open>\<theta>\<close> and a natural number \<open>n\<close>, the tame
  character \<open>\<theta>\<^sup>n\<close>, with the same set \<open>Q\<close> and tame part \<open>\<psi>\<^sup>n\<close>.
\<close>
definition tame_char_pow :: "tame_char \<Rightarrow> nat \<Rightarrow> tame_char" where
  "tame_char_pow \<theta> e = \<lparr>tc_char = tc_char \<theta> ^ e, tc_Q = tc_Q \<theta>, tc_\<psi> = (\<lambda>w. tc_\<psi> \<theta> w ^ e)\<rparr>"

text \<open>The proof fields of the Lean definition \<open>Data.TameChar.pow\<close>: it is a tame character.\<close>
lemma is_tame_char_pow:
  assumes "is_tame_char \<theta>"
  shows "is_tame_char (tame_char_pow \<theta> e)"
  sorry

text \<open>
  Lean structure \<open>Data.MFoldTwist\<close>: an m-fold twist is a twist \<open>\<theta>\<close> whose tame part has \<open>\<psi>\<^sub>w\<^sup>n\<close>
  non-trivial for all \<open>w\<close> in \<open>Q\<close> and \<open>1 \<le> n \<le> m\<close>.
\<close>
definition is_mfold_twist :: "tame_char \<Rightarrow> bool" where
  "is_mfold_twist \<theta> \<longleftrightarrow> is_twist \<theta> \<and> (\<forall>n\<in>lift_index. \<forall>w\<in>tc_Q \<theta>. tc_\<psi> \<theta> w ^ n \<noteq> 1)"

text \<open>
  Lean \<open>Data.chainChar D \<theta> j\<close>: for a tame character \<open>\<theta>\<close> and a natural number \<open>j\<close>, the character
  \<open>\<mu>\<^sub>j\<^sup>0 \<theta>\<^sup>j\<close> of \<open>U(1)(\<bbbA>)\<close>, used for lift \<open>j\<close> of a chain.
\<close>
definition chain_char :: "tame_char \<Rightarrow> nat \<Rightarrow> aut_char" where
  "chain_char \<theta> j = lift_char (tame_char_pow \<theta> j) j"

text \<open>Lean instance \<open>Data.instOneTws : One D.MFoldTwist\<close>: the trivial twist is an m-fold twist.\<close>
lemma is_mfold_twist_one: "is_mfold_twist one_twist"
  sorry

text \<open>
  Lean instance \<open>Data.instCoeTwsTwist : Coe D.MFoldTwist D.Twist\<close>: an m-fold twist is a twist.
\<close>
lemma is_twist_of_is_mfold_twist:
  assumes "is_mfold_twist \<theta>"
  shows "is_twist \<theta>"
  sorry

text \<open>
  Lean \<open>Data.MFoldTwist.powTwist \<theta> n\<close>: for an m-fold twist \<open>\<theta>\<close> and \<open>1 \<le> n \<le> m\<close>, the power \<open>\<theta>\<^sup>n\<close>
  as a twist.
\<close>
definition pow_twist :: "tame_char \<Rightarrow> nat \<Rightarrow> tame_char" where
  "pow_twist \<theta> e = tame_char_pow \<theta> e"

text \<open>The proof field of the Lean definition \<open>Data.MFoldTwist.powTwist\<close>: it is a twist.\<close>
lemma is_twist_pow_twist:
  assumes "is_mfold_twist \<theta>" "e \<in> lift_index"
  shows "is_twist (pow_twist \<theta> e)"
  sorry

text \<open>
  Lean \<open>Data.twist_one_spec\<close>: the trivial twist has trivial character and empty set \<open>Q\<close>, and the
  trivial m-fold twist is the trivial twist (here both are \<^const>\<open>one_twist\<close>).
\<close>
lemma twist_one_spec: "(tc_char one_twist = 1 \<and> one_twist = one_twist) \<and> tc_Q one_twist = {}"
  sorry

text \<open>
  Lean \<open>Data.Pair.ratio p \<theta> s\<close> (\<open>s : \<int>\<^sup>\<times>\<close>, default 1): the ratio
  \<open>|L(z, (\<nu>\<theta>\<^sup>s)\<inverse>)| / |L(z, \<nu>\<inverse>)|\<close>, Euler factors removed at the chosen places above \<open>g\<close> in both,
  and at \<open>Q\<close> in the numerator; a complex number.
\<close>
definition pair_ratio :: "pair \<Rightarrow> tame_char \<Rightarrow> int \<Rightarrow> complex" where
  "pair_ratio p \<theta> e =
     of_real (norm (aut_char_L (inverse (pair_\<nu> p * power_int (tc_char \<theta>) e))
                 ({w. is_chosen \<DD> w} \<union> tc_Q \<theta>) (of_nat (pair_z p)))) /
     of_real (norm (aut_char_L (inverse (pair_\<nu> p)) {w. is_chosen \<DD> w} (of_nat (pair_z p))))"

end

end
