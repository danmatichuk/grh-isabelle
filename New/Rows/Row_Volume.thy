(*  Port of New/Rows/RowVolume.lean (statements).

    Part of: The rows repay the cost of the idle directions (see Lift_Volume_Height).
    This file: the volume of the chain on rows factors into volumes of single lifts. *)
theory Row_Volume
  imports Rows_Prereqs
begin

text \<open>
  Lean \<open>normDet_sq_eq_pow_mul_det\<close>. Let \<open>u : U \<rightarrow> V\<close> be a linear map of finite-dimensional complex
  Hilbert spaces and \<open>S\<close> an endomorphism of \<open>U\<close> with \<open>\<langle>u x, u y\<rangle> = a \<langle>x, S y\<rangle>\<close> for all \<open>x\<close>, \<open>y\<close>. Then
  \<open>det(u\<^sup>* u) = a\<^sup>D det S\<close>, \<open>D = dim U\<close>.
\<close>
lemma norm_det_sq_eq_pow_mul_det:
  fixes U :: "'u::{zero,plus,minus,uminus} set" and V :: "'v::{zero,plus,minus,uminus} set"
    and a :: complex
  assumes "fd_cinner_space U" "fd_cinner_space V" "clinear_on U V u" "clinear_on U U S"
    and "\<And>x y. x \<in> U \<Longrightarrow> y \<in> U \<Longrightarrow> cinner (u x) (u y) = a * cinner x (S y)"
  shows "of_real (norm_det U V u) ^ 2 = a ^ cdim U * lin_det U S"
  sorry

context grh_data
begin

text \<open>
  Lean \<open>Data.liftVolume \<theta> j\<close> for \<open>\<theta> : D.MFoldTwist\<close>: for an m-fold twist \<open>\<theta>\<close>, the volume
  \<open>det(u\<^sup>* u)\<close> of \<open>u = \<theta>\<^sub>j\<^sup>*\<close> for the twist \<open>\<theta>\<^sup>j\<close>, restricted to the good forms on \<open>U(W\<^sub>j)\<close>.
\<close>
definition lift_volume :: "grh_twist \<Rightarrow> nat \<Rightarrow> complex" where
  "lift_volume \<theta> j =
     of_real (norm_det (good_forms_W j) (aux_forms \<D> (twist_pow \<D> \<theta> j) j)
       (good_lift (twist_pow \<D> \<theta> j) j)) ^ 2"

text \<open>
  Lean \<open>Data.\<Theta> \<theta> := D.iotaAtLevel \<theta> \<circ>\<^sub>l D.rows.subtype\<close>: the lift \<open>\<Theta>\<^sub>\<theta>\<close>, the composite
  \<open>Data.iotaAtLevel\<close> of the \<open>m\<close> theta lifts for the twist \<open>\<theta>\<close>, restricted to the rows. As a
  function it is \<^const>\<open>iota_at_level\<close>; its domain is \<^const>\<open>rows\<close>.
\<close>
abbreviation \<Theta> :: "grh_twist \<Rightarrow> grh_form \<Rightarrow> grh_form" where
  "\<Theta> \<theta> \<equiv> iota_at_level \<D> \<theta>"

text \<open>
  Lean \<open>Data.\<zz> \<theta>\<close>: the volume \<open>\<zz>(\<theta>) = det(u\<^sup>* u)\<close> of \<open>u = \<iota>\<^sub>\<theta>\<close> (\<open>Data.iotaAtLevel\<close>) restricted to the
  space of rows.
\<close>
definition \<zz> :: "grh_twist \<Rightarrow> complex" where
  "\<zz> \<theta> = of_real (norm_det rows (last_level_forms \<D> \<theta>) (\<Theta> \<theta>)) ^ 2"

text \<open>
  Lean \<open>Data.volume_iota_eq_prod_liftVolume\<close>. There are \<open>c(\<theta>)\<close> with
  \<open>0 \<noteq> \<zz>(\<theta>) = |c(\<theta>)|\<^sup>D \<Prod>\<^bsub>j=1\<^esub>\<^bsup>m\<^esup> \<lambda>\<^sub>j(\<theta>\<^sup>j)\<close>, \<open>D = row_dim\<close>, for all \<open>\<theta>\<close> whose first \<open>m\<close> powers are
  twists; under \<open>is_fit_family\<close>, \<open>|c(\<theta>(\<iota>))/c(1)|\<^sup>-\<^sup>2\<close> has height at most \<open>2 m\<^sup>2 t x\<^sup>9\<^sup>9\<^sup>9\<close>. Here
  \<open>\<lambda>\<^sub>j(\<theta>\<^sup>j)\<close> is \<open>lift_volume \<theta> j\<close>.

  The rows repay the cost of the idle directions.
\<close>
lemma volume_iota_eq_prod_lift_volume:
  "\<exists>cc. costs_squares (m * m) cc \<and>
     (\<forall>\<theta> \<in> mfold_twists \<D>. \<zz> \<theta> \<noteq> 0 \<and>
        \<zz> \<theta> = of_real (norm (cc \<theta>)) ^ row_dim * (\<Prod>j = 1..m. lift_volume \<theta> j))"
  sorry

text \<open>
  Lean \<open>Data.range_tupleIdem_le\<close>. For a representation \<open>f\<close> of the group algebra and a good tuple
  of labels \<open>c\<close> (\<open>good_tuple_families\<close>), the image of the idempotent of \<open>c\<close> lies in the image of
  \<open>e\<^sub>0\<close>.
\<close>
lemma range_tuple_idem_le:
  fixes U :: "'u::{zero,plus,minus,uminus} set"
  assumes "cinner_space U" "group_alg_hom U ff" "cc \<in> good_tuple_families \<D>"
  shows "ff (tuple_idem \<D> cc) ` U \<subseteq> ff (e\<^sub>0 \<D>) ` U"
  sorry

text \<open>
  Lean \<open>Data.groupAlgAction_auxLift\<close>: the lift \<open>\<theta>\<^sub>j\<^sup>*\<close> intertwines the action of the group algebra
  on the forms of principal level on \<open>W\<^sub>j\<close> with its action on the forms on \<open>V\<^sub>j\<close>.
\<close>
lemma group_alg_action_aux_lift:
  assumes "\<theta> \<in> tame_chars \<D>" "j \<in> lift_index" "y \<in> principal_forms \<D> (space_W \<D> j)"
  shows "aux_lift \<D> \<theta> j (principal_rep \<D> (space_W \<D> j) xx y) =
         aux_group_alg_action \<D> \<theta> j xx (aux_lift \<D> \<theta> j y)"
  sorry

text \<open>
  Lean \<open>Data.range_goodLift_le\<close>. For \<open>1 \<le> j \<le> m\<close>, a subspace \<open>N\<close> that contains \<open>\<theta>\<^bsub>j,\<theta>\<^esub>\<^sup>* y\<close> for
  every good form \<open>y\<close> on \<open>U(W\<^sub>j)\<close> with a Hecke eigensystem whose lift lies in the image of the
  idempotent of one good tuple contains all lifts of good forms (the range of \<open>good_lift\<close>).
\<close>
lemma range_good_lift_le:
  assumes "\<theta> \<in> tame_chars \<D>" "j \<in> lift_index" "csubspace (aux_forms \<D> \<theta> j) NN"
    and "\<And>p y cc. y \<in> good_forms_W j \<inter> eigen_part \<D> (space_W \<D> j) p \<Longrightarrow>
           cc \<in> good_tuple_families \<D> \<Longrightarrow>
           aux_lift \<D> \<theta> j y \<in> aux_group_alg_action \<D> \<theta> j (tuple_idem \<D> cc) ` aux_forms \<D> \<theta> j \<Longrightarrow>
           aux_lift \<D> \<theta> j y \<in> NN"
  shows "good_lift \<theta> j ` good_forms_W j \<subseteq> NN"
  sorry

end

end
