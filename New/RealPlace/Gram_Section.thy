(*  Port of New/RealPlace/GramSection.lean (statements only).

    Part of: Real-place Bessel integrals: band limits, energy and open-cell bound.
    This file: the explicit section is unitary and represents every double coset of the open
    cell. *)
theory Gram_Section
  imports Gram_Section_Bounds
begin

text \<open>Lean \<open>sectionMatrix_mul_frameCols\<close>.\<close>
lemma section_matrix_mul_frame_cols:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> frame_mats \<SS>"
  shows "bmul \<SS> (section_matrix\<^sub>0 \<SS> Z) (frame_cols \<SS>) = section_frame\<^sub>0 \<SS> Z (herm Z)"
  sorry

text \<open>Lean \<open>frameCols_gram_sectionMatrix\<close>.\<close>
lemma frame_cols_gram_section_matrix:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> frame_mats \<SS>"
  shows "bmul \<SS> (bmul \<SS> (herm (frame_cols \<SS>)) (J\<^sub>1 \<SS>)) (bmul \<SS> (section_matrix\<^sub>0 \<SS> Z) (frame_cols \<SS>)) = Z"
  sorry

text \<open>Lean \<open>gramSection Z\<close>: the section \<open>\<gamma>\<^sub>Z\<close>: the element of \<open>G\<^sub>1\<close> with matrix \<open>sectionMatrix\<close> at
  \<open>Z\<close> if \<open>Z\<close> lies in \<open>Shape.openCell\<close> (\<open>det Z \<noteq> 0\<close>, \<open>|\<xi>| < 1\<close>), and the identity otherwise.
  (The Lean definition contains the proof that this matrix lies in \<open>G\<^sub>1\<close>; see
  \<open>gram_section_mem\<close>.)\<close>
definition gram_section ::
  "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "gram_section \<SS> Z = (if Z \<in> open_cell \<SS> then section_matrix\<^sub>0 \<SS> Z else bone \<SS>)"

text \<open>The membership proof inside the Lean definition \<open>gramSection\<close>.\<close>
lemma gram_section_mem:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> frame_mats \<SS>"
  shows "gram_section \<SS> Z \<in> G\<^sub>1 \<SS>"
  sorry

text \<open>Lean \<open>measurable_gramSection\<close>.\<close>
lemma measurable_gram_section:
  fixes \<SS> :: "'k::finite shape"
  shows "gram_section \<SS> \<in> measurable (borel_on (frame_mats \<SS>)) (borel_on (G\<^sub>1 \<SS>))"
  sorry

text \<open>Lean \<open>diagLast_sqrt_mul_inv\<close>.\<close>
lemma diag_last_sqrt_mul_inv:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>"
  shows "fmul \<SS> (diag_last \<SS> (of_real (sqrt (corner_defect \<SS> Z))))
           (diag_last \<SS> (inverse (of_real (sqrt (corner_defect \<SS> Z))))) = fone \<SS>"
  sorry

text \<open>Lean \<open>coe_gramSection\<close>: for \<open>Z\<close> in the open set \<open>\<Omega>\<close>, the matrix underlying the section
  \<open>\<gamma>\<^sub>Z \<in> G\<^sub>1\<close> equals the explicit matrix \<open>sectionMatrix\<close> at \<open>Z\<close>.\<close>
lemma coe_gram_section:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>"
  shows "gram_section \<SS> Z = section_matrix\<^sub>0 \<SS> Z"
  sorry

text \<open>Lean \<open>gramSection_eventuallyEq\<close>: near \<open>Z \<in> \<Omega>\<close> (in the space of frame matrices) the
  section has the matrix \<open>sectionMatrix\<close>.\<close>
lemma gram_section_eventually_eq:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>"
  shows "eventually (\<lambda>Y. Y \<in> frame_mats \<SS> \<longrightarrow> gram_section \<SS> Y = section_matrix\<^sub>0 \<SS> Y) (nhds Z)"
  sorry

text \<open>Lean \<open>realFrameGram_gramSection\<close>: for \<open>Z\<close> in \<open>\<Omega>\<close>, the element \<open>\<gamma>\<^sub>Z\<close> of \<open>G\<^sub>1\<close> has frame
  matrix \<open>Z(\<gamma>\<^sub>Z) = Z\<close>.\<close>
lemma real_frame_gram_gram_section:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>"
  shows "real_frame_gram \<SS> (gram_section \<SS> Z) = Z"
  sorry

text \<open>Lean \<open>exists_eq_mul_gramSection_mul\<close>: if \<open>\<gamma> \<in> G\<^sub>1\<close> has \<open>Z(\<gamma>)\<close> in \<open>\<Omega>\<close>, then
  \<open>\<gamma> = u h \<gamma>\<^bsub>Z(\<gamma>)\<^esub> (u' h')\<inverse>\<close> with \<open>u\<close>, \<open>u'\<close> in the frame-fixing unipotent group \<open>\<UU>\<^sup>0\<close> and
  \<open>h\<close>, \<open>h'\<close> in the image of \<open>U(\<kappa>)\<close>.\<close>
lemma exists_eq_mul_gram_section_mul:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>" and "\<gamma> \<in> G\<^sub>1 \<SS>" and "real_frame_gram \<SS> \<gamma> = Z"
  shows "\<exists>q\<in>unipotent_params \<SS>. \<exists>k\<in>U_kappa. \<exists>r\<in>unipotent_params \<SS>. \<exists>l\<in>U_kappa.
           \<gamma> = bmul \<SS> (bmul \<SS> (bmul \<SS> (unipotent_of \<SS> q) (embed_H \<SS> k)) (gram_section \<SS> Z))
                 (binv \<SS> (bmul \<SS> (unipotent_of \<SS> r) (embed_H \<SS> l)))"
  sorry

end
