(*  Port of New/RealPlace/GramSectionBounds.lean (statements only).

    Part of: Real-place Bessel integrals: band limits, energy and open-cell bound.
    This file: definition of the open-cell section, its domain, differentiability, norm and
    derivative bounds.

    Lean \<open>Z : \<SS>.FrameMat\<close> is \<open>Z \<in> frame_mats \<SS>\<close>. The Lean definitions \<open>sectionFrame\<close> and
    \<open>sectionMatrix\<close> have optional arguments \<open>(W := Z\<^sup>H)\<close> and \<open>(s := \<surd>(1 - \<xi>(Z) \<xi>(W)))\<close>; here all
    arguments are explicit and \<open>section_frame\<^sub>0\<close>, \<open>section_matrix\<^sub>0\<close> are the instances with the
    default values. *)
theory Gram_Section_Bounds
  imports Frame_Norm
begin

text \<open>Lean \<open>invCorner Z\<close>: for a complex \<open>n \<times> n\<close> matrix \<open>Z\<close>, \<open>n = \<rho> + 1\<close> the length of the frame,
  the last diagonal entry \<open>\<xi>\<close> of \<open>Z\<inverse>\<close>.\<close>
definition inv_corner :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> complex" where
  "inv_corner \<SS> Z = finv \<SS> Z (shape_rho \<SS>) (shape_rho \<SS>)"

text \<open>Lean \<open>Shape.openCell\<close>: the set \<open>\<Omega>\<close> of invertible complex \<open>(\<rho>+1) \<times> (\<rho>+1)\<close> matrices \<open>Z\<close> such
  that the last diagonal entry \<open>\<xi>\<close> of \<open>Z\<inverse>\<close> satisfies \<open>|\<xi>| < 1\<close>.\<close>
definition open_cell :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) set" where
  "open_cell \<SS> = {Z \<in> frame_mats \<SS>. fdet \<SS> Z \<noteq> 0 \<and> cmod (inv_corner \<SS> Z) < 1}"

text \<open>Lean \<open>cornerDefect Z\<close>: the real number \<open>1 - |\<xi>|\<^sup>2\<close>, \<open>\<xi>\<close> the last diagonal entry of \<open>Z\<inverse>\<close>.\<close>
definition corner_defect :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> real" where
  "corner_defect \<SS> Z = 1 - (cmod (inv_corner \<SS> Z))\<^sup>2"

text \<open>Lean \<open>IsBoundedInCell Z P\<close>: \<open>Z\<close> lies in \<open>\<Omega>\<close>, and \<open>\<parallel>Z\<parallel>\<close>, \<open>\<parallel>Z\<inverse>\<parallel>\<close> (operator norms) and
  \<open>\<delta>\<^bsup>-1/2\<^esup>\<close> are at most \<open>P\<close>, where \<open>\<delta> = 1 - |\<xi>|\<^sup>2\<close>.\<close>
definition is_bounded_in_cell :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> bool" where
  "is_bounded_in_cell \<SS> Z P \<longleftrightarrow>
     Z \<in> open_cell \<SS> \<and> fnorm \<SS> (finv \<SS> Z) \<le> P \<and> fnorm \<SS> Z \<le> P \<and>
     inverse (sqrt (corner_defect \<SS> Z)) \<le> P"

text \<open>Lean \<open>diagLast x\<close>: for a complex number \<open>x\<close>, the \<open>(\<rho>+1) \<times> (\<rho>+1)\<close> diagonal matrix
  \<open>diag(1, \<dots>, 1, x)\<close>.\<close>
definition diag_last :: "'k shape \<Rightarrow> complex \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "diag_last \<SS> x = mat_diag (fidx \<SS>) (\<lambda>i. if i = shape_rho \<SS> then x else 1)"

text \<open>The default value \<open>s = \<surd>(1 - \<xi>(Z) \<xi>(W))\<close> (complex square root) of the last argument of
  \<open>sectionFrame\<close> and \<open>sectionMatrix\<close>.\<close>
definition section_sqrt :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> complex" where
  "section_sqrt \<SS> Z W = csqrt (1 - inv_corner \<SS> Z * inv_corner \<SS> W)"

text \<open>Lean \<open>sectionCoeff Z W\<close>: for \<open>Z\<close> and \<open>W\<close> (by default \<open>Z\<^sup>H\<close>), the matrix with last row
  \<open>(0, \<dots>, 0, -1)\<close> and other entries \<open>-(W\<inverse>)\<^bsub>a,last\<^esub> (Z\<inverse>)\<^bsub>last,b\<^esub>\<close>, halved unless \<open>b\<close> is last:
  \<open>diagLast 0 - 1 - diagLast 0 * W\<inverse> * (1 - diagLast 2\<inverse>) * Z\<inverse> * diagLast 2\<close>.\<close>
definition section_coeff ::
  "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "section_coeff \<SS> Z W =
     diag_last \<SS> 0 -\<^sub>m fone \<SS>
     -\<^sub>m fmul \<SS> (fmul \<SS> (fmul \<SS> (fmul \<SS> (diag_last \<SS> 0) (finv \<SS> W)) (fone \<SS> -\<^sub>m diag_last \<SS> (1/2)))
                        (finv \<SS> Z))
          (diag_last \<SS> 2)"

text \<open>Lean \<open>sectionFrame Z W s\<close>: the matrix \<open>(F Y + F' diag(1, \<dots>, 1, s)) Z\<close>, with \<open>F\<close> the frame,
  \<open>F' = (e\<^sup>*\<^sub>1, \<dots>, e\<^sup>*\<^sub>\<rho>, x\<^bsub>k\<^sub>0\<^esub>)\<close>, \<open>Y = section_coeff Z W\<close>; its columns are the images of the frame
  under \<open>\<gamma>\<^sub>Z\<close>.\<close>
definition section_frame ::
  "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> complex \<Rightarrow>
    'k bessel_index \<Rightarrow> nat \<Rightarrow> complex" where
  "section_frame \<SS> Z W s =
     fmul \<SS> (fmul \<SS> (frame_cols \<SS>) (section_coeff \<SS> Z W) +\<^sub>m fmul \<SS> (dual_frame_cols \<SS>) (diag_last \<SS> s)) Z"

abbreviation section_frame\<^sub>0 ::
  "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> 'k bessel_index \<Rightarrow> nat \<Rightarrow> complex" where
  "section_frame\<^sub>0 \<SS> Z W \<equiv> section_frame \<SS> Z W (section_sqrt \<SS> Z W)"

text \<open>Lean \<open>sectionMatrix Z W s\<close>: the matrix
  \<open>1 - F F\<^sup>H - F' F'\<^sup>H + S F\<^sup>H + (F W\<inverse> - S Y(W, Z)) diag(1, \<dots>, 1, s\<inverse>) F'\<^sup>H\<close>, with
  \<open>S = section_frame Z W\<close> (with its default last argument), \<open>Y = section_coeff\<close>; by default
  \<open>W = Z\<^sup>H\<close>, \<open>s = \<surd>\<delta>\<close>. In Lean:
  \<open>1 + (sectionFrame Z W - F) * F\<^sup>H + ((F * W\<inverse> - sectionFrame Z W * sectionCoeff W Z) * diagLast s\<inverse> - F') * F'\<^sup>H\<close>.\<close>
definition section_matrix ::
  "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> complex \<Rightarrow>
    'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "section_matrix \<SS> Z W s =
     bone \<SS>
     +\<^sub>m fmul \<SS> (section_frame\<^sub>0 \<SS> Z W -\<^sub>m frame_cols \<SS>) (herm (frame_cols \<SS>))
     +\<^sub>m fmul \<SS> (fmul \<SS> (fmul \<SS> (frame_cols \<SS>) (finv \<SS> W)
                           -\<^sub>m fmul \<SS> (section_frame\<^sub>0 \<SS> Z W) (section_coeff \<SS> W Z))
                    (diag_last \<SS> (inverse s))
               -\<^sub>m dual_frame_cols \<SS>)
          (herm (dual_frame_cols \<SS>))"

text \<open>\<open>sectionMatrix Z\<close> with the default arguments \<open>W = Z\<^sup>H\<close>, \<open>s = \<surd>(1 - \<xi>(Z) \<xi>(Z\<^sup>H))\<close>.\<close>
abbreviation section_matrix\<^sub>0 ::
  "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "section_matrix\<^sub>0 \<SS> Z \<equiv> section_matrix \<SS> Z (herm Z) (section_sqrt \<SS> Z (herm Z))"

text \<open>Lean \<open>gramDiscReal_eq\<close>.\<close>
lemma gram_disc_real_eq:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> frame_mats \<SS>" and "fdet \<SS> Z \<noteq> 0"
  shows "gram_disc_real \<SS> Z = (cmod (fdet \<SS> Z))\<^sup>2 * corner_defect \<SS> Z"
  sorry

text \<open>Lean \<open>mem_openCell_iff\<close>.\<close>
lemma mem_open_cell_iff:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> frame_mats \<SS>"
  shows "Z \<in> open_cell \<SS> \<longleftrightarrow> 0 < gram_disc_real \<SS> Z"
  sorry

text \<open>Lean \<open>continuous_gramDiscReal\<close>.\<close>
lemma continuous_gram_disc_real:
  fixes \<SS> :: "'k::finite shape"
  shows "continuous_on (frame_mats \<SS>) (gram_disc_real \<SS>)"
  sorry

text \<open>Lean \<open>isOpen_openCell\<close>: the open cell, the domain of the double coset section, is an
  open set (of the space of frame matrices).\<close>
lemma is_open_open_cell:
  fixes \<SS> :: "'k::finite shape"
  shows "openin (top_of_set (frame_mats \<SS>)) (open_cell \<SS>)"
  sorry

text \<open>Lean \<open>differentiableAt_sectionMatrix_uncurry\<close>: for \<open>Z\<close>, \<open>W\<close> in \<open>\<Omega>\<close> the map
  \<open>(Z, W) \<mapsto> sectionMatrix Z W\<close> (default last argument) is complex differentiable at \<open>(Z, W)\<close>.\<close>
lemma differentiable_at_section_matrix_uncurry:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>" and "W \<in> open_cell \<SS>"
  shows "\<exists>D D'. has_mat_fderiv2 UNIV (fidx \<SS>) (fidx \<SS>) (bidx \<SS>) (bidx \<SS>)
                  (\<lambda>Y V. section_matrix \<SS> Y V (section_sqrt \<SS> Y V)) D D' Z W"
  sorry

text \<open>Lean \<open>cornerDefect_pos\<close>.\<close>
lemma corner_defect_pos:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>"
  shows "0 < corner_defect \<SS> Z"
  sorry

text \<open>Lean \<open>sqrt_eq_sqrt_cornerDefect\<close>.\<close>
lemma sqrt_eq_sqrt_corner_defect:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>"
  shows "section_sqrt \<SS> Z (herm Z) = of_real (sqrt (corner_defect \<SS> Z))"
  sorry

text \<open>Lean \<open>differentiableAt_sectionMatrix\<close>: for \<open>Z\<close> in the open set \<open>\<Omega>\<close> (\<open>Z\<close> invertible, with
  last diagonal entry of \<open>Z\<inverse>\<close> of absolute value less than 1), the matrix-valued map
  \<open>sectionMatrix\<close>, as a function of its matrix argument, is real-differentiable at \<open>Z\<close>.\<close>
lemma differentiable_at_section_matrix:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>"
  shows "\<exists>D. has_mat_fderiv \<real> (fidx \<SS>) (fidx \<SS>) (bidx \<SS>) (bidx \<SS>) (section_matrix\<^sub>0 \<SS>) D Z"
  sorry

text \<open>Lean \<open>norm_sectionMatrix_le\<close>: let \<open>r > 0\<close>, \<open>P \<ge> 8\<close>, and let every \<open>y\<close> within \<open>r\<close> of \<open>Z\<close> lie
  in \<open>\<Omega>\<close> with \<open>\<parallel>y\<inverse>\<parallel>, \<parallel>y\<parallel>, \<delta>(y)\<^bsup>-1/2\<^esup> \<le> P\<close>. Then the matrix of \<open>\<gamma>\<^sub>Z\<close> has norm \<open>\<le> P\<^sup>1\<^sup>2\<close>, and its real
  derivative in \<open>Z\<close> has norm \<open>\<le> 2 P\<^sup>1\<^sup>2 / r\<close>. (Lean: \<open>\<parallel>fderiv \<real> sectionMatrix Z\<parallel> \<le> 2 * P ^ 12 / r\<close>,
  the operator norm of the derivative, which exists by \<open>differentiable_at_section_matrix\<close>.)\<close>
lemma norm_section_matrix_le:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> open_cell \<SS>" and "0 < r" and "8 \<le> P"
    and "\<forall>y\<in>mat_ball (fidx \<SS>) (fidx \<SS>) Z r. is_bounded_in_cell \<SS> y P"
  shows "bnorm \<SS> (section_matrix\<^sub>0 \<SS> Z) \<le> P ^ 12 \<and>
         (\<exists>D. has_mat_fderiv \<real> (fidx \<SS>) (fidx \<SS>) (bidx \<SS>) (bidx \<SS>) (section_matrix\<^sub>0 \<SS>) D Z \<and>
              (\<forall>H\<in>frame_mats \<SS>. bnorm \<SS> (D H) \<le> 2 * P ^ 12 / r * fnorm \<SS> H))"
  sorry

end
