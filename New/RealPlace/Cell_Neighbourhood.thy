(*  Port of New/RealPlace/CellNeighbourhood.lean (statements only).

    Part of: Real-place Bessel integrals: band limits, energy and open-cell bound.
    This file: Jacobian and injectivity of the open-cell double coset chart of U(p,q). Explicit
    perturbation bounds for determinant, inverse and discriminant near an open-cell matrix. *)
theory Cell_Neighbourhood
  imports Gram_Section
begin

section \<open>The parameter space of the chart\<close>

text \<open>The parameter space of Lean \<open>openCellChart\<close>,
  \<open>\<SS>.FrameMat \<times> (\<real> \<times> ({i // i \<noteq> k\<^sub>0} \<rightarrow> \<complex>)) \<times> \<SS>.UnipotentParams \<times> Matrix \<kappa> \<kappa> \<real> \<times> \<SS>.UnipotentParams\<close>.
  A function on \<open>{i // i \<noteq> k\<^sub>0}\<close> is a function on \<open>'k\<close> that vanishes at \<open>k\<^sub>0\<close>.\<close>
type_synonym 'k chart_params =
  "(nat \<Rightarrow> nat \<Rightarrow> complex) \<times> (real \<times> ('k \<Rightarrow> complex)) \<times> 'k unipotent_params \<times> ('k \<Rightarrow> 'k \<Rightarrow> real) \<times>
   'k unipotent_params"

definition chart_params :: "'k shape \<Rightarrow> 'k chart_params set" where
  "chart_params \<SS> =
     frame_mats \<SS> \<times> (UNIV \<times> vec_on (- {shape_k0 \<SS>})) \<times> unipotent_params \<SS> \<times> UNIV \<times> unipotent_params \<SS>"

text \<open>Lebesgue measure on the vectors with free entries in the finite set \<open>S\<close> (and 0 outside).\<close>
definition vec_lborel :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a::euclidean_space) measure" where
  "vec_lborel S = distr (Pi\<^sub>M S (\<lambda>_. lborel)) (borel_on (vec_on S)) (\<lambda>f i. if i \<in> S then f i else 0)"

text \<open>Mathlib's \<open>volume\<close> on the parameter space: the product of the Lebesgue measures.\<close>
definition chart_params_lborel :: "'k::finite shape \<Rightarrow> 'k chart_params measure" where
  "chart_params_lborel \<SS> =
     mat_lborel (fidx \<SS>) (fidx \<SS>) \<Otimes>\<^sub>M (lborel \<Otimes>\<^sub>M vec_lborel (- {shape_k0 \<SS>})) \<Otimes>\<^sub>M
     unipotent_params_lborel \<SS> \<Otimes>\<^sub>M mat_lborel UNIV UNIV \<Otimes>\<^sub>M unipotent_params_lborel \<SS>"

text \<open>The real vector space structure of the parameter space (componentwise).\<close>
definition cp_add :: "'k chart_params \<Rightarrow> 'k chart_params \<Rightarrow> 'k chart_params" where
  "cp_add p p' = (case (p, p') of
     ((Z, (t, c), (a, b), \<eta>, (a', b')), (Z2, (t2, c2), (a2, b2), \<eta>2, (a3, b3))) \<Rightarrow>
       (Z +\<^sub>m Z2, (t + t2, \<lambda>i. c i + c2 i), (a +\<^sub>m a2, b +\<^sub>m b2), \<eta> +\<^sub>m \<eta>2, (a' +\<^sub>m a3, b' +\<^sub>m b3)))"

definition cp_smul :: "real \<Rightarrow> 'k chart_params \<Rightarrow> 'k chart_params" where
  "cp_smul x p = (case p of (Z, (t, c), (a, b), \<eta>, (a', b')) \<Rightarrow>
       (of_real x *\<^sub>m Z, (x * t, \<lambda>i. of_real x * c i), (of_real x *\<^sub>m a, x *\<^sub>m b), x *\<^sub>m \<eta>,
        (of_real x *\<^sub>m a', x *\<^sub>m b')))"

text \<open>Mathlib \<open>HasFDerivAt f D y\<close> (real derivative) for a map \<open>f\<close> from the real matrices on
  \<open>I \<times> J\<close> (finite) to complex matrices on finite index sets: \<open>D\<close> is real linear and the
  remainder is \<open>o\<close> of the maximum norm, entrywise.\<close>
definition has_rmat_fderiv ::
  "'i set \<Rightarrow> 'j set \<Rightarrow> (('i \<Rightarrow> 'j \<Rightarrow> real) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow>
    (('i \<Rightarrow> 'j \<Rightarrow> real) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> real) \<Rightarrow> bool" where
  "has_rmat_fderiv I J f D y \<longleftrightarrow>
     (\<forall>X\<in>mat_on I J. \<forall>Y\<in>mat_on I J. D (X +\<^sub>m Y) = D X +\<^sub>m D Y) \<and>
     (\<forall>c. \<forall>X\<in>mat_on I J. D (c *\<^sub>m X) = of_real c *\<^sub>m D X) \<and>
     (\<forall>e>0. \<exists>d>0. \<forall>x\<in>mat_on I J. (\<forall>i\<in>I. \<forall>j\<in>J. \<bar>x i j - y i j\<bar> < d) \<longrightarrow>
        (\<forall>p q. cmod (f x p q - f y p q - D (x -\<^sub>m y) p q)
                 \<le> e * (MAX ij\<in>I \<times> J. \<bar>x (fst ij) (snd ij) - y (fst ij) (snd ij)\<bar>)))"

section \<open>The chart\<close>

text \<open>Lean \<open>openCellChart\<close>: the chart \<open>(Z, \<theta>, q, \<eta>, q') \<mapsto> u(q) c(\<theta>) \<gamma>\<^sub>Z (u(q') c(\<eta>))\<inverse>\<close> of \<open>G\<^sub>1\<close>, with
  \<open>u = unipotent_of\<close> and \<open>c\<close> the Cayley chart of \<open>H = U(X\<^sub>0)\<close>, at \<open>\<theta>\<close> after the coordinate change
  \<open>skew_column_equiv\<close>.\<close>
definition open_cell_chart ::
  "'k::finite shape \<Rightarrow> 'k chart_params \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "open_cell_chart \<SS> p = (case p of (Z, \<theta>, q, \<eta>, r) \<Rightarrow>
     bmul \<SS>
       (bmul \<SS>
          (bmul \<SS> (unipotent_of \<SS> q)
             (embed_H \<SS> (cayley_chart UNIV (mat_one UNIV) (skew_column_equiv (shape_k0 \<SS>) (\<theta>, mzero)))))
          (gram_section \<SS> Z))
       (binv \<SS> (bmul \<SS> (unipotent_of \<SS> r) (embed_H \<SS> (cayley_chart UNIV (mat_one UNIV) \<eta>)))))"

text \<open>Lean \<open>chartCoords\<close>: the real-linear map from square matrices \<open>S\<close> to the parameter space
  of the chart \<open>openCellChart\<close> that reads each parameter from a block of \<open>S\<close>; its
  \<open>Z\<close>-component is \<open>F'\<^sup>H S F\<close>, with \<open>F = frame_cols\<close> and \<open>F' = dual_frame_cols\<close>. With
  \<open>r i = z\<close> for \<open>i = k\<^sub>0\<close> and \<open>r i = x\<^sub>i\<close> otherwise, and \<open>sc = skew_coords S\<close>: the
  \<open>\<theta>\<close>-component is \<open>(A\<^bsub>k\<^sub>0k\<^sub>0\<^esub>, column k\<^sub>0 of skew_of_real A off the diagonal)\<close> for
  \<open>A = sc\<close> on the rows and columns \<open>r\<close>; the \<open>q\<close>-component is (\<open>S\<close> on the rows \<open>e\<^sub>a\<close> and
  columns \<open>r\<close>, \<open>sc\<close> on the rows and columns \<open>e\<^sub>a\<close>); the last components are \<open>-sc\<close> on
  \<open>X\<^sub>0 \<times> X\<^sub>0\<close>, \<open>-S\<close> on the rows \<open>e\<^sup>*\<^sub>a\<close> and columns \<open>X\<^sub>0\<close>, \<open>-sc\<close> on the rows and columns \<open>e\<^sup>*\<^sub>a\<close>.\<close>
definition chart_coords ::
  "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> 'k chart_params" where
  "chart_coords \<SS> S =
     (let R = {..<shape_rho \<SS>};
          k0 = shape_k0 \<SS>;
          r = (\<lambda>i. if i = k0 then IdxZ else IdxX i);
          sc = skew_coords S;
          A = (\<lambda>i j. sc (r i) (r j))
      in (bmul \<SS> (bmul \<SS> (herm (dual_frame_cols \<SS>)) S) (frame_cols \<SS>),
          (A k0 k0, \<lambda>i. if i = k0 then 0 else skew_of_real A i k0),
          (\<lambda>a j. if a \<in> R then S (IdxE a) (r j) else 0,
           \<lambda>a b. if a \<in> R \<and> b \<in> R then sc (IdxE a) (IdxE b) else 0),
          (\<lambda>i j. - sc (IdxX i) (IdxX j)),
          (\<lambda>a j. if a \<in> R then - S (IdxEStar a) (IdxX j) else 0,
           \<lambda>a b. if a \<in> R \<and> b \<in> R then - sc (IdxEStar a) (IdxEStar b) else 0)))"

text \<open>Lean \<open>besselTangent\<close>: the real-linear map
  \<open>(\<eta>, b, c) \<mapsto> (W \<eta> + D b) W\<^sup>H + (D sk(c) - W b\<^sup>H) D\<^sup>H\<close>, where \<open>W\<close>, \<open>D\<close> have columns \<open>x\<^sub>i\<close>, \<open>e\<^sup>*\<^sub>a\<close>
  and \<open>sk\<close> is \<open>skew_of_real\<close>; \<open>\<eta>\<close> is a complex \<open>\<kappa> \<times> \<kappa>\<close> matrix and \<open>(b, c)\<close> a pair of
  \<open>Shape.UnipotentParams\<close>.\<close>
definition bessel_tangent ::
  "'k::finite shape \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> complex) \<times> 'k unipotent_params \<Rightarrow>
    'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "bessel_tangent \<SS> p = (case p of (\<eta>, b, c) \<Rightarrow>
     (let R = {..<shape_rho \<SS>}; W = definite_cols; D = dual_cols \<SS>
      in mat_mul UNIV (mat_mul UNIV W \<eta> +\<^sub>m mat_mul R D b) (herm W)
         +\<^sub>m mat_mul R (mat_mul R D (skew_of_real c) -\<^sub>m mat_mul UNIV W (herm b)) (herm D)))"

(* TODO: logDerivU_unipotentOf_mul_embedH

lemma logDerivU_unipotentOf_mul_embedH {\<SS> : Shape} {V} [NormedAddCommGroup V] [NormedSpace \<real> V]
  {z' : V \<rightarrow>L[\<real>] _ \<times> \<SS>.UnipotentParams} {z p} (hz : HasFDerivAt z z' p) :
  let F p := unipotentOf (z p).2 * embedH (cayleyChart 1 (z p).1); DifferentiableAtU F p \<and> \<forall> v,
    let (\<eta>, b, c) := z' v; logDerivU F p v = besselTangent (logDerivU (cayleyChart 1) (z p).1 \<eta>,
      b * (cayleyChart 1 (z p).1).1.1, c + skewCoords (skewAdjointPart \<real> ((z p).2.1 * b\<^sup>H)))

  (Here \<open>logDerivU \<Phi> p = (v \<mapsto> \<Phi>(p)\<^sup>H J (fderiv \<real> \<Phi> p v))\<close>, \<open>DifferentiableAtU \<Phi> p\<close> is real
  differentiability of the matrix of \<open>\<Phi>\<close> at \<open>p\<close>.)
  Reason: the statement is about the Fr\'echet derivative of a map \<open>z\<close> from an arbitrary real
  normed space into the product \<open>Matrix \<kappa> \<kappa> \<real> \<times> Matrix (Fin \<rho>) \<kappa> \<complex> \<times> Matrix (Fin \<rho>) (Fin \<rho>) \<real>\<close> and about
  \<open>fderiv\<close> of the Cayley chart on \<open>Matrix \<kappa> \<kappa> \<real>\<close> as a linear map. In this encoding matrices are
  functions, and function and tuple types carry no vector space or normed structure (no
  \<open>real_vector\<close> instance for \<open>fun\<close> in the session), so \<open>HasFDerivAt\<close>/\<open>fderiv\<close> with such
  codomains and domains cannot be written with HOL-Analysis' \<open>has_derivative\<close>; it would need an
  entrywise reformulation of all four derivatives. Auxiliary to \<open>open_cell_chart_jacobian\<close>. *)

text \<open>Lean \<open>exists_symm_eq_chartCoords_skewOfReal\<close>: there is a measure-preserving real linear
  equivalence \<open>e\<close> of the parameter space with the real square matrices whose inverse is
  \<open>chartCoords \<circ> skewOfReal\<close>. As that composition is real linear by construction, this says:
  \<open>chart_coords \<circ> skew_of_real\<close> is a bijection from the real square matrices onto the parameter
  space, and its inverse \<open>e\<close> maps the volume of the parameter space to Lebesgue measure.\<close>
lemma exists_symm_eq_chart_coords_skew_of_real:
  fixes \<SS> :: "'k::finite shape"
  shows "\<exists>e. bij_betw e (chart_params \<SS>) (bmats \<SS>) \<and>
             distr (chart_params_lborel \<SS>) (mat_lborel (bidx \<SS>) (bidx \<SS>)) e = mat_lborel (bidx \<SS>) (bidx \<SS>) \<and>
             e \<in> measurable (chart_params_lborel \<SS>) (mat_lborel (bidx \<SS>) (bidx \<SS>)) \<and>
             (\<forall>y\<in>bmats \<SS>. e (chart_coords \<SS> (skew_of_real y)) = y)"
  sorry

text \<open>Lean \<open>openCellChart_jacobian\<close>: for some measure-preserving real-linear identification \<open>e\<close>
  of the parameter space (with the real square matrices), at every \<open>p\<close> with \<open>Z\<close> in \<open>\<Omega>\<close> the chart
  \<open>openCellChart\<close> is differentiable and its logarithmic derivative has \<open>|det|\<close> equal to
  \<open>\<gg>(Z)\<^bsup>|\<kappa>|-1\<^esup>\<close> times two Cayley weights \<open>cayleyDensity\<close>; \<open>\<gg>(Z) = |det Z|\<^sup>2 - |D\<^sub>\<rho>|\<^sup>2\<close>
  (\<open>gramDiscReal\<close>), \<open>D\<^sub>\<rho>\<close> the leading principal minor of order \<open>\<rho>\<close> of \<open>Z\<close>.

  Lean: \<open>\<exists> e : _ \<simeq>\<^sub>l[\<real>] _, MeasurePreserving e \<and> \<forall> p \<in> \<SS>.openCell \<times>\<^sup>s Set.univ,
    DifferentiableAtU openCellChart p \<and>
    |(e.symm.1 \<circ>\<^sub>l skewCoords \<circ>\<^sub>l logDerivU openCellChart p).det| = gramDiscReal p.1 ^ (\<SS>.k - 1) *
      (cayleyDensity 1 (skewColumnEquiv \<SS>.k\<^sub>0 (p.2.1, 0)) * cayleyDensity 1 p.2.2.2.1)\<close>,
  with \<open>logDerivU \<Phi> p v = \<Phi>(p)\<^sup>H J\<^sub>1 (fderiv \<real> \<Phi> p v)\<close>.

  Restatement in coordinates: \<open>E\<close> is \<open>e.symm\<close>, a real linear bijection from the real square
  matrices onto the parameter space that maps Lebesgue measure to the volume. The chart is
  differentiable at \<open>p = E y\<close> iff \<open>\<Psi> = openCellChart \<circ> E\<close> is differentiable at \<open>y\<close>, with
  derivative \<open>D = fderiv openCellChart p \<circ> E\<close>; and the endomorphism
  \<open>e.symm \<circ> skewCoords \<circ> logDerivU openCellChart p\<close> of the parameter space is conjugate under
  \<open>e\<close> to the endomorphism \<open>X \<mapsto> skewCoords (\<Psi>(y)\<^sup>H J\<^sub>1 (D X))\<close> of the real square matrices, whose
  determinant is that of its matrix in the basis of matrix units.\<close>
lemma open_cell_chart_jacobian:
  fixes \<SS> :: "'k::finite shape"
  shows "\<exists>E. bij_betw E (bmats \<SS>) (chart_params \<SS>) \<and>
             (\<forall>X\<in>bmats \<SS>. \<forall>Y\<in>bmats \<SS>. E (X +\<^sub>m Y) = cp_add (E X) (E Y)) \<and>
             (\<forall>c. \<forall>X\<in>bmats \<SS>. E (c *\<^sub>m X) = cp_smul c (E X)) \<and>
             E \<in> measurable (mat_lborel (bidx \<SS>) (bidx \<SS>)) (chart_params_lborel \<SS>) \<and>
             distr (mat_lborel (bidx \<SS>) (bidx \<SS>)) (chart_params_lborel \<SS>) E = chart_params_lborel \<SS> \<and>
             (\<forall>y\<in>bmats \<SS>. fst (E y) \<in> open_cell \<SS> \<longrightarrow>
                (\<exists>D. has_rmat_fderiv (bidx \<SS>) (bidx \<SS>) (\<lambda>x. open_cell_chart \<SS> (E x)) D y \<and>
                   \<bar>mat_det (bidx \<SS> \<times> bidx \<SS>)
                      (\<lambda>ab cd. skew_coords
                         (bmul \<SS> (bmul \<SS> (herm (open_cell_chart \<SS> (E y))) (J\<^sub>1 \<SS>))
                            (D (\<lambda>i j. if (i, j) = cd then 1 else 0)))
                         (fst ab) (snd ab))\<bar>
                   = (case E y of (Z, \<theta>, q, \<eta>, r) \<Rightarrow>
                        gram_disc_real \<SS> Z ^ (shape_k \<SS> - 1) *
                        (cayley_density UNIV (mat_one UNIV) (skew_column_equiv (shape_k0 \<SS>) (\<theta>, mzero)) *
                         cayley_density UNIV (mat_one UNIV) \<eta>))))"
  sorry

text \<open>Lean \<open>openCellChart_injOn\<close>: the chart \<open>openCellChart\<close> is injective where \<open>Z\<close> lies in the
  open cell.\<close>
lemma open_cell_chart_inj_on:
  fixes \<SS> :: "'k::finite shape"
  shows "inj_on (open_cell_chart \<SS>) {p \<in> chart_params \<SS>. fst p \<in> open_cell \<SS>}"
  sorry

text \<open>Lean \<open>mem_openCell_and_bounds_of_near\<close>: let \<open>M \<ge> 8(\<rho>+1)\<close>, \<open>\<gg>(Z) \<ge> M\<inverse>\<close>, all \<open>|Z\<^sub>a\<^sub>b| \<le> M\<^sup>2\<close>,
  \<open>P \<ge> M\<^bsup>9(\<rho>+1)\<^esup>\<close> and \<open>\<parallel>Z' - Z\<parallel> < P\<^bsup>-6\<^esup>\<close>. Then \<open>\<gg>(Z') \<ge> \<gg>(Z)/2\<close>, \<open>Z'\<close> lies in \<open>\<Omega>\<close>, and
  \<open>\<parallel>Z'\<inverse>\<parallel>, \<parallel>Z'\<parallel>, \<delta>(Z')\<^bsup>-1/2\<^esup> \<le> P\<close>, with \<open>\<delta> = corner_defect\<close>.\<close>
lemma mem_open_cell_and_bounds_of_near:
  fixes \<SS> :: "'k::finite shape"
  assumes "Z \<in> frame_mats \<SS>"
    and "inverse M \<le> gram_disc_real \<SS> Z"
    and "8 * (real (shape_rho \<SS>) + 1) \<le> M"
    and "\<forall>a\<in>fidx \<SS>. \<forall>b\<in>fidx \<SS>. cmod (Z a b) \<le> M\<^sup>2"
    and "M ^ (9 * shape_n \<SS>) \<le> P"
    and "Z' \<in> mat_ball (fidx \<SS>) (fidx \<SS>) Z (inverse (P ^ 6))"
  shows "gram_disc_real \<SS> Z / 2 \<le> gram_disc_real \<SS> Z' \<and> is_bounded_in_cell \<SS> Z' P"
  sorry

text \<open>Lean \<open>euclidean_enorm_sq_eq_sum\<close>.\<close>
lemma euclidean_enorm_sq_eq_sum:
  fixes I :: "'i set" and u :: "'i \<Rightarrow> complex"
  assumes "finite I"
  shows "(ennreal (vnorm2 I u))\<^sup>2 = (\<Sum>i\<in>I. (ennreal (cmod (u i)))\<^sup>2)"
  sorry

end
