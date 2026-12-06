(*  Prerequisites of the port of
      New/RealPlace/{FrameNorm, GramSectionBounds, GramSection, CellNeighbourhood, BesselOrthonormal,
                     SobolevCell, OpenCellBound, VolumeKernel}.lean:
    the notions of unported Lean files that these files use, over the complex numbers.
      Lib/DiscreteSeries/Bessel/UnipotentCoords.lean  (G\<^sub>1, J\<^sub>1, frame columns, frameVector,
                                                       realFrameGram, unipotentOf, embedH, liftUnitri,
                                                       besselHaar\<^sub>0, besselHaar, besselQuotMeasure)
      Lib/DiscreteSeries/Haar/{UnitaryNorm, CompactDualMeasure, HaarColumnChart}.lean
                                                      (skewOfReal, skewCoords, cayleyChart, haarU, volU,
                                                       skewColumnEquiv)
      Lib/General/Measure/SubgroupIntegral.lean       (orbitMeasure, for the Bessel subgroup)
      Lib/DiscreteSeries/Bruhat/BigCell.lean          (IsL2Contraction)
      Lib/Adelic/Poincare/MiddleGroupEmbedding.lean   (toBesselH)
    and, marked DUPLICATE-OF, the notions of New/Filling that another port owns.

    Encoding (continuing RealPlace_Prereqs).
    \<^item> Functions have no pointwise ring structure in this session, so matrix sums, differences and
      scalar multiples are the explicit \<open>+\<^sub>m\<close>, \<open>-\<^sub>m\<close>, \<open>*\<^sub>m\<close>.
    \<^item> Lean \<open>Fin (\<rho>+1)\<close> is the set \<open>fidx \<SS> = {..\<rho>}\<close>; \<open>\<SS>.FrameMat\<close> is \<open>frame_mats \<SS>\<close>, the functions
      \<open>nat \<Rightarrow> nat \<Rightarrow> complex\<close> that vanish outside \<open>fidx \<SS> \<times> fidx \<SS>\<close>.
    \<^item> Lean \<open>\<SS>.G\<^sub>1\<close> is the SET \<open>G\<^sub>1 \<SS>\<close> of matrices; \<open>y.1.1\<close> is \<open>y\<close> itself, the product is \<open>bmul \<SS>\<close>,
      the inverse \<open>binv \<SS>\<close>. Statements about \<open>y : \<SS>.G\<^sub>1\<close> carry the hypothesis \<open>y \<in> G\<^sub>1 \<SS>\<close>.
    \<^item> The norm of a matrix is the \<open>L\<^sup>2\<close> operator norm \<open>opnorm I J\<close> (Lean \<open>Matrix.Norms.L2Operator\<close>),
      the norm of a vector of \<open>EuclideanSpace \<complex> I\<close> is \<open>vnorm2 I\<close>.
    \<^item> Topology and Borel sets of matrices are those of the function type (product topology,
      HOL-Analysis); a measure on a set of matrices has that set as its space
      (\<open>restrict_space borel\<close>), so that integrals only see the values of the integrand on it.
      Lean \<open>Measurable f\<close> for \<open>f\<close> on \<open>G\<^sub>1\<close> is \<open>f \<in> borel_measurable (borel_on (G\<^sub>1 \<SS>))\<close>. *)
theory RealPlace_Bessel_Prereqs
  imports RealPlace_Prereqs
begin

section \<open>Entrywise matrix arithmetic\<close>

definition madd :: "('i \<Rightarrow> 'j \<Rightarrow> 'a::plus) \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'j \<Rightarrow> 'a" (infixl "+\<^sub>m" 65) where
  "X +\<^sub>m Y = (\<lambda>i j. X i j + Y i j)"

definition msub :: "('i \<Rightarrow> 'j \<Rightarrow> 'a::minus) \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'j \<Rightarrow> 'a" (infixl "-\<^sub>m" 65) where
  "X -\<^sub>m Y = (\<lambda>i j. X i j - Y i j)"

definition mneg :: "('i \<Rightarrow> 'j \<Rightarrow> 'a::uminus) \<Rightarrow> 'i \<Rightarrow> 'j \<Rightarrow> 'a" where
  "mneg X = (\<lambda>i j. - X i j)"

definition msmul :: "'a::times \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'j \<Rightarrow> 'a" (infixr "*\<^sub>m" 75) where
  "c *\<^sub>m X = (\<lambda>i j. c * X i j)"

text \<open>The zero matrix.\<close>
abbreviation mzero :: "'i \<Rightarrow> 'j \<Rightarrow> 'a::zero" where "mzero \<equiv> (\<lambda>_ _. 0)"

text \<open>Lean \<open>inclMatrix R u\<close> (Lib/General/Groups/ValuationPair.lean) for an arbitrary map \<open>u\<close> of
  the column index set \<open>M\<close> to the row indices: the matrix with entry 1 at \<open>(u a, a)\<close>, \<open>a \<in> M\<close>;
  its columns are the basis vectors \<open>u a\<close>. (\<open>incl_matrix\<close> of RealPlace_Prereqs is the case of
  the inclusion of a subset.)\<close>
definition incl_mat :: "'m set \<Rightarrow> ('m \<Rightarrow> 'n) \<Rightarrow> 'n \<Rightarrow> 'm \<Rightarrow> 'a::comm_ring_1" where
  "incl_mat M u = (\<lambda>i a. if a \<in> M \<and> i = u a then 1 else 0)"

section \<open>Euclidean norms and the operator norm\<close>

text \<open>The norm of \<open>EuclideanSpace \<complex> I\<close>.\<close>
definition vnorm2 :: "'i set \<Rightarrow> ('i \<Rightarrow> complex) \<Rightarrow> real" where
  "vnorm2 I v = sqrt (\<Sum>i\<in>I. (cmod (v i))\<^sup>2)"

text \<open>The inner product of \<open>EuclideanSpace \<complex> I\<close>, conjugate linear in the first argument
  (Mathlib \<open>\<langle>v, w\<rangle>_\<complex>\<close>).\<close>
definition cinner :: "'i set \<Rightarrow> ('i \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> complex) \<Rightarrow> complex" where
  "cinner I v w = (\<Sum>i\<in>I. cnj (v i) * w i)"

text \<open>Mathlib's \<open>L\<^sup>2\<close> operator norm of a matrix with rows \<open>I\<close> and columns \<open>J\<close>
  (\<open>Matrix.Norms.L2Operator\<close>): the norm of \<open>v \<mapsto> X v\<close> between Euclidean spaces.\<close>
definition opnorm :: "'i set \<Rightarrow> 'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> real" where
  "opnorm I J X = (SUP v\<in>{v. vnorm2 J v \<le> 1}. vnorm2 I (mat_vec J X v))"

text \<open>The open ball of matrices on \<open>I \<times> J\<close> for the operator norm (Mathlib \<open>Metric.ball\<close> with
  the \<open>L\<^sup>2\<close> operator norm).\<close>
definition mat_ball :: "'i set \<Rightarrow> 'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> complex) set" where
  "mat_ball I J Z r = {Y \<in> mat_on I J. opnorm I J (Y -\<^sub>m Z) < r}"

text \<open>The Borel \<open>\<sigma>\<close>-algebra of a set of matrices (or of any subset of a topological space).\<close>
abbreviation borel_on :: "'a::topological_space set \<Rightarrow> 'a measure" where
  "borel_on S \<equiv> restrict_space borel S"

section \<open>Derivatives of matrix valued maps of matrices\<close>

text \<open>\<open>D\<close> is additive, homogeneous for the scalars in \<open>K\<close> (\<open>\<real>\<close> or \<open>UNIV\<close>), and maps matrices on
  \<open>I \<times> J\<close> to matrices on \<open>I' \<times> J'\<close>: a \<open>K\<close>-linear map of matrix spaces.\<close>
definition mat_linear ::
  "complex set \<Rightarrow> 'i set \<Rightarrow> 'j set \<Rightarrow> 'p set \<Rightarrow> 'q set \<Rightarrow>
    (('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow> bool" where
  "mat_linear K I J I' J' D \<longleftrightarrow>
     (\<forall>X\<in>mat_on I J. \<forall>Y\<in>mat_on I J. D (X +\<^sub>m Y) = D X +\<^sub>m D Y) \<and>
     (\<forall>c\<in>K. \<forall>X\<in>mat_on I J. D (c *\<^sub>m X) = c *\<^sub>m D X) \<and>
     (\<forall>X\<in>mat_on I J. D X \<in> mat_on I' J')"

text \<open>Mathlib \<open>HasFDerivAt f D Z\<close> for a map \<open>f\<close> from the matrices on \<open>I \<times> J\<close> to the matrices on
  \<open>I' \<times> J'\<close> (finite index sets), with \<open>D\<close> linear over \<open>K\<close>: \<open>K = \<real>\<close> for the real derivative,
  \<open>K = UNIV\<close> for the complex one. (On these finite dimensional spaces linear maps are
  continuous and all norms are equivalent; the operator norms are used.)\<close>
definition has_mat_fderiv ::
  "complex set \<Rightarrow> 'i set \<Rightarrow> 'j set \<Rightarrow> 'p set \<Rightarrow> 'q set \<Rightarrow>
    (('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow> (('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow>
    ('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> bool" where
  "has_mat_fderiv K I J I' J' f D Z \<longleftrightarrow>
     mat_linear K I J I' J' D \<and>
     (\<forall>e>0. \<exists>d>0. \<forall>Y\<in>mat_on I J. opnorm I J (Y -\<^sub>m Z) < d \<longrightarrow>
        opnorm I' J' (f Y -\<^sub>m f Z -\<^sub>m D (Y -\<^sub>m Z)) \<le> e * opnorm I J (Y -\<^sub>m Z))"

text \<open>The same for a map of two matrix arguments on \<open>I \<times> J\<close>, at the point \<open>(Z, W)\<close>; the
  derivative is \<open>(H, H') \<mapsto> D H + D' H'\<close> and the norm of a pair is the maximum (Mathlib's
  norm of a product).\<close>
definition has_mat_fderiv2 ::
  "complex set \<Rightarrow> 'i set \<Rightarrow> 'j set \<Rightarrow> 'p set \<Rightarrow> 'q set \<Rightarrow>
    (('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow>
    (('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow> (('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> 'p \<Rightarrow> 'q \<Rightarrow> complex) \<Rightarrow>
    ('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> complex) \<Rightarrow> bool" where
  "has_mat_fderiv2 K I J I' J' f D D' Z W \<longleftrightarrow>
     mat_linear K I J I' J' D \<and> mat_linear K I J I' J' D' \<and>
     (\<forall>e>0. \<exists>d>0. \<forall>Y\<in>mat_on I J. \<forall>V\<in>mat_on I J.
        max (opnorm I J (Y -\<^sub>m Z)) (opnorm I J (V -\<^sub>m W)) < d \<longrightarrow>
        opnorm I' J' (f Y V -\<^sub>m f Z W -\<^sub>m (D (Y -\<^sub>m Z) +\<^sub>m D' (V -\<^sub>m W)))
          \<le> e * max (opnorm I J (Y -\<^sub>m Z)) (opnorm I J (V -\<^sub>m W)))"

section \<open>The complex unitary group \<open>G\<^sub>1\<close> and its frame\<close>

text \<open>Lean \<open>Shape.J\<^sub>1\<close>: the complex Gram matrix of the whole space in the standard basis: \<open>\<rho>\<close>
  hyperbolic planes, 1 on \<open>X\<^sub>0\<close> and \<open>-1\<close> at \<open>z\<close>.\<close>
abbreviation J\<^sub>1 :: "'k shape \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "J\<^sub>1 \<SS> \<equiv> split_gram \<SS> (middle_gram 1)"

text \<open>Lean \<open>Shape.G\<^sub>1\<close>: the unitary group of \<open>J\<^sub>1\<close>.\<close>
abbreviation G\<^sub>1 :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) set" where
  "G\<^sub>1 \<SS> \<equiv> form_G \<SS> (middle_gram 1)"

text \<open>The subgroups \<open>besselU\<close>, \<open>besselU0\<close>, \<open>besselH\<close>, \<open>besselS\<close> of \<open>G\<^sub>1\<close>.\<close>
abbreviation bessel_U\<^sub>1 :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) set" where
  "bessel_U\<^sub>1 \<SS> \<equiv> bessel_U \<SS> (middle_gram 1)"
abbreviation bessel_U0\<^sub>1 :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) set" where
  "bessel_U0\<^sub>1 \<SS> \<equiv> bessel_U0 \<SS> (middle_gram 1)"
abbreviation bessel_H\<^sub>1 :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) set" where
  "bessel_H\<^sub>1 \<SS> \<equiv> bessel_H \<SS> (middle_gram 1)"
abbreviation bessel_S\<^sub>1 :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) set" where
  "bessel_S\<^sub>1 \<SS> \<equiv> bessel_S \<SS> (middle_gram 1)"

text \<open>Mathlib \<open>A \<squnion> B\<close> for subgroups of a matrix group of the whole space: the subgroup
  generated by \<open>A \<union> B\<close>.\<close>
inductive_set bsup ::
  "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a::comm_ring_1) set \<Rightarrow>
    ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a) set \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a) set"
  for \<SS> A B where
    bsup_left: "g \<in> A \<Longrightarrow> g \<in> bsup \<SS> A B"
  | bsup_right: "g \<in> B \<Longrightarrow> g \<in> bsup \<SS> A B"
  | bsup_one: "bone \<SS> \<in> bsup \<SS> A B"
  | bsup_mul: "g \<in> bsup \<SS> A B \<Longrightarrow> h \<in> bsup \<SS> A B \<Longrightarrow> bmul \<SS> g h \<in> bsup \<SS> A B"
  | bsup_inv: "g \<in> bsup \<SS> A B \<Longrightarrow> binv \<SS> g \<in> bsup \<SS> A B"

text \<open>Lean \<open>Fin (\<rho>+1)\<close>, the index set of a frame, and \<open>Shape.FrameMat\<close>, the complex
  \<open>(\<rho>+1) \<times> (\<rho>+1)\<close> matrices. \<open>Shape.top\<close> is the index \<open>shape_rho \<SS>\<close>.\<close>
definition fidx :: "'k shape \<Rightarrow> nat set" where "fidx \<SS> = {..shape_rho \<SS>}"

abbreviation frame_mats :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) set" where
  "frame_mats \<SS> \<equiv> mat_on (fidx \<SS>) (fidx \<SS>)"

abbreviation fmul :: "'k shape \<Rightarrow> ('i \<Rightarrow> nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'l \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'l \<Rightarrow> 'a::comm_ring_1" where
  "fmul \<SS> \<equiv> mat_mul (fidx \<SS>)"
abbreviation fone :: "'k shape \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1" where "fone \<SS> \<equiv> mat_one (fidx \<SS>)"
abbreviation finv :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "finv \<SS> \<equiv> mat_inv (fidx \<SS>)"
abbreviation fdet :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'a" where
  "fdet \<SS> \<equiv> mat_det (fidx \<SS>)"
abbreviation fnorm :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> real" where
  "fnorm \<SS> \<equiv> opnorm (fidx \<SS>) (fidx \<SS>)"
abbreviation bnorm :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> real" where
  "bnorm \<SS> \<equiv> opnorm (bidx \<SS>) (bidx \<SS>)"

text \<open>Lean \<open>Shape.frameCols\<close>: the matrix whose columns are the frame vectors \<open>e\<^sub>0, \<dots>, e\<^bsub>\<rho>-1\<^esub>, z\<close>.\<close>
definition frame_cols :: "'k shape \<Rightarrow> 'k bessel_index \<Rightarrow> nat \<Rightarrow> complex" where
  "frame_cols \<SS> = incl_mat (fidx \<SS>) (bessel_frame \<SS>)"

text \<open>Lean \<open>Shape.dualFrameCols\<close>: the matrix with columns \<open>e\<^sup>*\<^sub>0, \<dots>, e\<^sup>*\<^bsub>\<rho>-1\<^esub>\<close>, then the basis vector of
  \<open>X\<^sub>0\<close> of index \<open>k\<^sub>0\<close>.\<close>
definition dual_frame_cols :: "'k shape \<Rightarrow> 'k bessel_index \<Rightarrow> nat \<Rightarrow> complex" where
  "dual_frame_cols \<SS> =
     incl_mat (fidx \<SS>) (\<lambda>a. if a < shape_rho \<SS> then IdxEStar a else IdxX (shape_k0 \<SS>))"

text \<open>Lean \<open>Shape.isotropicCols\<close>, \<open>Shape.dualCols\<close> (columns \<open>e\<^sub>a\<close>, resp. \<open>e\<^sup>*\<^sub>a\<close>, \<open>a < \<rho>\<close>),
  \<open>Shape.definiteCols\<close> (columns the basis vectors of \<open>X\<^sub>0\<close>), \<open>Shape.zCol\<close> (the single column \<open>z\<close>).\<close>
definition isotropic_cols :: "'k shape \<Rightarrow> 'k bessel_index \<Rightarrow> nat \<Rightarrow> complex" where
  "isotropic_cols \<SS> = incl_mat {..<shape_rho \<SS>} IdxE"
definition dual_cols :: "'k shape \<Rightarrow> 'k bessel_index \<Rightarrow> nat \<Rightarrow> complex" where
  "dual_cols \<SS> = incl_mat {..<shape_rho \<SS>} IdxEStar"
definition definite_cols :: "'k bessel_index \<Rightarrow> 'k \<Rightarrow> complex" where
  "definite_cols = incl_mat UNIV IdxX"
definition z_col :: "'k bessel_index \<Rightarrow> unit \<Rightarrow> complex" where
  "z_col = incl_mat UNIV (\<lambda>_. IdxZ)"

text \<open>Lean \<open>frameVector y a\<close>: the vector \<open>y\<inverse> f\<^sub>a\<close> of the frame moved by \<open>y\<inverse>\<close>, in the standard
  Euclidean space (\<open>a \<le> \<rho>\<close>).\<close>
definition frame_vector ::
  "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "frame_vector \<SS> y a = (\<lambda>i. binv \<SS> y i (bessel_frame \<SS> a))"

text \<open>Lean \<open>realFrameGram y\<close>: the matrix \<open>Z(y) = (h(f\<^sub>j, y f\<^sub>l))\<close> in \<open>\<SS>.FrameMat\<close>. (This is
  \<open>frame_gram \<SS> (middle_gram 1) y\<close>, cut off outside the frame indices.)\<close>
definition real_frame_gram ::
  "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "real_frame_gram \<SS> y =
     (\<lambda>j l. if j \<in> fidx \<SS> \<and> l \<in> fidx \<SS> then frame_gram \<SS> (middle_gram 1) y j l else 0)"

text \<open>Lean \<open>frameMatrix s\<close> as an element of \<open>\<SS>.FrameMat\<close> (\<open>frame_matrix\<close> cut off outside the
  frame indices).\<close>
definition frame_matrix\<^sub>1 ::
  "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "frame_matrix\<^sub>1 \<SS> s = (\<lambda>j l. if j \<in> fidx \<SS> \<and> l \<in> fidx \<SS> then frame_matrix \<SS> s j l else 0)"

text \<open>Mathlib \<open>Matrix.toEuclideanLin \<SS>.J\<^sub>1 w\<close>.\<close>
abbreviation J\<^sub>1_vec :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> complex) \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "J\<^sub>1_vec \<SS> w \<equiv> bvec \<SS> (J\<^sub>1 \<SS>) w"

section \<open>Real coordinates of skew-hermitian matrices, the Cayley chart, Haar measures\<close>

text \<open>Lean \<open>skewOfReal\<close> (Lib/DiscreteSeries/Haar/UnitaryNorm.lean): the real linear map sending
  a real matrix \<open>y\<close> to the skew-hermitian matrix with entries \<open>\<i> y\<^sub>a\<^sub>a\<close> on the diagonal and
  \<open>((1+\<i>) y\<^sub>a\<^sub>b - (1-\<i>) y\<^sub>b\<^sub>a) / \<surd>2\<close> off it.\<close>
definition skew_of_real :: "('i \<Rightarrow> 'i \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex" where
  "skew_of_real y = (\<lambda>a b. ((1 + \<i>) * of_real (y a b) - (1 - \<i>) * of_real (y b a)) /
                            (if a = b then 2 else of_real (sqrt 2)))"

text \<open>Lean \<open>skewCoords\<close>: the real linear map sending a complex matrix \<open>x\<close> to the real matrix
  with entries \<open>Re x\<^sub>a\<^sub>b + Im x\<^sub>a\<^sub>b\<close>, divided by \<open>\<surd>2\<close> off the diagonal; a left inverse of
  \<open>skew_of_real\<close>.\<close>
definition skew_coords :: "('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> real" where
  "skew_coords x = (\<lambda>a b. (Re (x a b) + Im (x a b)) / (if a = b then 1 else sqrt 2))"

text \<open>Lean \<open>cayleyDenom J y\<close>: the matrix \<open>1 - \<onehalf> J\<inverse> Y\<close>, \<open>Y = skew_of_real y\<close>, on the index set
  \<open>I\<close>.\<close>
definition cayley_denom :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex" where
  "cayley_denom I J y = mat_one I -\<^sub>m (1/2) *\<^sub>m mat_mul I (mat_inv I J) (skew_of_real y)"

text \<open>Lean \<open>cayleyChart J y\<close>: the element of \<open>U(J)\<close> with matrix \<open>2 (1 - X)\<inverse> - 1 = (1+X)(1-X)\<inverse>\<close>,
  \<open>X = \<onehalf> J\<inverse> Y\<close>; it is \<open>-1\<close> when \<open>1 - X\<close> is singular.\<close>
definition cayley_chart :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex" where
  "cayley_chart I J y = 2 *\<^sub>m mat_inv I (cayley_denom I J y) -\<^sub>m mat_one I"

text \<open>Lean \<open>cayleyDensity J y\<close>: the number \<open>(|det J| |det (1 - \<onehalf> J\<inverse> Y)|\<^sup>2)\<^sup>-\<^sup>n\<close>, \<open>n = card I\<close>.\<close>
definition cayley_density :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> real) \<Rightarrow> real" where
  "cayley_density I J y =
     inverse ((cmod (mat_det I J) * (cmod (mat_det I (cayley_denom I J y)))\<^sup>2) ^ card I)"

text \<open>Lean \<open>sphereDensity k r\<close>: the number \<open>2 \<pi>\<^sup>k r\<^bsup>k-1\<^esup> / (k-1)!\<close> (truncated subtraction).\<close>
definition sphere_density :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "sphere_density k r = 2 * pi ^ k / fact (k - 1) * r ^ (k - 1)"

text \<open>Lean \<open>volU j\<close>: the volume \<open>\<Prod>\<^bsub>i<j\<^esub> 2 \<pi>\<^bsup>i+1\<^esup> / i!\<close> of the compact unitary group \<open>U(j)\<close>.\<close>
definition volU :: "nat \<Rightarrow> real" where
  "volU j = (\<Prod>i<j. sphere_density (i + 1) 1)"

text \<open>Mathlib's \<open>volume\<close> on a space of matrices whose entries at the positions in the finite set
  \<open>P\<close> are free and the others 0: the product of the Lebesgue measures of the entries.\<close>
definition mat_lborel_on :: "('i \<times> 'j) set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a::euclidean_space) measure" where
  "mat_lborel_on P =
     distr (Pi\<^sub>M P (\<lambda>_. lborel)) (borel_on {X. \<forall>i j. (i, j) \<notin> P \<longrightarrow> X i j = 0})
       (\<lambda>f i j. if (i, j) \<in> P then f (i, j) else 0)"

text \<open>Lebesgue measure on the matrices with rows \<open>I\<close> and columns \<open>J\<close>; its space is
  \<open>mat_on I J\<close>.\<close>
definition mat_lborel :: "'i set \<Rightarrow> 'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a::euclidean_space) measure" where
  "mat_lborel I J = mat_lborel_on (I \<times> J)"

text \<open>Lean \<open>haarU J\<close>, the \<open>volume\<close> of \<open>U J\<close> (Lib/DiscreteSeries/Haar/CompactDualMeasure.lean): the
  image under Cayley's chart of Lebesgue measure with density \<open>cayley_density / volU n\<close> on the
  \<open>y\<close> with \<open>det (cayley_denom J y) \<noteq> 0\<close>. For a hermitian involution \<open>J\<close> this is a Haar measure
  of \<open>U(J)\<close>. Its space is \<open>unitary_group I J\<close>.\<close>
definition haar_U :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) measure" where
  "haar_U I J =
     distr (restrict_space
              (density (mat_lborel I I) (\<lambda>y. ennreal (cayley_density I J y / volU (card I))))
              {y \<in> mat_on I I. mat_det I (cayley_denom I J y) \<noteq> 0})
       (borel_on (unitary_group I J)) (cayley_chart I J)"

text \<open>The \<open>volume\<close> of \<open>G\<^sub>1\<close>.\<close>
abbreviation haar_G\<^sub>1 :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) measure" where
  "haar_G\<^sub>1 \<SS> \<equiv> haar_U (bidx \<SS>) (J\<^sub>1 \<SS>)"

text \<open>Lean \<open>U (1 : Matrix \<kappa> \<kappa> \<complex>)\<close>, the compact unitary group of \<open>X\<^sub>0\<close>, and its \<open>volume\<close>.\<close>
abbreviation U_kappa :: "('k \<Rightarrow> 'k \<Rightarrow> complex) set" where
  "U_kappa \<equiv> unitary_group UNIV (mat_one UNIV)"
abbreviation haar_U_kappa :: "('k \<Rightarrow> 'k \<Rightarrow> complex) measure" where
  "haar_U_kappa \<equiv> haar_U UNIV (mat_one UNIV)"

text \<open>Lean \<open>skewColumnEquiv k\<^sub>0\<close> (Lib/DiscreteSeries/Haar/HaarColumnChart.lean): the
  volume-preserving real linear bijection onto the real \<open>\<kappa> \<times> \<kappa>\<close> matrices that is inverse to
  \<open>y \<mapsto> ((y\<^bsub>k\<^sub>0k\<^sub>0\<^esub>, column k\<^sub>0 of skew_of_real y without its diagonal entry), block of y off k\<^sub>0)\<close>.
  Here the column is a function \<open>c\<close> on \<open>'k\<close> with \<open>c k\<^sub>0 = 0\<close> and the block a matrix \<open>B\<close> that
  vanishes on the row and the column \<open>k\<^sub>0\<close>.\<close>
definition skew_column_equiv ::
  "'k \<Rightarrow> (real \<times> ('k \<Rightarrow> complex)) \<times> ('k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real" where
  "skew_column_equiv k0 p =
     (case p of ((t, c), B) \<Rightarrow>
        (THE y. y k0 k0 = t \<and> (\<forall>i. i \<noteq> k0 \<longrightarrow> skew_of_real y i k0 = c i) \<and>
                (\<forall>i j. i \<noteq> k0 \<and> j \<noteq> k0 \<longrightarrow> y i j = B i j)))"

section \<open>The unipotent group \<open>\<UU>\<^sup>0\<close>, the compact group \<open>H\<close>, and the measures on \<open>\<UU>\<close>\<close>

text \<open>Lean \<open>Shape.UnipotentParams\<close>: the pairs \<open>(a, b)\<close>, \<open>a\<close> a complex \<open>\<rho> \<times> \<kappa>\<close> matrix, \<open>b\<close> a real
  \<open>\<rho> \<times> \<rho>\<close> matrix; with Mathlib's \<open>volume\<close> (the product of the Lebesgue measures).\<close>
type_synonym 'k unipotent_params = "(nat \<Rightarrow> 'k \<Rightarrow> complex) \<times> (nat \<Rightarrow> nat \<Rightarrow> real)"

definition unipotent_params :: "'k shape \<Rightarrow> 'k unipotent_params set" where
  "unipotent_params \<SS> =
     mat_on {..<shape_rho \<SS>} UNIV \<times> mat_on {..<shape_rho \<SS>} {..<shape_rho \<SS>}"

definition unipotent_params_lborel :: "'k shape \<Rightarrow> 'k unipotent_params measure" where
  "unipotent_params_lborel \<SS> =
     mat_lborel {..<shape_rho \<SS>} UNIV \<Otimes>\<^sub>M mat_lborel {..<shape_rho \<SS>} {..<shape_rho \<SS>}"

text \<open>Lean \<open>unipotentOf q\<close> for \<open>q = (a, b)\<close>: the isometry
  \<open>1 + X a W\<^sup>H - W a\<^sup>H D\<^sup>H + X (sk b - \<onehalf> a a\<^sup>H) D\<^sup>H\<close>, where \<open>X\<close>, \<open>W\<close>, \<open>D\<close> have columns \<open>e\<^sub>i\<close>, \<open>x\<^sub>i\<close>,
  \<open>e\<^sup>*\<^sub>i\<close> and \<open>sk = skew_of_real\<close>. These are exactly the elements of \<open>\<UU>\<^sup>0\<close>.\<close>
definition unipotent_of ::
  "'k::finite shape \<Rightarrow> 'k unipotent_params \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "unipotent_of \<SS> q = (case q of (a, b) \<Rightarrow>
     bone \<SS>
     +\<^sub>m mat_mul UNIV (mat_mul {..<shape_rho \<SS>} (isotropic_cols \<SS>) a) (herm definite_cols)
     -\<^sub>m mat_mul {..<shape_rho \<SS>} (mat_mul UNIV definite_cols (herm a)) (herm (dual_cols \<SS>))
     +\<^sub>m mat_mul {..<shape_rho \<SS>}
          (mat_mul {..<shape_rho \<SS>} (isotropic_cols \<SS>)
             (skew_of_real b -\<^sub>m (1/2) *\<^sub>m mat_mul UNIV a (herm a)))
          (herm (dual_cols \<SS>)))"

text \<open>Lean \<open>toBesselH \<SS> N h\<close> (Lib/Adelic/Poincare/MiddleGroupEmbedding.lean): the matrix acting
  as \<open>h\<close> on \<open>X\<^sub>0\<close> and as the identity on the other basis vectors.\<close>
definition to_bessel_H ::
  "'k shape \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a" where
  "to_bessel_H \<SS> h = (\<lambda>i j. case i of
       IdxX p \<Rightarrow> (case j of IdxX q \<Rightarrow> h p q | _ \<Rightarrow> 0)
     | _ \<Rightarrow> bone \<SS> i j)"

text \<open>Lean \<open>embedH h\<close>, for \<open>h\<close> in \<open>U(\<kappa>)\<close>: \<open>toBesselH \<SS> 1 h\<close> as an element of \<open>G\<^sub>1\<close>.\<close>
abbreviation embed_H ::
  "'k shape \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> complex) \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "embed_H \<SS> h \<equiv> to_bessel_H \<SS> h"

text \<open>Lean \<open>UpperEntries (\<rho>+1)\<close>: the families of entries strictly above the diagonal of a
  \<open>(\<rho>+1) \<times> (\<rho>+1)\<close> matrix, here matrices vanishing outside the positions \<open>a < b \<le> \<rho>\<close>; and
  \<open>unitriMatrix x\<close>, the upper unitriangular matrix with these entries.\<close>
definition upper_positions :: "'k shape \<Rightarrow> (nat \<times> nat) set" where
  "upper_positions \<SS> = {(a, b). a < b \<and> b \<le> shape_rho \<SS>}"

definition unitri_matrix :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "unitri_matrix \<SS> x = (\<lambda>a b. if a \<in> fidx \<SS> \<and> b \<in> fidx \<SS>
                             then (if a < b then x a b else if a = b then 1 else 0) else 0)"

text \<open>Lean \<open>liftUnitri x\<close>: the lift to \<open>G\<^sub>1\<close> of \<open>unitri_matrix x\<close>, the isometry
  \<open>W W\<^sup>H + z z\<^sup>H + X (a X\<^sup>H + v z\<^sup>H) + (D + z v\<^sup>H + \<onehalf> X v v\<^sup>H) (a\<inverse>)\<^sup>H D\<^sup>H\<close>, where \<open>a\<close> is the leading
  \<open>\<rho> \<times> \<rho>\<close> block of \<open>unitri_matrix x\<close> and \<open>v\<close> its last column without the last entry. (Lean
  writes the adjugate of \<open>a\<close>, which is \<open>a\<inverse>\<close> because \<open>det a = 1\<close>.)\<close>
definition lift_unitri ::
  "'k::finite shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex" where
  "lift_unitri \<SS> x =
     (let R = {..<shape_rho \<SS>};
          a = (\<lambda>i j. if i \<in> R \<and> j \<in> R then unitri_matrix \<SS> x i j else 0);
          v = (\<lambda>i (_::unit). if i \<in> R then unitri_matrix \<SS> x i (shape_rho \<SS>) else 0);
          X = isotropic_cols \<SS>; D = dual_cols \<SS>; W = definite_cols; z = z_col
      in mat_mul UNIV W (herm W) +\<^sub>m mat_mul UNIV z (herm z)
         +\<^sub>m mat_mul R X (mat_mul R a (herm X) +\<^sub>m mat_mul UNIV v (herm z))
         +\<^sub>m mat_mul R
              (mat_mul R (D +\<^sub>m mat_mul UNIV z (herm v)
                            +\<^sub>m (1/2) *\<^sub>m mat_mul UNIV (mat_mul R X v) (herm v))
                 (herm (mat_inv R a)))
              (herm D))"

text \<open>Lean \<open>Shape.besselHaar\<^sub>0\<close>: the measure on \<open>\<UU>\<^sup>0\<close> that is the image of Lebesgue measure on
  the parameter space under \<open>unipotent_of\<close>.\<close>
definition bessel_haar\<^sub>0 ::
  "'k::finite shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) measure" where
  "bessel_haar\<^sub>0 \<SS> =
     distr (unipotent_params_lborel \<SS>) (borel_on (bessel_U0\<^sub>1 \<SS>)) (unipotent_of \<SS>)"

text \<open>Lean \<open>Shape.besselHaar\<close>: the measure on \<open>\<UU>\<close> that is the image of \<open>dx du\<close> under
  \<open>(x, u) \<mapsto> u \<cdot> lift_unitri x\<close>, \<open>dx\<close> Lebesgue measure on the upper entries and
  \<open>du = bessel_haar\<^sub>0\<close>.\<close>
definition bessel_haar ::
  "'k::finite shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) measure" where
  "bessel_haar \<SS> =
     distr (mat_lborel_on (upper_positions \<SS>) \<Otimes>\<^sub>M bessel_haar\<^sub>0 \<SS>) (borel_on (bessel_U\<^sub>1 \<SS>))
       (\<lambda>(x, u). bmul \<SS> u (lift_unitri \<SS> x))"

text \<open>Lean \<open>IsCutoff \<nu> \<beta>\<close> (Lib/General/Measure/SubgroupIntegral.lean) for the action of
  \<open>(\<UU>, bessel_haar)\<close> on \<open>G\<^sub>1\<close> by left multiplication: \<open>\<beta>\<close> is measurable and
  \<open>\<integral>\<^bsub>\<UU>\<^esub> \<beta>(u x) du = 1\<close> for every \<open>x\<close>.\<close>
definition is_bessel_cutoff ::
  "'k::finite shape \<Rightarrow> (('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "is_bessel_cutoff \<SS> \<beta> \<longleftrightarrow>
     \<beta> \<in> borel_measurable (borel_on (G\<^sub>1 \<SS>)) \<and>
     (\<forall>x\<in>G\<^sub>1 \<SS>. (\<integral>\<^sup>+u. \<beta> (bmul \<SS> u x) \<partial>bessel_haar \<SS>) = 1)"

text \<open>Lean \<open>besselQuotMeasure = orbitMeasure \<SS>.besselHaar volume\<close>: the measure on \<open>G\<^sub>1\<close> that
  computes integrals over \<open>\<UU>\<backslash>G\<^sub>1\<close>: Haar measure weighted by a chosen cutoff
  (\<open>Classical.epsilon\<close>, here \<open>SOME\<close>).\<close>
definition bessel_quot_measure ::
  "'k::finite shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) measure" where
  "bessel_quot_measure \<SS> = density (haar_G\<^sub>1 \<SS>) (SOME \<beta>. is_bessel_cutoff \<SS> \<beta>)"

text \<open>Lean \<open>IsL2Contraction m \<mu> n k\<close> (Lib/DiscreteSeries/Bruhat/BigCell.lean): the \<open>L\<^sup>2\<close> bound
  \<open>\<integral> \<Sum>\<^sub>i |\<integral> \<phi>(y) k\<^sub>i(x, y) d\<mu>(y)|\<^sup>2 dm(x) \<le> \<integral> |\<phi>|\<^sup>2 dn\<close> for every bounded measurable \<open>\<phi>\<close>. The
  measurable space of \<open>y\<close> is that of \<open>\<mu>\<close>; \<open>I\<close> is the finite index set.\<close>
definition is_L2_contraction ::
  "'i set \<Rightarrow> 'x measure \<Rightarrow> 'y measure \<Rightarrow> 'y measure \<Rightarrow> ('i \<Rightarrow> 'x \<Rightarrow> 'y \<Rightarrow> complex) \<Rightarrow> bool" where
  "is_L2_contraction I m \<mu> n k \<longleftrightarrow>
     (\<forall>\<phi> C. \<phi> \<in> borel_measurable \<mu> \<longrightarrow> (\<forall>y\<in>space \<mu>. cmod (\<phi> y) \<le> C) \<longrightarrow>
        (\<integral>\<^sup>+x. (\<Sum>i\<in>I. (ennreal (cmod (\<integral>y. \<phi> y * k i x y \<partial>\<mu>)))\<^sup>2) \<partial>m)
          \<le> (\<integral>\<^sup>+y. (ennreal (cmod (\<phi> y)))\<^sup>2 \<partial>n))"

section \<open>Notions of New/Filling (owned by another port)\<close>

text \<open>Lean \<open>leadingMinor Z l\<close> (Lib/General/LinearAlgebra/ExtendColumns.lean): the leading
  principal minor of order \<open>l\<close>.\<close>
definition leading_minor :: "(nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> nat \<Rightarrow> 'a" where
  "leading_minor Z l = mat_det {..<l} Z"

(* DUPLICATE-OF: New/Filling/EichlerFlag.lean *)
text \<open>Lean \<open>frameDisc N Z\<close>: for \<open>Z\<close> of size \<open>\<rho>+1\<close> with leading minors \<open>D\<^sub>l\<close>, the quantity
  \<open>|D\<^bsub>\<rho>+1\<^esub>|\<^sup>2 - N\<^sup>2 |D\<^sub>\<rho>|\<^sup>2\<close>, where \<open>|x|\<^sup>2\<close> means \<open>x star x\<close>.\<close>
definition frame_disc :: "'k shape \<Rightarrow> 'a::star_ring \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "frame_disc \<SS> N Z = (let d = leading_minor Z (shape_rho \<SS>)
                        in fdet \<SS> Z * star (fdet \<SS> Z) - N\<^sup>2 * (d * star d))"

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Lean \<open>Shape.openCellConst\<close>: the constant
  \<open>c\<^sub>G = vol U(k) \<cdot> (2 \<pi>\<^sup>k / (k-1)!) / vol U(k + 2\<rho> + 1)\<close>.\<close>
definition open_cell_const :: "'k::finite shape \<Rightarrow> real" where
  "open_cell_const \<SS> = volU (shape_k \<SS>) / volU (shape_r \<SS>) * sphere_density (shape_k \<SS>) 1"

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Lean \<open>besselSize y\<close>: the infimum of \<open>\<parallel>s y\<parallel> + 1\<close> (operator norm) over \<open>s\<close> in the Bessel
  subgroup \<open>S\<close>.\<close>
definition bessel_size :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> real" where
  "bessel_size \<SS> y = (INF s\<in>bessel_S\<^sub>1 \<SS>. bnorm \<SS> (bmul \<SS> s y) + 1)"

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Lean \<open>frameBox \<rho>\<close>: the set of \<open>y\<close> in \<open>G\<^sub>1\<close> such that every vector \<open>y\<inverse> f\<^sub>a\<close> has Euclidean
  norm at most \<open>\<rho>\<close>.\<close>
definition frame_box :: "'k shape \<Rightarrow> real \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) set" where
  "frame_box \<SS> r = {y \<in> G\<^sub>1 \<SS>. \<forall>a\<in>fidx \<SS>. vnorm2 (bidx \<SS>) (frame_vector \<SS> y a) \<le> r}"

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Lean \<open>gramDiscReal Z\<close>: the real number \<open>\<gg>(Z) = |det Z|\<^sup>2 - |D\<^sub>\<rho>|\<^sup>2\<close>, \<open>D\<^sub>\<rho>\<close> the leading
  principal minor of order \<open>\<rho>\<close>.\<close>
definition gram_disc_real :: "'k shape \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> real" where
  "gram_disc_real \<SS> Z = Re (frame_disc \<SS> 1 Z)"

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Lean \<open>cellMass y deg \<rho> d\<close>: the number
  \<open>(\<rho>\<^bsup>9n\<^esup> / \<gg>)\<^bsup>10\<^sup>5 n\<^sup>4\<^esup> \<cdot> d\<^sup>2 / (deg \<cdot> c\<^sub>G \<cdot> (\<gg>/2)\<^bsup>k-1\<^esup>)\<close>, with \<open>n = \<rho>+1\<close>, \<open>k = |\<kappa>|\<close>,
  \<open>c\<^sub>G = open_cell_const\<close> and \<open>\<gg> = gram_disc_real\<close> of the frame matrix \<open>Z(y)\<close>.\<close>
definition cell_mass ::
  "'k::finite shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "cell_mass \<SS> y deg r d =
     (r ^ (9 * shape_n \<SS>) / gram_disc_real \<SS> (real_frame_gram \<SS> y)) ^ (10 ^ 5 * shape_n \<SS> ^ 4) *
     (d\<^sup>2 / (deg * open_cell_const \<SS> *
        (gram_disc_real \<SS> (real_frame_gram \<SS> y) / 2) ^ (shape_k \<SS> - 1)))"

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Lean \<open>Side\<close>: the Bessel function (\<open>full\<close>), or its cut.\<close>
datatype side = Full | Cut

section \<open>Placeholders\<close>

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Placeholder for Lean \<open>BesselSystem \<SS> b f\<close>
  (\<open>structure BesselSystem (\<SS> : Shape) (b : \<real>) (f : \<nat>)\<close> with fields \<open>I\<close>, \<open>W\<close>, \<open>deg\<close>, \<open>rep\<close>, \<open>tail\<close>,
  \<open>irreducible\<close>, \<open>hasSchurBound\<close>, \<open>eight_mul_rank_le\<close>, \<open>bandLimit\<close>, \<open>band_limits\<close>).
  \<open>bessel_system \<SS> b f I W deg\<close>: the finite nonempty index set \<open>I\<close>, the pair \<open>W\<close> of a full and a
  cut continuous Bessel function \<open>G\<^sub>1 \<rightarrow> \<complex>\<^sup>I\<close> (values vanish outside \<open>I\<close>) and the number \<open>deg > 0\<close>
  are the fields \<open>I\<close>, \<open>W\<close>, \<open>deg\<close> of a Bessel system, for some irreducible representation \<open>rep\<close>
  of \<open>U(\<kappa>)\<close> and some band limits \<open>bandLimit\<close> (the remaining data fields).\<close>
consts bessel_system ::
  "'k shape \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> 'i set \<Rightarrow>
    (side \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> bool"

(* DUPLICATE-OF: New/Filling/BesselSystem.lean *)
text \<open>Placeholder for Lean \<open>HasSchurBound W rep B D\<close>
  (\<open>W : \<SS>.G\<^sub>1 \<rightarrow> EuclideanSpace \<complex> I\<close>, \<open>rep : U (1 : Matrix \<SS>.\<kappa> \<SS>.\<kappa> \<complex>) \<rightarrow>* unitaryGroup I \<complex>\<close>, \<open>B : \<real>\<close>,
  \<open>D : \<real>\<ge>0\<infinity>\<close>): there are Bessel functions \<open>W\<^sub>w\<close>, \<open>w\<close> words in pairs of basis indices, with
  \<open>W\<^sub>[] = W\<close>, \<open>W\<^bsub>(a,b)w\<^esub>\<close> the right derivative of \<open>W\<^sub>w\<close> along \<open>E\<^sub>a\<^sub>b\<close>, and
  \<open>\<parallel>\<integral> \<phi>(y) W\<^sub>w(\<cdot>y) dy\<parallel>\<^sub>2\<^sup>2 \<le> B\<^bsup>2|w|\<^esup> D \<integral>|\<phi>|\<^sup>2\<close> on \<open>\<UU>\<backslash>G\<^sub>1\<close> for \<open>|w| \<le> 2(\<rho>+1)\<^sup>2\<close> and integrable \<open>\<phi>\<close>.
  \<open>has_schur_bound \<SS> I W rep B D\<close>; \<open>rep h\<close> is a matrix on \<open>I \<times> I\<close>.\<close>
consts has_schur_bound ::
  "'k shape \<Rightarrow> 'i set \<Rightarrow> (('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow>
    (('k \<Rightarrow> 'k \<Rightarrow> complex) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> ennreal \<Rightarrow> bool"

end
