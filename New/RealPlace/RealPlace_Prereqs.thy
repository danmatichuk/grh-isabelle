(*  Prerequisites of the port of New/RealPlace and New/DiscreteSeries: the elementary linear algebra
    of the Lean files
      Lib/General/LinearAlgebra/ExtendColumns.lean   (Shape, BesselIndex, splitGram, besselU, \<dots>)
      Lib/General/Groups/ValuationPair.lean          (U J, inclMatrix)
      Lib/General/LinearAlgebra/AdelicRingDefs.lean  (IsHermUnit)
      Lib/DiscreteSeries/Bruhat/FloorGroups.lean     (floorOf, weylElem, GT, unitriGroup, \<dots>)
    which are not ported as such. Everything here is defined concretely.

    Encoding.
    \<^item> Lean \<open>[CommRing A] [StarRing A]\<close> is the class \<open>star_ring\<close>; \<open>A\<^sup>\<times>\<close> is the set of \<open>u\<close> with
      \<open>ring_unit u\<close>, and \<open>Ring.inverse\<close> is \<open>ring_inv\<close>.
    \<^item> Lean \<open>Shape\<close> (a number \<rho>, a finite type \<kappa>, an element k\<^sub>0 of \<kappa>) is \<open>'k shape\<close> with
      \<open>'k :: finite\<close>.
    \<^item> Lean \<open>\<SS>.BesselIndex = Fin \<rho> \<oplus> (\<kappa> \<oplus> Unit) \<oplus> Fin \<rho>\<close> is the SET \<open>bidx \<SS>\<close> of the datatype
      \<open>'k bessel_index\<close> (indices \<open>IdxE a\<close>, \<open>IdxEStar a\<close> with \<open>a < \<rho>\<close>). \<open>Fin \<rho>\<close> and \<open>Fin (\<rho>+1)\<close>
      are natural numbers with a bound.
    \<^item> A matrix indexed by sets \<open>I\<close>, \<open>J\<close> is a function \<open>'i \<Rightarrow> 'j \<Rightarrow> 'a\<close> that is 0 outside \<open>I \<times> J\<close>
      (\<open>mat_on I J\<close>); a vector is a function that is 0 outside its index set (\<open>vec_on I\<close>).
      Products and sums run over the index set, which is an explicit argument.
    \<^item> Lean \<open>\<SS>.MiddleIndex = \<kappa> \<oplus> Unit\<close> is \<open>'k option\<close> (\<open>None\<close> is the index of z); a form
      \<open>T : \<SS>.Form A\<close> is a function \<open>'k option \<Rightarrow> 'k option \<Rightarrow> 'a\<close>.
    \<^item> Lean \<open>T.G = U T.splitGram\<close> (a subgroup of \<open>GL\<close>) is the set \<open>form_G \<SS> T\<close> of matrices; the
      group operations are \<open>bmul \<SS>\<close>, \<open>binv \<SS>\<close>, \<open>bone \<SS>\<close>. Subgroups of \<open>T.G\<close> are subsets. *)
theory RealPlace_Prereqs
  imports "HOL-Analysis.Analysis"
begin

section \<open>Rings with involution\<close>

text \<open>Mathlib \<open>[CommRing A] [StarRing A]\<close>: a commutative ring with an involutive ring
  automorphism \<open>star\<close>.\<close>
class star_ring = comm_ring_1 +
  fixes star :: "'a \<Rightarrow> 'a"
  assumes star_add: "star (x + y) = star x + star y"
    and star_mult: "star (x * y) = star x * star y"
    and star_star [simp]: "star (star x) = x"

instantiation complex :: star_ring
begin
definition star_complex :: "complex \<Rightarrow> complex" where "star_complex = cnj"
instance by standard (simp_all add: star_complex_def)
end

instantiation real :: star_ring
begin
definition star_real :: "real \<Rightarrow> real" where "star_real = (\<lambda>x. x)"
instance by standard (simp_all add: star_real_def)
end

text \<open>Mathlib \<open>IsUnit\<close> in a commutative ring (HOL's \<open>is_unit\<close> needs \<open>algebraic_semidom\<close>).\<close>
definition ring_unit :: "'a::comm_ring_1 \<Rightarrow> bool" where
  "ring_unit x \<longleftrightarrow> (\<exists>y. x * y = 1)"

text \<open>Mathlib \<open>Ring.inverse\<close>: the inverse of a unit, and 0 on non-units.\<close>
definition ring_inv :: "'a::comm_ring_1 \<Rightarrow> 'a" where
  "ring_inv x = (if ring_unit x then (THE y. x * y = 1) else 0)"

text \<open>Mathlib \<open>skewAdjoint A\<close>: the elements with \<open>star x = - x\<close>.\<close>
definition skew_adjoint :: "'a::star_ring set" where
  "skew_adjoint = {x. star x = - x}"

section \<open>Matrices indexed by sets\<close>

text \<open>Functions vanishing outside the index sets: the carrier of matrices and of vectors.\<close>
definition mat_on :: "'i set \<Rightarrow> 'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a::zero) set" where
  "mat_on I J = {X. \<forall>i j. i \<notin> I \<or> j \<notin> J \<longrightarrow> X i j = 0}"

definition vec_on :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a::zero) set" where
  "vec_on I = {v. \<forall>i. i \<notin> I \<longrightarrow> v i = 0}"

text \<open>The product of matrices, the sum running over the middle index set \<open>J\<close>.\<close>
definition mat_mul :: "'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> ('j \<Rightarrow> 'l \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'l \<Rightarrow> 'a::comm_ring_1" where
  "mat_mul J X Y = (\<lambda>i l. \<Sum>j\<in>J. X i j * Y j l)"

text \<open>Mathlib \<open>X *\<^sub>v v\<close>.\<close>
definition mat_vec :: "'j set \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> ('j \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1" where
  "mat_vec J X v = (\<lambda>i. \<Sum>j\<in>J. X i j * v j)"

text \<open>Mathlib \<open>v \<^sub>v* X\<close>.\<close>
definition vec_mat :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'j \<Rightarrow> 'a) \<Rightarrow> 'j \<Rightarrow> 'a::comm_ring_1" where
  "vec_mat I v X = (\<lambda>j. \<Sum>i\<in>I. v i * X i j)"

text \<open>Mathlib \<open>v \<bullet>\<^sub>v w\<close> (bilinear, no conjugation).\<close>
definition dotp :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> 'a::comm_ring_1" where
  "dotp I v w = (\<Sum>i\<in>I. v i * w i)"

text \<open>The identity matrix on the index set \<open>I\<close>.\<close>
definition mat_one :: "'i set \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1" where
  "mat_one I = (\<lambda>i j. if i = j \<and> i \<in> I then 1 else 0)"

text \<open>Mathlib \<open>Matrix.diagonal\<close>, on the index set \<open>I\<close>.\<close>
definition mat_diag :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1" where
  "mat_diag I d = (\<lambda>i j. if i = j \<and> i \<in> I then d i else 0)"

text \<open>Mathlib \<open>X\<^sup>H\<close>, the conjugate transpose.\<close>
definition herm :: "('i \<Rightarrow> 'j \<Rightarrow> 'a::star_ring) \<Rightarrow> 'j \<Rightarrow> 'i \<Rightarrow> 'a" where
  "herm X = (\<lambda>j i. star (X i j))"

text \<open>Mathlib \<open>Matrix.det\<close> of a square matrix on the finite index set \<open>I\<close> (Leibniz formula).\<close>
definition mat_det :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'a" where
  "mat_det I X = (\<Sum>p | p permutes I. of_int (sign p) * (\<Prod>i\<in>I. X (p i) i))"

text \<open>The matrix \<open>X\<close> is invertible on \<open>I\<close> (a unit of the matrix ring, an element of \<open>GL\<close>).\<close>
definition mat_invertible :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> bool" where
  "mat_invertible I X \<longleftrightarrow>
     X \<in> mat_on I I \<and> (\<exists>Y \<in> mat_on I I. mat_mul I X Y = mat_one I \<and> mat_mul I Y X = mat_one I)"

text \<open>The inverse of a matrix on \<open>I\<close> (Mathlib \<open>X\<inverse>\<close> in \<open>GL\<close>; 0 if \<open>X\<close> is not invertible, as for
  Mathlib's \<open>Matrix.inv\<close>).\<close>
definition mat_inv :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "mat_inv I X =
     (if mat_invertible I X
      then (THE Y. Y \<in> mat_on I I \<and> mat_mul I X Y = mat_one I \<and> mat_mul I Y X = mat_one I)
      else (\<lambda>_ _. 0))"

text \<open>Lean \<open>U J\<close> (Lib/General/Groups/ValuationPair.lean): the unitary group of the matrix \<open>J\<close>,
  the invertible \<open>g\<close> with \<open>g\<^sup>H J g = J\<close>.\<close>
definition unitary_group :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::star_ring) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) set" where
  "unitary_group I J = {g. mat_invertible I g \<and> mat_mul I (mat_mul I (herm g) J) g = J}"

text \<open>Lean \<open>IsHermUnit J\<close> (Lib/General/LinearAlgebra/AdelicRingDefs.lean): \<open>J\<^sup>H = J\<close> and \<open>J\<close> is
  invertible.\<close>
definition is_herm_unit :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::star_ring) \<Rightarrow> bool" where
  "is_herm_unit I J \<longleftrightarrow> herm J = J \<and> mat_invertible I J"

text \<open>Lean \<open>inclMatrix A u\<close> for the inclusion \<open>u\<close> of a subset \<open>S\<close>: the matrix with entry 1 at
  \<open>(i, i)\<close>, \<open>i \<in> S\<close>, and 0 elsewhere. As a map on vectors it extends a vector on \<open>S\<close> by zero.\<close>
abbreviation incl_matrix :: "'i set \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1" where
  "incl_matrix S \<equiv> mat_one S"

text \<open>Lean \<open>S.FixesLeft f\<close> for a subset \<open>S\<close> of a group with product \<open>mul\<close>: \<open>f (s * g) = f g\<close> for
  all \<open>s \<in> S\<close>.\<close>
definition fixes_left :: "('g \<Rightarrow> 'g \<Rightarrow> 'g) \<Rightarrow> 'g set \<Rightarrow> 'g set \<Rightarrow> ('g \<Rightarrow> 'b) \<Rightarrow> bool" where
  "fixes_left mul G S f \<longleftrightarrow> (\<forall>s\<in>S. \<forall>g\<in>G. f (mul s g) = f g)"

section \<open>Shapes and the Bessel index set\<close>

text \<open>Lean \<open>Shape\<close>: the shape of a hermitian space with \<open>\<rho>\<close> hyperbolic planes, a summand \<open>X\<^sub>0\<close>
  with basis indexed by the finite type \<open>'k\<close> (Lean \<open>\<kappa>\<close>), and a vector \<open>z\<close>; one index \<open>k\<^sub>0\<close>.\<close>
datatype 'k shape = Shape (shape_rho: nat) (shape_k0: 'k)

text \<open>Lean \<open>Shape.n\<close>: the number \<open>n = \<rho> + 1\<close> of vectors of the frame \<open>(e\<^sub>1, \<dots>, e\<^sub>\<rho>, z)\<close>.\<close>
definition shape_n :: "'k shape \<Rightarrow> nat" where "shape_n \<SS> = shape_rho \<SS> + 1"

text \<open>Lean \<open>Shape.k\<close>: the rank of \<open>X\<^sub>0\<close>.\<close>
definition shape_k :: "'k::finite shape \<Rightarrow> nat" where "shape_k \<SS> = CARD('k)"

text \<open>Lean \<open>SplitIndex \<rho> \<mu>\<close> with \<open>\<mu> = \<SS>.MiddleIndex\<close>: the basis indices of the whole space,
  \<open>IdxE a\<close> for \<open>e\<^sub>a\<close>, \<open>IdxX j\<close> for the basis vector \<open>j\<close> of \<open>X\<^sub>0\<close>, \<open>IdxZ\<close> for \<open>z\<close>, \<open>IdxEStar a\<close> for
  \<open>e\<^sup>*\<^sub>a\<close> (Lean \<open>eStar a\<close>, \<open>Shape.indexX\<^sub>0\<close>, \<open>Shape.z\<close>). Hyperbolic pairs are numbered from 0.\<close>
datatype 'k bessel_index = IdxE nat | IdxX 'k | IdxZ | IdxEStar nat

text \<open>Lean \<open>Shape.BesselIndex\<close>, as a set.\<close>
definition bidx :: "'k shape \<Rightarrow> 'k bessel_index set" where
  "bidx \<SS> = IdxE ` {..<shape_rho \<SS>} \<union> range IdxX \<union> {IdxZ} \<union> IdxEStar ` {..<shape_rho \<SS>}"

text \<open>Lean \<open>Shape.r\<close>: the rank of the whole space, the number of basis indices.\<close>
definition shape_r :: "'k::finite shape \<Rightarrow> nat" where "shape_r \<SS> = card (bidx \<SS>)"

text \<open>The index of the middle block (Lean \<open>inr (inl i)\<close> for \<open>i : \<SS>.MiddleIndex\<close>).\<close>
definition idx_mid :: "'k option \<Rightarrow> 'k bessel_index" where
  "idx_mid i = (case i of Some j \<Rightarrow> IdxX j | None \<Rightarrow> IdxZ)"

text \<open>Lean \<open>FI.level\<close>: \<open>a\<close> for \<open>e\<^sub>a\<close>, \<open>\<rho>\<close> on the middle block, \<open>2\<rho> - a\<close> for \<open>e\<^sup>*\<^sub>a\<close>.\<close>
fun level :: "'k shape \<Rightarrow> 'k bessel_index \<Rightarrow> nat" where
  "level \<SS> (IdxE a) = a"
| "level \<SS> (IdxX _) = shape_rho \<SS>"
| "level \<SS> IdxZ = shape_rho \<SS>"
| "level \<SS> (IdxEStar a) = 2 * shape_rho \<SS> - a"

text \<open>Lean \<open>floorOf\<close>: \<open>a\<close> for \<open>e\<^sub>a\<close> and \<open>e\<^sup>*\<^sub>a\<close>, \<open>\<rho>\<close> for \<open>z\<close>, and \<open>\<rho> + 1\<close> for the basis vectors of
  \<open>X\<^sub>0\<close>.\<close>
fun floor_of :: "'k shape \<Rightarrow> 'k bessel_index \<Rightarrow> nat" where
  "floor_of \<SS> (IdxE a) = a"
| "floor_of \<SS> (IdxEStar a) = a"
| "floor_of \<SS> (IdxX _) = shape_n \<SS>"
| "floor_of \<SS> IdxZ = shape_rho \<SS>"

text \<open>Lean \<open>oppositeIndex\<close>: exchanges \<open>e\<^sub>a\<close> and \<open>e\<^sup>*\<^sub>a\<close>, fixes the middle block.\<close>
fun opposite_index :: "'k bessel_index \<Rightarrow> 'k bessel_index" where
  "opposite_index (IdxE a) = IdxEStar a"
| "opposite_index (IdxEStar a) = IdxE a"
| "opposite_index i = i"

text \<open>Lean \<open>Shape.besselFrame\<close>: the indices of the frame \<open>(e\<^sub>0, \<dots>, e\<^bsub>\<rho>-1\<^esub>, z)\<close>, for \<open>b \<le> \<rho>\<close>.\<close>
definition bessel_frame :: "'k shape \<Rightarrow> nat \<Rightarrow> 'k bessel_index" where
  "bessel_frame \<SS> b = (if b < shape_rho \<SS> then IdxE b else IdxZ)"

text \<open>Lean \<open>Shape.middleGram N\<close>: the Gram matrix on \<open>V\<^sub>\<rho>\<close> that is the identity on \<open>X\<^sub>0\<close> and \<open>-N\<close>
  at \<open>z\<close>.\<close>
definition middle_gram :: "'a::comm_ring_1 \<Rightarrow> 'k option \<Rightarrow> 'k option \<Rightarrow> 'a" where
  "middle_gram N = (\<lambda>i j. if i = j then (case i of Some _ \<Rightarrow> 1 | None \<Rightarrow> - N) else 0)"

text \<open>Lean \<open>Shape.Form.splitGram\<close>: the Gram matrix of the whole space: \<open>\<rho>\<close> hyperbolic planes
  pairing \<open>e\<^sub>a\<close> with \<open>e\<^sup>*\<^sub>a\<close>, and \<open>T\<close> on the middle block.\<close>
definition split_gram ::
  "'k shape \<Rightarrow> ('k option \<Rightarrow> 'k option \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a"
where
  "split_gram \<SS> T = (\<lambda>i j.
     if i \<notin> bidx \<SS> \<or> j \<notin> bidx \<SS> then 0
     else if \<exists>a. (i = IdxE a \<and> j = IdxEStar a) \<or> (i = IdxEStar a \<and> j = IdxE a) then 1
     else if \<exists>p q. i = idx_mid p \<and> j = idx_mid q then T (THE p. i = idx_mid p) (THE q. j = idx_mid q)
     else 0)"

text \<open>Operations on square matrices and vectors of the whole space (index set \<open>bidx \<SS>\<close>).\<close>
abbreviation bmul where "bmul \<SS> \<equiv> mat_mul (bidx \<SS>)"
abbreviation bvec where "bvec \<SS> \<equiv> mat_vec (bidx \<SS>)"
abbreviation bdot where "bdot \<SS> \<equiv> dotp (bidx \<SS>)"
abbreviation bone where "bone \<SS> \<equiv> mat_one (bidx \<SS>)"
abbreviation binv where "binv \<SS> \<equiv> mat_inv (bidx \<SS>)"
abbreviation bmats where "bmats \<SS> \<equiv> mat_on (bidx \<SS>) (bidx \<SS>)"
abbreviation bvecs where "bvecs \<SS> \<equiv> vec_on (bidx \<SS>)"

text \<open>Mathlib \<open>Pi.single i 1\<close> on the whole space: the basis vector of index \<open>i\<close>.\<close>
definition bsingle :: "'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a::comm_ring_1" where
  "bsingle i = (\<lambda>j. if j = i then 1 else 0)"

text \<open>Powers in the matrix monoid of the whole space.\<close>
primrec bpow :: "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> nat \<Rightarrow>
    'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a" where
  "bpow \<SS> g 0 = bone \<SS>"
| "bpow \<SS> g (Suc e) = bmul \<SS> g (bpow \<SS> g e)"

text \<open>Lean \<open>Shape.Form.G\<close>: the unitary group of the whole space.\<close>
definition form_G ::
  "'k shape \<Rightarrow> ('k option \<Rightarrow> 'k option \<Rightarrow> 'a::star_ring) \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a) set"
where
  "form_G \<SS> T = unitary_group (bidx \<SS>) (split_gram \<SS> T)"

text \<open>Lean \<open>Shape.Form.frameGram \<gamma>\<close>: the submatrix of \<open>J \<gamma>\<close> on the frame indices,
  \<open>Z(\<gamma>) = (h(f\<^sub>j, \<gamma> f\<^sub>l))\<close>, as a function of \<open>j, l \<le> \<rho>\<close>.\<close>
definition frame_gram ::
  "'k shape \<Rightarrow> ('k option \<Rightarrow> 'k option \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a) \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "frame_gram \<SS> T \<gamma> = (\<lambda>j l. bmul \<SS> (split_gram \<SS> T) \<gamma> (bessel_frame \<SS> j) (bessel_frame \<SS> l))"

text \<open>Lean \<open>frameMatrix \<gamma>\<close>: the submatrix of \<open>\<gamma>\<close> on the rows and columns of the frame.\<close>
definition frame_matrix ::
  "'k shape \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "frame_matrix \<SS> \<gamma> = (\<lambda>j l. \<gamma> (bessel_frame \<SS> j) (bessel_frame \<SS> l))"

text \<open>Lean \<open>agreeWithOneOn r A\<close> intersected with \<open>T.G\<close> (\<open>.subgroupOf T.G\<close>): the \<open>g\<close> in \<open>T.G\<close> with
  \<open>g\<^sub>i\<^sub>j = \<delta>\<^sub>i\<^sub>j\<close> whenever \<open>r i j\<close>.\<close>
definition agree_with_one_on ::
  "'k shape \<Rightarrow> ('k option \<Rightarrow> 'k option \<Rightarrow> 'a::star_ring) \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> bool) \<Rightarrow>
    ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a) set" where
  "agree_with_one_on \<SS> T r =
     {g \<in> form_G \<SS> T. \<forall>i\<in>bidx \<SS>. \<forall>j\<in>bidx \<SS>. r i j \<longrightarrow> g i j = bone \<SS> i j}"

text \<open>Lean \<open>Shape.Form.besselU\<close>: the unipotent group \<open>\<UU>\<close>, block upper triangular for the levels
  with identity diagonal blocks.\<close>
definition bessel_U where
  "bessel_U \<SS> T = agree_with_one_on \<SS> T (\<lambda>i j. level \<SS> i \<ge> level \<SS> j)"

text \<open>Lean \<open>Shape.Form.besselU0\<close>: the elements of \<open>\<UU>\<close> that fix every vector of the frame.\<close>
definition bessel_U0 where
  "bessel_U0 \<SS> T = bessel_U \<SS> T \<inter>
     agree_with_one_on \<SS> T (\<lambda>_ j. j \<in> bessel_frame \<SS> ` {..shape_rho \<SS>})"

text \<open>Lean \<open>Shape.Form.GT l\<close>: the subgroup \<open>H\<^sub>l\<close> fixing \<open>e\<^sub>a\<close> and \<open>e\<^sup>*\<^sub>a\<close> for \<open>a < l\<close>; also \<open>z\<close> if
  \<open>l > \<rho>\<close>, and every basis vector if \<open>l > \<rho> + 1\<close>.\<close>
definition GT where
  "GT \<SS> T l = agree_with_one_on \<SS> T (\<lambda>_ j. floor_of \<SS> j < l)"

text \<open>Lean \<open>Shape.Form.unipotentBelow l\<close>: the subgroup \<open>\<N>\<^bsub><l\<^esub>\<close>, block upper triangular with
  identity diagonal blocks for \<open>e\<^sub>0, \<dots>, e\<^bsub>l-1\<^esub>, V\<^sub>l, e\<^sup>*\<^bsub>l-1\<^esub>, \<dots>, e\<^sup>*\<^sub>0\<close>.\<close>
definition unipotent_below where
  "unipotent_below \<SS> T l = agree_with_one_on \<SS> T (\<lambda>i j.
     (if floor_of \<SS> i < l then level \<SS> i else shape_rho \<SS>) \<ge>
     (if floor_of \<SS> j < l then level \<SS> j else shape_rho \<SS>))"

text \<open>Lean \<open>floorUnipotent l\<close>: the group \<open>\<N>\<^sub>l = H\<^sub>l \<inter> \<N>\<^bsub><l+1\<^esub>\<close>.\<close>
definition floor_unipotent where
  "floor_unipotent \<SS> T l = GT \<SS> T l \<inter> unipotent_below \<SS> T (l + 1)"

text \<open>Lean \<open>Shape.Form.unitriGroup l\<close>: the subgroup \<open>Q\<^sub>l\<close>, unitriangular on the first \<open>l\<close> vectors
  of the frame; \<open>\<UU>\<close> for \<open>l > \<rho> + 1\<close>.\<close>
definition unitri_group where
  "unitri_group \<SS> T l = agree_with_one_on \<SS> T (\<lambda>i j.
     level \<SS> j \<le> level \<SS> i \<and> (max (floor_of \<SS> j) (level \<SS> j) < l \<or> shape_n \<SS> < l))"

text \<open>Lean \<open>Shape.Form.besselH\<close>, \<open>Shape.Form.besselS\<close> (Lib/Adelic/Poincare/BesselSubgroup.lean).\<close>
definition bessel_H where "bessel_H \<SS> T = GT \<SS> T (shape_n \<SS>)"
definition bessel_S where "bessel_S \<SS> T = unitri_group \<SS> T (shape_n \<SS>)"

text \<open>Lean \<open>orbitPoint b g\<close>: the vector \<open>g\<inverse> f\<^sub>b\<close>, \<open>f\<close> the frame, \<open>b \<le> \<rho>\<close>.\<close>
definition orbit_point where
  "orbit_point \<SS> b g = bvec \<SS> (binv \<SS> g) (bsingle (bessel_frame \<SS> b))"

text \<open>Lean \<open>weylOn P p\<close>: the isometry \<open>e \<mapsto> c e\<^sup>*\<close>, \<open>e\<^sup>* \<mapsto> e / star c\<close>, \<open>c = p a\<close>, on the hyperbolic pair
  of each floor \<open>a < \<rho>\<close> satisfying \<open>P\<close> with \<open>p a\<close> a unit; it fixes the other basis vectors.\<close>
definition weyl_on ::
  "'k shape \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'a::star_ring) \<Rightarrow> 'k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> 'a" where
  "weyl_on \<SS> P p = (\<lambda>i j.
     if i \<notin> bidx \<SS> \<or> j \<notin> bidx \<SS> then 0
     else let s = (P (floor_of \<SS> j) \<and> floor_of \<SS> j < shape_rho \<SS> \<and> ring_unit (p (floor_of \<SS> j))) in
       if i = (if s then opposite_index j else j)
       then (if s then (if level \<SS> j < shape_rho \<SS> then p (floor_of \<SS> j)
                        else ring_inv (star (p (floor_of \<SS> j)))) else 1)
       else 0)"

text \<open>Lean \<open>weylElem l p\<close>: the Weyl element \<open>w\<^sub>p\<close> of length \<open>l\<close> (\<open>p\<close> a family of units).\<close>
definition weyl_elem where "weyl_elem \<SS> l p = weyl_on \<SS> (\<lambda>a. a < l) p"

text \<open>Lean \<open>floorWeyl l c\<close>: the Weyl element \<open>w\<^sub>l(c)\<close> of the single floor \<open>l\<close>; it is 1 if
  \<open>l \<ge> \<rho>\<close> or \<open>c\<close> is not a unit.\<close>
definition floor_weyl where "floor_weyl \<SS> l c = weyl_on \<SS> (\<lambda>a. a = l) (\<lambda>_. c)"

text \<open>Lean \<open>simpleRootSum s\<close> (Lib/Adelic/Poincare/BesselSubgroup.lean): the sum of the
  superdiagonal entries of \<open>s\<close> on the frame, \<open>\<Sum>\<^sub>a s(f\<^sub>a, f\<^bsub>a+1\<^esub>)\<close>, \<open>a < \<rho>\<close>.\<close>
definition simple_root_sum where
  "simple_root_sum \<SS> s = (\<Sum>a<shape_rho \<SS>. s (bessel_frame \<SS> a) (bessel_frame \<SS> (a + 1)))"

end
