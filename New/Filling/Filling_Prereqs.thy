(*  Encodings and placeholders shared by the theories of New/Filling.
    Nothing here ports a file of New/Filling itself: the notions below belong to Mathlib or to src/Lib
    (unported), or to Lean files owned by other components (marked DUPLICATE-OF).

    Encoding conventions (see notes/New_Filling.md):
    - Lean index types (Fintype n) are subsets of the universal type index; Fin n is fin_index n.
      Tuples indexed by Fin n are functions on nat, used below n.
    - Lean \<open>Matrix m n R\<close>, for all index types at once, is the placeholder type \<open>'a mat\<close>, with its
      index sets mat_rows, mat_cols. Elements of matrix groups (GL, U(J), ...) are matrices.
    - Vectors are functions on index; equalities of vectors are stated on the index set.
    - Rings R with [CommRing R] [StarRing R] are types of class star_ring. *)
theory Filling_Prereqs
  imports "../Data/Admissible_Data" "HOL-Analysis.Analysis"
begin

section \<open>Index sets\<close>

text \<open>
  The universal index type. Lean's \<open>Fin n\<close>, \<open>Unit\<close>, \<open>\<alpha> \<oplus> \<beta>\<close>, \<open>\<alpha> \<times> \<beta>\<close> become the sets
  \<open>fin_index n\<close>, \<open>unit_index\<close>, \<open>sum_index A B\<close>, \<open>prod_index A B\<close>.
\<close>
(* DUPLICATE-OF: New/Exchange/Exchange_Prereqs.thy (same datatype, declared there by another agent) *)
datatype index = IFin nat | IUnit | IInl index | IInr index | IPair index index

definition fin_index :: "nat \<Rightarrow> index set" where "fin_index n = IFin ` {..<n}"
definition unit_index :: "index set" where "unit_index = {IUnit}"
definition sum_index :: "index set \<Rightarrow> index set \<Rightarrow> index set" where
  "sum_index A B = IInl ` A \<union> IInr ` B"
definition prod_index :: "index set \<Rightarrow> index set \<Rightarrow> index set" where
  "prod_index A B = (\<lambda>(a, b). IPair a b) ` (A \<times> B)"

text \<open>Lean \<open>Sum.elim f g\<close> (\<open>f \<oplus>\<^sub>v g\<close>) on the universal index type (\<open>undefined\<close> off sums).\<close>
definition sum_elim :: "(index \<Rightarrow> 'a) \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> 'a" where
  "sum_elim f g x = (case x of IInl a \<Rightarrow> f a | IInr b \<Rightarrow> g b | _ \<Rightarrow> undefined)"

text \<open>The natural number under \<open>IFin\<close> (0 elsewhere).\<close>
definition fin_val :: "index \<Rightarrow> nat" where
  "fin_val x = (case x of IFin a \<Rightarrow> a | _ \<Rightarrow> 0)"

section \<open>Rings with involution\<close>

text \<open>Mathlib \<open>Star\<close>, \<open>StarRing\<close> on a commutative ring.\<close>
class star =
  fixes star :: "'a \<Rightarrow> 'a"

class star_ring = comm_ring_1 + star +
  assumes star_add: "star (x + y) = star x + star y"
    and star_mult: "star (x * y) = star x * star y"
    and star_star: "star (star x) = x"

instantiation complex :: star_ring
begin
definition star_complex :: "complex \<Rightarrow> complex" where "star_complex = cnj"
instance by standard (simp_all add: star_complex_def)
end

text \<open>Mathlib \<open>IsUnit\<close> in a commutative ring.\<close>
abbreviation is_unit' :: "'a::comm_ring_1 \<Rightarrow> bool" where "is_unit' x \<equiv> x dvd 1"

text \<open>The inverse of a unit of a commutative ring (Mathlib \<open>(u\<inverse> : R\<^sup>\<times>)\<close>); 0 on non-units.\<close>
definition unit_inv :: "'a::comm_ring_1 \<Rightarrow> 'a" where
  "unit_inv x = (if x dvd 1 then (THE y. x * y = 1) else 0)"

text \<open>Lean \<open>unitOrOne c\<close> (Lib/DiscreteSeries/Bruhat/BigCell.lean): \<open>c\<close> if it is a unit, else 1.\<close>
definition unit_or_one :: "'a::comm_ring_1 \<Rightarrow> 'a" where
  "unit_or_one c = (if c dvd 1 then c else 1)"

text \<open>Lean \<open>wave c = exp (c - conj c)\<close> (Lib/General/LinearAlgebra/ExtendColumns.lean).\<close>
definition wave :: "complex \<Rightarrow> complex" where "wave c = exp (c - cnj c)"

text \<open>
  Lean \<open>padTuple c t a\<close> (Lib/DiscreteSeries/Bruhat/BigCell.lean), for \<open>c : Fin n \<rightarrow> C\<close>: the sequence
  that is \<open>c\<close> below \<open>n\<close>, \<open>t\<close> at \<open>n\<close> and 1 above.
\<close>
definition pad_tuple :: "nat \<Rightarrow> (nat \<Rightarrow> 'a::one) \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "pad_tuple n c t a = (if a < n then c a else if a = n then t else 1)"

section \<open>Shapes\<close>

text \<open>
  Lean structure \<open>Shape\<close> (Lib/General/LinearAlgebra/ExtendColumns.lean): a number \<open>\<rho>\<close>, a finite
  index set \<open>\<kappa>\<close> and an index \<open>k\<^sub>0\<close> in \<open>\<kappa>\<close>.
\<close>
typedef shape = "{(\<rho> :: nat, \<kappa> :: index set, k :: index). finite \<kappa> \<and> k \<in> \<kappa>}"
  by (rule exI[of _ "(0, {IUnit}, IUnit)"]) simp

setup_lifting type_definition_shape

lift_definition sh_\<rho> :: "shape \<Rightarrow> nat" is "\<lambda>(\<rho>, \<kappa>, k). \<rho>" .
lift_definition sh_\<kappa> :: "shape \<Rightarrow> index set" is "\<lambda>(\<rho>, \<kappa>, k). \<kappa>" .
lift_definition sh_k\<^sub>0 :: "shape \<Rightarrow> index" is "\<lambda>(\<rho>, \<kappa>, k). k" .

text \<open>Lean \<open>Shape.k\<close>, \<open>Shape.n\<close>, \<open>Shape.r\<close>: the rank of \<open>X\<^sub>0\<close>, \<open>n = \<rho> + 1\<close>, the rank of the space.\<close>
definition sh_k :: "shape \<Rightarrow> nat" where "sh_k \<ss> = card (sh_\<kappa> \<ss>)"
definition sh_n :: "shape \<Rightarrow> nat" where "sh_n \<ss> = sh_\<rho> \<ss> + 1"
definition sh_r :: "shape \<Rightarrow> nat" where "sh_r \<ss> = sh_\<rho> \<ss> + (sh_k \<ss> + 1) + sh_\<rho> \<ss>"

text \<open>Lean \<open>Shape.MiddleIndex = \<kappa> \<oplus> Unit\<close> and \<open>Shape.BesselIndex = Fin \<rho> \<oplus> MiddleIndex \<oplus> Fin \<rho>\<close>.\<close>
definition middle_index :: "shape \<Rightarrow> index set" where
  "middle_index \<ss> = sum_index (sh_\<kappa> \<ss>) unit_index"
definition bessel_index :: "shape \<Rightarrow> index set" where
  "bessel_index \<ss> =
     sum_index (fin_index (sh_\<rho> \<ss>)) (sum_index (middle_index \<ss>) (fin_index (sh_\<rho> \<ss>)))"

text \<open>The indices of \<open>e\<^sub>a\<close>, of the basis vector \<open>j\<close> of \<open>X\<^sub>0\<close> (Lean \<open>Shape.indexX\<^sub>0\<close>), of \<open>z\<close> (Lean
  \<open>Shape.z\<close>) and of \<open>e\<^sup>*\<^sub>a\<close> (Lean \<open>eStar\<close>).\<close>
definition ix_e :: "nat \<Rightarrow> index" where "ix_e a = IInl (IFin a)"
definition ix_X\<^sub>0 :: "index \<Rightarrow> index" where "ix_X\<^sub>0 j = IInr (IInl (IInl j))"
definition ix_z :: index where "ix_z = IInr (IInl (IInr IUnit))"
definition ix_estar :: "nat \<Rightarrow> index" where "ix_estar a = IInr (IInr (IFin a))"

text \<open>Lean \<open>Shape.besselFrame\<close>: the frame \<open>(e\<^sub>1, \<dots>, e\<^sub>\<rho>, z)\<close>, positions \<open>0, \<dots>, \<rho>\<close>.\<close>
definition bessel_frame :: "shape \<Rightarrow> nat \<Rightarrow> index" where
  "bessel_frame \<ss> a = (if a < sh_\<rho> \<ss> then ix_e a else ix_z)"

text \<open>Lean \<open>FI.level\<close>: \<open>i\<close> on \<open>e\<^sub>i\<close>, \<open>\<rho>\<close> on the middle block, \<open>2\<rho> - i\<close> on \<open>e\<^sup>*\<^sub>i\<close>.\<close>
definition fi_level :: "shape \<Rightarrow> index \<Rightarrow> nat" where
  "fi_level \<ss> x = (case x of IInl a \<Rightarrow> fin_val a | IInr (IInr a) \<Rightarrow> 2 * sh_\<rho> \<ss> - fin_val a
                    | _ \<Rightarrow> sh_\<rho> \<ss>)"

section \<open>Matrices\<close>

text \<open>
  Placeholder for Mathlib \<open>Matrix m n R\<close> (functions \<open>m \<rightarrow> n \<rightarrow> R\<close>), for all finite index types
  \<open>m\<close>, \<open>n\<close> (subsets of \<open>index\<close>) at once. AFP candidate: \<open>Jordan_Normal_Form.Matrix\<close> (\<open>'a mat\<close>,
  indexed by naturals; not in the base session).
  Sum, difference, negative and product are Mathlib's; the product is the matrix product.
\<close>
typedecl 'a mat
instantiation mat :: (type) "{plus,minus,uminus,times}" begin instance .. end

text \<open>The index sets of a matrix, \<open>Matrix.of\<close> with its index sets, and the entries.\<close>
consts mat_rows :: "'a mat \<Rightarrow> index set"
consts mat_cols :: "'a mat \<Rightarrow> index set"
consts mat_of :: "index set \<Rightarrow> index set \<Rightarrow> (index \<Rightarrow> index \<Rightarrow> 'a) \<Rightarrow> 'a mat"
consts mat_entry :: "'a mat \<Rightarrow> index \<Rightarrow> index \<Rightarrow> 'a"

notation mat_entry (\<open>_ $$ '(_, _')\<close> [1000, 0, 0] 999)

text \<open>Mathlib \<open>Matrix.conjTranspose\<close> (\<open>A\<^sup>H\<close>), \<open>Matrix.transpose\<close>, \<open>Matrix.det\<close>, \<open>c \<bullet> A\<close>.\<close>
consts mat_ct :: "'a mat \<Rightarrow> 'a mat"
consts mat_tr :: "'a mat \<Rightarrow> 'a mat"
consts mat_det :: "'a mat \<Rightarrow> 'a"
consts mat_smult :: "'a \<Rightarrow> 'a mat \<Rightarrow> 'a mat"

text \<open>Mathlib \<open>Matrix.mulVec\<close> (\<open>A *\<^sub>v x\<close>) and \<open>Matrix.vecMul\<close>.\<close>
consts mat_mulvec :: "'a mat \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> 'a"  (infixr \<open>*\<^sub>v\<close> 73)
consts mat_vecmul :: "(index \<Rightarrow> 'a) \<Rightarrow> 'a mat \<Rightarrow> index \<Rightarrow> 'a"

text \<open>Mathlib \<open>Matrix.map\<close>: a function applied to every entry.\<close>
definition mat_map :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a mat \<Rightarrow> 'b mat" where
  "mat_map f A = mat_of (mat_rows A) (mat_cols A) (\<lambda>i j. f (A $$ (i, j)))"

text \<open>Mathlib \<open>Matrix.submatrix A f g\<close>, with the new index sets \<open>m\<close>, \<open>n\<close>.\<close>
definition submatrix :: "index set \<Rightarrow> index set \<Rightarrow> 'a mat \<Rightarrow> (index \<Rightarrow> index) \<Rightarrow> (index \<Rightarrow> index) \<Rightarrow> 'a mat"
  where "submatrix m n A f g = mat_of m n (\<lambda>i j. A $$ (f i, g j))"

text \<open>The identity and zero matrices, diagonal matrices (Mathlib \<open>1\<close>, \<open>0\<close>, \<open>diagonal\<close>).\<close>
definition mat_diag :: "index set \<Rightarrow> (index \<Rightarrow> 'a::zero) \<Rightarrow> 'a mat" where
  "mat_diag n f = mat_of n n (\<lambda>i j. if i = j then f i else 0)"
definition mat_one :: "index set \<Rightarrow> 'a::{zero,one} mat" where "mat_one n = mat_diag n (\<lambda>_. 1)"
definition mat_zero :: "index set \<Rightarrow> index set \<Rightarrow> 'a::zero mat" where
  "mat_zero m n = mat_of m n (\<lambda>_ _. 0)"

text \<open>Mathlib \<open>fromBlocks\<close>, \<open>fromRows\<close>, \<open>fromCols\<close>.\<close>
definition from_blocks :: "'a mat \<Rightarrow> 'a mat \<Rightarrow> 'a mat \<Rightarrow> 'a mat \<Rightarrow> 'a mat" where
  "from_blocks A B C D =
     mat_of (sum_index (mat_rows A) (mat_rows C)) (sum_index (mat_cols A) (mat_cols B))
       (\<lambda>i j. case i of
          IInl a \<Rightarrow> (case j of IInl b \<Rightarrow> A $$ (a, b) | IInr b \<Rightarrow> B $$ (a, b) | _ \<Rightarrow> undefined)
        | IInr a \<Rightarrow> (case j of IInl b \<Rightarrow> C $$ (a, b) | IInr b \<Rightarrow> D $$ (a, b) | _ \<Rightarrow> undefined)
        | _ \<Rightarrow> undefined)"
definition from_rows :: "'a mat \<Rightarrow> 'a mat \<Rightarrow> 'a mat" where
  "from_rows A C = mat_of (sum_index (mat_rows A) (mat_rows C)) (mat_cols A)
     (\<lambda>i j. case i of IInl a \<Rightarrow> A $$ (a, j) | IInr a \<Rightarrow> C $$ (a, j) | _ \<Rightarrow> undefined)"
definition from_cols :: "'a mat \<Rightarrow> 'a mat \<Rightarrow> 'a mat" where
  "from_cols A B = mat_of (mat_rows A) (sum_index (mat_cols A) (mat_cols B))
     (\<lambda>i j. case j of IInl b \<Rightarrow> A $$ (i, b) | IInr b \<Rightarrow> B $$ (i, b) | _ \<Rightarrow> undefined)"

text \<open>Mathlib \<open>vecMulVec x y\<close> (the matrix \<open>x\<^sub>i y\<^sub>j\<close>) and the dot product \<open>x \<bullet>\<^sub>v y\<close> over an index set.\<close>
definition vec_mul_vec :: "index set \<Rightarrow> index set \<Rightarrow> (index \<Rightarrow> 'a::times) \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> 'a mat"
  where "vec_mul_vec m n x y = mat_of m n (\<lambda>i j. x i * y j)"
definition dotp :: "index set \<Rightarrow> (index \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "dotp n x y = (\<Sum>i\<in>n. x i * y i)"

text \<open>Mathlib \<open>GL n R\<close> (as matrices) and the inverse in it.\<close>
definition GL :: "index set \<Rightarrow> 'a::{zero,one} mat set" where
  "GL n = {\<gamma>. mat_rows \<gamma> = n \<and> mat_cols \<gamma> = n \<and>
     (\<exists>\<delta>. mat_rows \<delta> = n \<and> mat_cols \<delta> = n \<and> \<gamma> * \<delta> = mat_one n \<and> \<delta> * \<gamma> = mat_one n)}"
definition mat_inv :: "'a::{zero,one} mat \<Rightarrow> 'a mat" where
  "mat_inv \<gamma> = (SOME \<delta>. mat_rows \<delta> = mat_rows \<gamma> \<and> mat_cols \<delta> = mat_rows \<gamma> \<and>
     \<gamma> * \<delta> = mat_one (mat_rows \<gamma>) \<and> \<delta> * \<gamma> = mat_one (mat_rows \<gamma>))"

text \<open>Lean \<open>U J\<close> (Lib/General/Groups/ValuationPair.lean): the \<open>g\<close> in \<open>GL\<^sub>n(R)\<close> with \<open>g\<^sup>H J g = J\<close>.\<close>
definition unitary_group :: "index set \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat set" where
  "unitary_group n J = {\<gamma> \<in> GL n. mat_ct \<gamma> * J * \<gamma> = J}"

text \<open>Lean \<open>intGL n O\<close>: matrices in \<open>GL\<^sub>n\<close> with entries in \<open>O\<close> whose inverse has entries in \<open>O\<close>.\<close>
definition int_GL :: "index set \<Rightarrow> 'a::{zero,one} set \<Rightarrow> 'a mat set" where
  "int_GL n Oi = {\<gamma> \<in> GL n. (\<forall>i\<in>n. \<forall>j\<in>n. \<gamma> $$ (i, j) \<in> Oi \<and> (mat_inv \<gamma>) $$ (i, j) \<in> Oi)}"

text \<open>Lean \<open>IsUnimodular\<close> (Lib/General/LinearAlgebra/AdelicRingDefs.lean): hermitian and in
  \<open>GL\<^sub>n(O)\<close>.\<close>
definition is_unimodular :: "index set \<Rightarrow> 'a::{zero,one} set \<Rightarrow> 'a mat \<Rightarrow> bool" where
  "is_unimodular n Oi T \<longleftrightarrow> mat_ct T = T \<and> T \<in> int_GL n Oi"

text \<open>Lean class \<open>IsHermUnit J\<close>: hermitian and invertible.\<close>
definition is_herm_unit :: "index set \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> bool" where
  "is_herm_unit n J \<longleftrightarrow> mat_ct J = J \<and> J \<in> GL n"

text \<open>Lean \<open>leadingMinor Z l\<close>: the determinant of the upper left \<open>l \<times> l\<close> block (indices \<open>Fin\<close>).\<close>
definition leading_minor :: "'a mat \<Rightarrow> nat \<Rightarrow> 'a" where
  "leading_minor Z l = mat_det (submatrix (fin_index l) (fin_index l) Z id id)"

text \<open>Lean \<open>Filling.scaleAt p k\<^sub>0\<close>: the diagonal matrix with \<open>p\<close> at \<open>k\<^sub>0\<close> and 1 elsewhere.\<close>
definition scale_at :: "index set \<Rightarrow> 'a::{zero,one} \<Rightarrow> index \<Rightarrow> 'a mat" where
  "scale_at n p k = mat_diag n (\<lambda>i. if i = k then p else 1)"

text \<open>Lean \<open>inclMatrix R u\<close> for \<open>u : m \<rightarrow> n\<close>: the \<open>n \<times> m\<close> matrix with columns \<open>e\<^bsub>u(j)\<^esub>\<close>.\<close>
definition incl_matrix :: "index set \<Rightarrow> index set \<Rightarrow> (index \<Rightarrow> index) \<Rightarrow> 'a::{zero,one} mat" where
  "incl_matrix n m u = mat_of n m (\<lambda>i j. if i = u j then 1 else 0)"

section \<open>Forms on a shape\<close>

text \<open>Lean \<open>Shape.middleGram N\<close>: identity on \<open>X\<^sub>0\<close> and \<open>-N\<close> at \<open>z\<close> (a \<open>Shape.Form\<close>: a matrix on
  \<open>middle_index\<close>).\<close>
definition middle_gram :: "shape \<Rightarrow> 'a::{zero,one,uminus} \<Rightarrow> 'a mat" where
  "middle_gram \<ss> N = from_blocks (mat_one (sh_\<kappa> \<ss>)) (mat_zero (sh_\<kappa> \<ss>) unit_index)
     (mat_zero unit_index (sh_\<kappa> \<ss>)) (mat_of unit_index unit_index (\<lambda>_ _. - N))"

text \<open>Lean \<open>Shape.Form.splitGram T\<close>: \<open>\<rho>\<close> hyperbolic planes pairing \<open>e\<^sub>j\<close> with \<open>e\<^sup>*\<^sub>j\<close>, and \<open>T\<close> in the
  middle (Lean \<open>hyperbolicGram\<close>).\<close>
definition split_gram :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat" where
  "split_gram \<ss> T = (let F = fin_index (sh_\<rho> \<ss>); M = middle_index \<ss> in
     from_blocks (mat_zero F F) (from_cols (mat_zero F M) (mat_one F))
       (from_rows (mat_zero M F) (mat_one F))
       (from_blocks T (mat_zero M F) (mat_zero F M) (mat_zero F F)))"

text \<open>Lean \<open>Shape.Form.G\<close>: the unitary group of the whole space.\<close>
definition form_G :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat set" where
  "form_G \<ss> T = unitary_group (bessel_index \<ss>) (split_gram \<ss> T)"

text \<open>Lean \<open>frameImage \<gamma>\<close>: the columns of \<open>\<gamma>\<close> at the frame indices (columns indexed by
  \<open>Fin (\<rho> + 1)\<close>).\<close>
definition frame_image :: "shape \<Rightarrow> 'a mat \<Rightarrow> 'a mat" where
  "frame_image \<ss> \<gamma> = submatrix (bessel_index \<ss>) (fin_index (sh_n \<ss>)) \<gamma> id (bessel_frame \<ss> \<circ> fin_val)"

text \<open>Lean \<open>Shape.Form.frameGram T \<gamma>\<close>: \<open>Z(\<gamma>) = (h(f\<^sub>j, \<gamma> f\<^sub>l))\<close>, the submatrix of \<open>J \<gamma>\<close> on the frame.\<close>
definition frame_gram :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat \<Rightarrow> 'a mat" where
  "frame_gram \<ss> T \<gamma> = submatrix (fin_index (sh_n \<ss>)) (fin_index (sh_n \<ss>)) (split_gram \<ss> T * \<gamma>)
     (bessel_frame \<ss> \<circ> fin_val) (bessel_frame \<ss> \<circ> fin_val)"

text \<open>Lean \<open>Shape.Form.besselU\<close>: the unipotent group \<open>\<UU>\<close>, the elements of the unitary group that
  agree with 1 at the entries \<open>(i, j)\<close> with \<open>level j \<le> level i\<close>.\<close>
definition bessel_U :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat set" where
  "bessel_U \<ss> T = {\<gamma> \<in> form_G \<ss> T. \<forall>i\<in>bessel_index \<ss>. \<forall>j\<in>bessel_index \<ss>.
     fi_level \<ss> j \<le> fi_level \<ss> i \<longrightarrow> \<gamma> $$ (i, j) = (if i = j then 1 else 0)}"

text \<open>Lean \<open>Shape.Form.besselU0\<close>: the elements of \<open>\<UU>\<close> that fix every vector of the frame.\<close>
definition bessel_U0 :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat set" where
  "bessel_U0 \<ss> T = {\<gamma> \<in> bessel_U \<ss> T. \<forall>i\<in>bessel_index \<ss>. \<forall>a<sh_n \<ss>.
     \<gamma> $$ (i, bessel_frame \<ss> a) = (if i = bessel_frame \<ss> a then 1 else 0)}"

text \<open>Lean \<open>simpleRootSum s\<close> (Lib/Adelic/Poincare/BesselSubgroup.lean): the sum of the entries
  just above the diagonal of the block of \<open>s\<close> on the frame.\<close>
definition simple_root_sum :: "shape \<Rightarrow> 'a::comm_ring_1 mat \<Rightarrow> 'a" where
  "simple_root_sum \<ss> s = (\<Sum>a<sh_\<rho> \<ss>. s $$ (bessel_frame \<ss> a, bessel_frame \<ss> (a + 1)))"

text \<open>Lean \<open>eichlerMap J x u \<varsigma>\<close> (Lib/DiscreteSeries/Bruhat/EichlerMaps.lean): the matrix of
  \<open>v \<mapsto> v + h(u, v) x - h(x, v) (u + \<varsigma> x)\<close>.\<close>
definition eichler_map ::
  "index set \<Rightarrow> 'a::star_ring mat \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> (index \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a mat" where
  "eichler_map n J x u c = mat_one n + vec_mul_vec n n x (mat_vecmul (star \<circ> u) J)
     - vec_mul_vec n n (\<lambda>i. u i + c * x i) (mat_vecmul (star \<circ> x) J)"

text \<open>The typing condition \<open>T : Shape.Form R\<close>: a square matrix on \<open>middle_index\<close>.\<close>
definition is_form :: "shape \<Rightarrow> 'a mat \<Rightarrow> bool" where
  "is_form \<ss> T \<longleftrightarrow> mat_rows T = middle_index \<ss> \<and> mat_cols T = middle_index \<ss>"

section \<open>Rings given by their operations\<close>

text \<open>
  A ring structure on a subset of a type, for rings that are not type classes here (products,
  rings depending on values such as adelic rings). Mathlib: a \<open>CommRing\<close> instance.
\<close>
record 'c ring_ops =
  r_carrier :: "'c set"
  r_zero :: 'c
  r_one :: 'c
  r_add :: "'c \<Rightarrow> 'c \<Rightarrow> 'c"
  r_neg :: "'c \<Rightarrow> 'c"
  r_mul :: "'c \<Rightarrow> 'c \<Rightarrow> 'c"

definition r_sub :: "'c ring_ops \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> 'c" where
  "r_sub R x y = r_add R x (r_neg R y)"

definition r_unit :: "'c ring_ops \<Rightarrow> 'c \<Rightarrow> bool" where
  "r_unit R x \<longleftrightarrow> x \<in> r_carrier R \<and> (\<exists>y\<in>r_carrier R. r_mul R x y = r_one R)"

text \<open>The inverse of a unit (\<open>r_zero\<close> on non-units).\<close>
definition r_inv :: "'c ring_ops \<Rightarrow> 'c \<Rightarrow> 'c" where
  "r_inv R x = (if r_unit R x then (THE y. y \<in> r_carrier R \<and> r_mul R x y = r_one R) else r_zero R)"

text \<open>Lean \<open>unitOrOne\<close> for such a ring.\<close>
definition r_unit_or_one :: "'c ring_ops \<Rightarrow> 'c \<Rightarrow> 'c" where
  "r_unit_or_one R c = (if r_unit R c then c else r_one R)"

text \<open>The product \<open>\<Prod>\<^bsub>a<l\<^esub> p a\<close> in such a ring.\<close>
primrec r_prod :: "'c ring_ops \<Rightarrow> (nat \<Rightarrow> 'c) \<Rightarrow> nat \<Rightarrow> 'c" where
  "r_prod R p 0 = r_one R"
| "r_prod R p (Suc l) = r_mul R (r_prod R p l) (p l)"

text \<open>The ring structure of a type of class \<open>comm_ring_1\<close>.\<close>
definition class_ring :: "'a::comm_ring_1 ring_ops" where
  "class_ring = \<lparr>r_carrier = UNIV, r_zero = 0, r_one = 1, r_add = (+), r_neg = uminus, r_mul = (*)\<rparr>"

text \<open>The product ring \<open>(T \<rightarrow> \<complex>) \<times> C\<close> for a set \<open>T\<close> of indices (functions extensional on \<open>T\<close>).\<close>
definition pi_prod_ring :: "'t set \<Rightarrow> 'c ring_ops \<Rightarrow> (('t \<Rightarrow> complex) \<times> 'c) ring_ops" where
  "pi_prod_ring T R = \<lparr>r_carrier = (T \<rightarrow>\<^sub>E UNIV) \<times> r_carrier R,
     r_zero = (\<lambda>v\<in>T. 0, r_zero R), r_one = (\<lambda>v\<in>T. 1, r_one R),
     r_add = (\<lambda>x y. (\<lambda>v\<in>T. fst x v + fst y v, r_add R (snd x) (snd y))),
     r_neg = (\<lambda>x. (\<lambda>v\<in>T. - fst x v, r_neg R (snd x))),
     r_mul = (\<lambda>x y. (\<lambda>v\<in>T. fst x v * fst y v, r_mul R (snd x) (snd y)))\<rparr>"

section \<open>Measure theory\<close>

text \<open>Mathlib \<open>MeasureTheory.SFinite\<close>: a countable sum of finite measures. AFP candidate:
  \<open>S_Finite_Measure_Monad.s_finite_measure\<close> (not in the base session).\<close>
definition s_finite_measure' :: "'a measure \<Rightarrow> bool" where
  "s_finite_measure' \<mu> \<longleftrightarrow> (\<exists>\<mu>s :: nat \<Rightarrow> 'a measure.
     (\<forall>i. finite_measure (\<mu>s i) \<and> sets (\<mu>s i) = sets \<mu>) \<and>
     (\<forall>A\<in>sets \<mu>. emeasure \<mu> A = (\<Sum>i. emeasure (\<mu>s i) A)))"

text \<open>Mathlib \<open>LowerSemicontinuousAt f x\<close>, within a set.\<close>
definition lsc_at_within :: "('a::topological_space \<Rightarrow> 'b::linorder) \<Rightarrow> 'a \<Rightarrow> 'a set \<Rightarrow> bool" where
  "lsc_at_within f x S \<longleftrightarrow> (\<forall>y<f x. eventually (\<lambda>x'. y < f x') (inf (nhds x) (principal S)))"

text \<open>Mathlib \<open>Matrix.PosSemidef\<close> for a complex matrix indexed by \<open>{..<m}\<close>: hermitian with
  \<open>0 \<le> x\<^sup>* M x\<close> (complex order: real and nonnegative).\<close>
definition pos_semidef :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> bool" where
  "pos_semidef m M \<longleftrightarrow> (\<forall>i<m. \<forall>j<m. M j i = cnj (M i j)) \<and>
     (\<forall>x. let q = (\<Sum>i<m. \<Sum>j<m. cnj (x i) * M i j * x j) in Im q = 0 \<and> 0 \<le> Re q)"

section \<open>Placeholders\<close>

text \<open>
  Lean class \<open>SemilocalField F\<close> (Lib/General/Topology/LocalDefs.lean): a finite product of
  non-archimedean local fields, given by a locally compact ring with Haar measure \<open>volume\<close>, a
  compact open subring \<open>O\<close> of volume one and a topologically nilpotent unit \<open>\<varpi>\<close> of \<open>O\<close>. Here it
  is a value: the record of its data. AFP checked: \<open>Padic_Field\<close>, \<open>Padic_Ints\<close>, \<open>Valuation\<close>
  give single local fields, no finite products with Haar measure.
\<close>
record 'f semilocal =
  sl_ring :: "'f ring_ops"
  sl_open :: "'f set set"
  sl_volume :: "'f measure"
  sl_O :: "'f set"
  sl_unif :: 'f

text \<open>The axioms of the class \<open>SemilocalField\<close> for such a record (placeholder).\<close>
consts is_semilocal_field :: "'f semilocal \<Rightarrow> bool"

text \<open>Lean \<open>genIndex : MulChar R \<real>\<close> (Lib/General/Measure/HaarModulus.lean): the generalised index
  \<open>[R : xR]\<close>, the inverse of the Haar modulus of multiplication by \<open>x\<close>.\<close>
consts gen_index :: "'f semilocal \<Rightarrow> 'f \<Rightarrow> real"

end
