(*  Prerequisites of the port of New/DiscreteSeries: notions of the unported Lean files
      Lib/General/LinearAlgebra/FramedCoefficient.lean   (logOneAdd, coordProj, intDiagonal, SignFrame, \<dots>)
      Lib/General/LinearAlgebra/HuaIntegral.lean         (principalMinor)
      Lib/General/Groups/ValuationPair.lean              (signMatrix, USign, inclMatrix, U.inl)
      Lib/DiscreteSeries/FlenstedJensen/RepresentationDefs.lean (HCParam, weightMinors, dsCoeff, \<dots>)
      Lib/DiscreteSeries/Haar/CompactDualMeasure.lean    (the measure on U(J))
    and of Mathlib (Frobenius and operator norms of matrices, star projections, finprod).

    Encoding (it continues the one of RealPlace_Prereqs).
    \<^item> A Lean index type \<open>n\<close> with \<open>[Fintype n]\<close> is an index SET \<open>I :: 'n set\<close>; every notion takes the
      index set as an explicit argument, and the statements assume \<open>finite I\<close>. A matrix over \<open>n\<close> is
      a function \<open>'n \<Rightarrow> 'n \<Rightarrow> complex\<close> in \<open>mat_on I I\<close>. This is forced by New/DiscreteSeries/
      BesselExistence.lean, where \<open>n\<close> is \<open>\<SS>.BesselIndex\<close>, the set \<open>bidx \<SS>\<close>.
    \<^item> Signs \<open>\<epsilon> : n \<rightarrow> \<int>\<^sup>\<times>\<close> are functions \<open>'n \<Rightarrow> int\<close> with \<open>is_signs I \<epsilon>\<close> (values \<open>\<plusminus>1\<close> on \<open>I\<close>), an
      explicit hypothesis of the statements. Lean \<open>HCParam \<epsilon> = n \<rightarrow> \<int>\<close> is \<open>'n \<Rightarrow> int\<close>.
    \<^item> Elements of a group of matrices (\<open>USign \<epsilon>\<close>, \<open>maxCompactU \<epsilon>\<close>, \<open>U J\<close>) are the matrices
      themselves, members of a set.
    \<^item> Measures on such a group are measures on the type of matrices whose space is the group.

    This theory builds on RealPlace_Bessel_Prereqs (the prerequisites of the port of New/RealPlace)
    and uses its entrywise matrix arithmetic \<open>madd\<close> (\<open>+\<^sub>m\<close>), \<open>msub\<close> (\<open>-\<^sub>m\<close>), \<open>mneg\<close>, \<open>msmul\<close>
    (\<open>*\<^sub>m\<close>), the operator norm \<open>opnorm I I\<close> (Lean \<open>Matrix.Norms.L2Operator\<close>), \<open>incl_mat\<close> (Lean
    \<open>inclMatrix\<close>), the measure \<open>haar_U I J\<close> on \<open>U(J)\<close> (Lean \<open>haarU\<close>, the \<open>volume\<close> of \<open>U J\<close>),
    \<open>G\<^sub>1\<close>, \<open>J\<^sub>1\<close>, \<open>embed_H\<close>, \<open>bessel_haar\<close>, \<open>bessel_quot_measure\<close>, \<open>bessel_size\<close>. *)
theory New_DS_Prereqs
  imports "../RealPlace/RealPlace_Bessel_Prereqs"
begin

section \<open>Matrix algebra on index sets\<close>

text \<open>Mathlib \<open>Matrix.trace\<close> on the index set \<open>I\<close>.\<close>
definition mat_trace :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> 'a" where
  "mat_trace I X = (\<Sum>i\<in>I. X i i)"

text \<open>Mathlib \<open>\<lbrakk>X, Y\<rbrakk> = X * Y - Y * X\<close> (the Lie bracket of the ring of matrices).\<close>
definition lie :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "lie I X Y = msub (mat_mul I X Y) (mat_mul I Y X)"

text \<open>Mathlib \<open>Matrix.Norms.Frobenius\<close>: the Hilbert--Schmidt norm \<open>(\<Sum>\<^sub>i\<^sub>j |X\<^sub>i\<^sub>j|\<^sup>2)\<^bsup>1/2\<^esup>\<close>.\<close>
definition frob_norm :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> real" where
  "frob_norm I X = sqrt (\<Sum>i\<in>I. \<Sum>j\<in>I. (cmod (X i j))\<^sup>2)"

text \<open>Mathlib \<open>IsStarProjection P\<close>: \<open>P\<^sup>2 = P\<close> and \<open>P\<^sup>H = P\<close> (an orthogonal projection).\<close>
definition is_star_projection :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::star_ring) \<Rightarrow> bool" where
  "is_star_projection I P \<longleftrightarrow> mat_mul I P P = P \<and> herm P = P"

text \<open>Lean \<open>IsHermInvolution J\<close> (Lib/DiscreteSeries/Haar/UnitaryNorm.lean): \<open>J\<^sup>H = J\<close> and
  \<open>J\<^sup>2 = 1\<close>.\<close>
definition is_herm_involution :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::star_ring) \<Rightarrow> bool" where
  "is_herm_involution I J \<longleftrightarrow> herm J = J \<and> mat_mul I J J = mat_one I"

text \<open>Lean \<open>coordProj p\<close> (Lib/General/LinearAlgebra/FramedCoefficient.lean): the diagonal matrix
  with entry 1 at the indices satisfying \<open>p\<close> and 0 at the other indices.\<close>
definition coord_proj :: "'i set \<Rightarrow> ('i \<Rightarrow> bool) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1" where
  "coord_proj I p = mat_one {i\<in>I. p i}"

text \<open>Lean \<open>principalMinor y p\<close> (Lib/General/LinearAlgebra/HuaIntegral.lean): the principal minor
  of \<open>y\<close> on the set of indices satisfying \<open>p\<close> (it is 1 if no index satisfies \<open>p\<close>).\<close>
definition principal_minor :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> ('i \<Rightarrow> bool) \<Rightarrow> 'a" where
  "principal_minor I y p = mat_det {i\<in>I. p i} y"

text \<open>Lean \<open>intDiagonal w\<close>: the complex diagonal matrix of an integer vector.\<close>
definition int_diagonal :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex" where
  "int_diagonal I w = mat_diag I (\<lambda>i. of_int (w i))"

text \<open>Lean \<open>logOneAdd X = \<integral>\<^sub>0\<^sup>1 (1 + sX)\<inverse> X ds\<close> (Lib/General/LinearAlgebra/FramedCoefficient.lean), the
  logarithm of \<open>1 + X\<close> for small \<open>X\<close>. The Lean integral is a Bochner integral of a matrix valued
  function: it is 0 unless every entry is integrable. The inverse is 0 at singular matrices.\<close>
definition log_one_add_integrand :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex" where
  "log_one_add_integrand I X s =
     mat_mul I (mat_inv I (madd (mat_one I) (msmul (of_real s) X))) X"

definition log_one_add :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex" where
  "log_one_add I X =
     (if \<forall>i\<in>I. \<forall>j\<in>I. set_integrable lborel {0..1} (\<lambda>s. log_one_add_integrand I X s i j)
      then (\<lambda>i j. if i \<in> I \<and> j \<in> I then (LINT s:{0..1}|lborel. log_one_add_integrand I X s i j) else 0)
      else (\<lambda>_ _. 0))"

text \<open>Mathlib \<open>\<Prod>\<^sup>f t, f t\<close> (\<open>finprod\<close>): the product over the multiplicative support of \<open>f\<close> if it is
  finite, and 1 otherwise.\<close>
definition fin_prod :: "('t \<Rightarrow> 'a::comm_monoid_mult) \<Rightarrow> 'a" where
  "fin_prod f = (if finite {t. f t \<noteq> 1} then (\<Prod>t\<in>{t. f t \<noteq> 1}. f t) else 1)"

section \<open>Signs, the groups \<open>U(diag \<epsilon>)\<close> and \<open>K\<close>\<close>

text \<open>Lean \<open>\<epsilon> : n \<rightarrow> \<int>\<^sup>\<times>\<close>: the values on the index set are \<open>\<plusminus>1\<close>.\<close>
definition is_signs :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> bool" where
  "is_signs I \<epsilon> \<longleftrightarrow> (\<forall>i\<in>I. \<epsilon> i = 1 \<or> \<epsilon> i = - 1)"

text \<open>Lean \<open>signMatrix \<epsilon>\<close>: the complex diagonal matrix of the signs.\<close>
definition sign_matrix :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> complex" where
  "sign_matrix I \<epsilon> = mat_diag I (\<lambda>i. of_int (\<epsilon> i))"

text \<open>Lean \<open>USign \<epsilon> = U (signMatrix \<epsilon>)\<close>: the unitary group \<open>U(diag \<epsilon>)\<close>.\<close>
definition u_sign :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) set" where
  "u_sign I \<epsilon> = unitary_group I (sign_matrix I \<epsilon>)"

text \<open>Mathlib \<open>unitaryGroup n \<complex>\<close> (equal to Lean \<open>U 1\<close> as a set of matrices).\<close>
abbreviation u_one :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) set" where
  "u_one I \<equiv> unitary_group I (mat_one I)"

text \<open>Lean \<open>maxCompactU \<epsilon>\<close>: the subgroup \<open>K = U(diag \<epsilon>) \<inter> U(n)\<close> of \<open>U(diag \<epsilon>)\<close>.\<close>
definition max_compact_U :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) set" where
  "max_compact_U I \<epsilon> = u_one I \<inter> u_sign I \<epsilon>"

text \<open>Lean \<open>haarK \<epsilon> = haarMeasure \<top>\<close>: the Haar measure of total mass one on the compact group
  \<open>K\<close>. It is defined here as the left invariant Borel probability measure on \<open>K\<close> (which exists
  and is unique; neither fact is proved here).\<close>
definition haar_K :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) measure" where
  "haar_K I \<epsilon> = (SOME \<mu>. space \<mu> = max_compact_U I \<epsilon> \<and>
       sets \<mu> = sets (restrict_space borel (max_compact_U I \<epsilon>)) \<and>
       emeasure \<mu> (max_compact_U I \<epsilon>) = 1 \<and>
       (\<forall>k\<in>max_compact_U I \<epsilon>. distr \<mu> \<mu> (mat_mul I k) = \<mu>))"

text \<open>Lean \<open>entryMask r\<close>: keeps the entry \<open>(i, j)\<close> when \<open>r i j\<close> holds and replaces it by 0
  otherwise.\<close>
definition entry_mask :: "'i set \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> bool) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::zero) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "entry_mask I r X = (\<lambda>i j. if i \<in> I \<and> j \<in> I \<and> r i j then X i j else 0)"

text \<open>Lean \<open>blockDiagPart \<epsilon> g\<close>: the entries \<open>g\<^sub>i\<^sub>j\<close> with \<open>\<epsilon>\<^sub>i = \<epsilon>\<^sub>j\<close>, and 0 elsewhere.\<close>
definition block_diag_part :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> 'a::zero) \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a" where
  "block_diag_part I \<epsilon> = entry_mask I (\<lambda>i j. \<epsilon> i = \<epsilon> j)"

section \<open>Harish-Chandra parameters and the discrete series coefficient\<close>

text \<open>Lean \<open>weightMinors l g\<close>: the function \<open>m\<^sub>l(g)\<close>, the product over \<open>t \<in> \<int>\<close> of the principal
  minor of \<open>g\<close> on \<open>{i. l\<^sub>i \<ge> t}\<close>, each factor with \<open>t \<le> 0\<close> divided by \<open>det g\<close>.\<close>
definition weight_minors :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> complex" where
  "weight_minors I l g =
     fin_prod (\<lambda>t::int. principal_minor I g (\<lambda>i. t \<le> l i) / (if t \<le> 0 then mat_det I g else 1))"

text \<open>Lean \<open>gapThreshold n A = 500 n\<^sup>3 + A\<close>.\<close>
definition gap_threshold :: "'i set \<Rightarrow> nat \<Rightarrow> real" where
  "gap_threshold I A = 500 * real (card I) ^ 3 + real A"

text \<open>Lean \<open>twoRho l r i\<close>: \<open>#{j. r i j \<and> l\<^sub>j < l\<^sub>i} - #{j. r i j \<and> l\<^sub>i < l\<^sub>j}\<close>, the sum of the roots
  selected by \<open>r\<close> that are positive for \<open>l\<close>.\<close>
definition two_rho :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> bool) \<Rightarrow> 'i \<Rightarrow> int" where
  "two_rho I l r i = int (card {j\<in>I. r i j \<and> l j < l i}) - int (card {j\<in>I. r i j \<and> l i < l j})"

text \<open>Lean \<open>paramAddRho l\<close>: the integer vector \<open>\<mu>\<close> with entries \<open>(l\<^sub>i + 2\<rho>\<^sub>i)/2\<close> rounded down; it
  is \<open>\<lambda> + \<rho>\<close> for a parameter \<open>l = 2\<lambda>\<close>.\<close>
definition param_add_rho :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> 'i \<Rightarrow> int" where
  "param_add_rho I l i = (l i + two_rho I l (\<lambda>_ _. True) i) div 2"

text \<open>Lean \<open>weylDimensionPoly l\<close>: the product of \<open>\<lambda>\<^sub>i - \<lambda>\<^sub>j\<close> over the pairs with \<open>\<lambda>\<^sub>j < \<lambda>\<^sub>i\<close>, divided
  by \<open>\<Prod>\<^bsub>i<n\<^esub> i!\<close> (\<open>l = 2\<lambda>\<close>).\<close>
definition weyl_dimension_poly :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> real" where
  "weyl_dimension_poly I l =
     (\<Prod>i\<in>I. \<Prod>j\<in>{j\<in>I. l j < l i}. (real_of_int (l i) - real_of_int (l j)) / 2) / (\<Prod>i<card I. fact i)"

text \<open>Lean \<open>HCParam.kTypeNormSq l\<close>: the number \<open>c\<^sub>l = \<integral>\<^sub>K |m\<^sub>l(k)|\<^sup>2 dk\<close>.\<close>
definition k_type_norm_sq :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> real" where
  "k_type_norm_sq I \<epsilon> l = (\<integral>k. (cmod (weight_minors I l k))\<^sup>2 \<partial>haar_K I \<epsilon>)"

text \<open>Lean \<open>HCParam.HasGap l h\<close>: \<open>l = 2\<lambda>\<close> is a parameter of gap \<open>h\<close>: \<open>\<lambda>\<close> has distinct entries in
  \<open>(n-1)/2 + \<int>\<close>, and \<open>|\<lambda>\<^sub>i - \<lambda>\<^sub>j| \<ge> h\<close> whenever \<open>\<epsilon>\<^sub>i \<noteq> \<epsilon>\<^sub>j\<close>.\<close>
definition has_gap :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> real \<Rightarrow> bool" where
  "has_gap I \<epsilon> l h \<longleftrightarrow> inj_on l I \<and> (\<forall>i\<in>I. even (l i + int (card I) - 1)) \<and>
     (\<forall>i\<in>I. \<forall>j\<in>I. \<epsilon> i \<noteq> \<epsilon> j \<longrightarrow> 2 * h \<le> \<bar>real_of_int (l i - l j)\<bar>)"

text \<open>Lean \<open>HCParam.HasLargeGap l A\<close>: gap \<open>500 n\<^sup>3 + A\<close>.\<close>
definition has_large_gap :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> bool" where
  "has_large_gap I \<epsilon> l A \<longleftrightarrow> has_gap I \<epsilon> l (gap_threshold I A)"

text \<open>Lean \<open>HCParam.lowestKType l\<close>: the weight \<open>\<Lambda> = \<lambda> + \<rho> - 2\<rho>\<^sub>c\<close>, with \<open>\<rho>\<close>, \<open>\<rho>\<^sub>c\<close> the half sums of all
  and of the compact roots positive for \<open>\<lambda>\<close>.\<close>
definition lowest_k_type :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> 'i \<Rightarrow> int" where
  "lowest_k_type I \<epsilon> l i = param_add_rho I l i - two_rho I l (\<lambda>i j. \<epsilon> i = \<epsilon> j) i"

text \<open>Lean \<open>HCParam.flenstedJensen l g z\<close>: Flensted-Jensen's integral, normalised:
  \<open>c\<^sub>\<Lambda>\<inverse> \<integral>\<^sub>K m\<^sub>\<Lambda>(gk) conj(m\<^sub>\<Lambda>(k)) / m\<^bsub>-\<mu>\<^esub>(k\<^sup>* z k) dk\<close>, with \<open>\<mu> = \<lambda> + \<rho>\<close>, \<open>c\<^sub>\<Lambda> = \<integral>\<^sub>K |m\<^sub>\<Lambda>|\<^sup>2\<close>, \<open>l = 2\<lambda>\<close>.\<close>
definition flensted_jensen ::
  "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> complex" where
  "flensted_jensen I \<epsilon> l g z =
     (\<integral>k. weight_minors I (lowest_k_type I \<epsilon> l) (mat_mul I g k) *
            cnj (weight_minors I (lowest_k_type I \<epsilon> l) k) /
            weight_minors I (\<lambda>i. - param_add_rho I l i) (mat_mul I (mat_mul I (herm k) z) k)
        \<partial>haar_K I \<epsilon>) /
     of_real (k_type_norm_sq I \<epsilon> (lowest_k_type I \<epsilon> l))"

text \<open>Lean \<open>HCParam.dsCoeff l g\<close>: the function \<open>\<psi>\<^sub>\<lambda>\<close> on matrices: \<open>flensted_jensen\<close> at
  \<open>(a, a\<inverse> g)\<close>, with \<open>a\<close> the block diagonal part of \<open>g\<close> for the signs \<open>\<epsilon>\<close>.\<close>
definition ds_coeff :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> complex" where
  "ds_coeff I \<epsilon> l g =
     flensted_jensen I \<epsilon> l (block_diag_part I \<epsilon> g) (mat_mul I (mat_inv I (block_diag_part I \<epsilon> g)) g)"

section \<open>Degree and kernel\<close>

text \<open>Lean \<open>HCParam.formalDegree l\<close>: the degree \<open>deg\<^sub>\<lambda>\<close>, the inverse of the integral of \<open>|\<psi>\<^sub>\<lambda>|\<^sup>2\<close> over
  \<open>U(diag \<epsilon>)\<close>.\<close>
definition formal_degree :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> real" where
  "formal_degree I \<epsilon> l = inverse (\<integral>g. (cmod (ds_coeff I \<epsilon> l g))\<^sup>2 \<partial>haar_U I (sign_matrix I \<epsilon>))"

text \<open>Lean \<open>HCParam.dsKernel l g\<close>: \<open>e\<^sub>\<lambda>(g) = deg\<^sub>\<lambda>\<close> times the complex conjugate of \<open>\<psi>\<^sub>\<lambda>(g)\<close>.\<close>
definition ds_kernel :: "'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<Rightarrow> complex" where
  "ds_kernel I \<epsilon> l g = of_real (formal_degree I \<epsilon> l) * cnj (ds_coeff I \<epsilon> l g)"

section \<open>Groups given by a carrier set and a product\<close>

text \<open>Lean \<open>[Group S]\<close> for a group that is not a type here: the carrier \<open>S\<close> with the product
  \<open>mul\<close> is a group.\<close>
definition is_group_on :: "'s set \<Rightarrow> ('s \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> bool" where
  "is_group_on S mul \<longleftrightarrow>
     (\<forall>s\<in>S. \<forall>t\<in>S. mul s t \<in> S) \<and>
     (\<forall>s\<in>S. \<forall>t\<in>S. \<forall>u\<in>S. mul (mul s t) u = mul s (mul t u)) \<and>
     (\<exists>e\<in>S. (\<forall>s\<in>S. mul e s = s \<and> mul s e = s) \<and> (\<forall>s\<in>S. \<exists>t\<in>S. mul s t = e \<and> mul t s = e))"

text \<open>Lean \<open>j : S \<rightarrow>* USign \<epsilon> \<times> USign \<eta>\<close> (Mathlib \<open>MonoidHom\<close>): \<open>(S, mul)\<close> is a group and
  \<open>j = (j\<^sub>1, j\<^sub>2)\<close> is a homomorphism to the product of the groups of matrices on the index sets
  \<open>I\<close>, \<open>K\<close>.\<close>
definition u_sign_pair_hom ::
  "'s set \<Rightarrow> ('s \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> int) \<Rightarrow> 'k set \<Rightarrow> ('k \<Rightarrow> int) \<Rightarrow>
    ('s \<Rightarrow> ('i \<Rightarrow> 'i \<Rightarrow> complex) \<times> ('k \<Rightarrow> 'k \<Rightarrow> complex)) \<Rightarrow> bool" where
  "u_sign_pair_hom S mul I \<epsilon> K \<eta> j \<longleftrightarrow>
     is_group_on S mul \<and>
     (\<forall>s\<in>S. fst (j s) \<in> u_sign I \<epsilon> \<and> snd (j s) \<in> u_sign K \<eta>) \<and>
     (\<forall>s\<in>S. \<forall>t\<in>S. j (mul s t) = (mat_mul I (fst (j s)) (fst (j t)), mat_mul K (snd (j s)) (snd (j t))))"

text \<open>The index set of Lean \<open>X \<oplus> Fin M\<close>, for the index set \<open>X\<close>.\<close>
definition sum_fin :: "'x set \<Rightarrow> nat \<Rightarrow> ('x + nat) set" where
  "sum_fin X M = Inl ` X \<union> Inr ` {..<M}"

end
