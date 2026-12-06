(*  Port of New/Filling/EichlerFlag.lean (statements only).
    Link of two frames, Gram discriminant; basis of the marked unimodular lattice. Abstract systems
    of positive kernels: products, semicontinuity, floor-by-floor sieve bound. Eichler maps along a
    frame vector lie in the Bessel unipotent group; character value. *)
theory Eichler_Flag
  imports Filling_Prereqs
begin

text \<open>
  Lean \<open>latMiddleGram \<ss> N\<close>: the Gram matrix of \<open>X\<^sub>0 \<oplus> Ez\<close> in the basis \<open>x\<^sub>i\<close> (\<open>i \<noteq> k\<^sub>0\<close>), \<open>v\<close>, \<open>z\<close>,
  where \<open>v = x\<^bsub>k\<^sub>0\<^esub>/\<pi>\<bar> + z/N\<close> is isotropic (\<open>N = \<pi>\<pi>\<bar>\<close>), \<open>h(v, z) = -1\<close> and \<open>h(z, z) = -N\<close>.
\<close>
definition lat_middle_gram :: "shape \<Rightarrow> 'a::{zero,one,uminus} \<Rightarrow> 'a mat" where
  "lat_middle_gram \<ss> N =
     (let c = mat_of (sh_\<kappa> \<ss>) unit_index (\<lambda>i _. if i = sh_k\<^sub>0 \<ss> then - 1 else 0) in
      from_blocks (scale_at (sh_\<kappa> \<ss>) 0 (sh_k\<^sub>0 \<ss>)) c (mat_tr c)
        (mat_of unit_index unit_index (\<lambda>_ _. - N)))"

text \<open>
  Lean \<open>middleBaseChange \<ss> p\<close>, for a unit \<open>p\<close>: the matrix whose columns are the orthonormal
  vectors \<open>x\<^sub>i\<close> of \<open>X\<^sub>0\<close> in the basis \<open>x\<^sub>i\<close> (\<open>i \<noteq> k\<^sub>0\<close>), \<open>v\<close>, \<open>z\<close>, where \<open>v = x\<^bsub>k\<^sub>0\<^esub>/p\<bar> + z/(p p\<bar>)\<close>.
\<close>
definition middle_base_change :: "shape \<Rightarrow> 'a::star_ring \<Rightarrow> 'a mat" where
  "middle_base_change \<ss> p = from_rows (scale_at (sh_\<kappa> \<ss>) (star p) (sh_k\<^sub>0 \<ss>))
     (mat_of unit_index (sh_\<kappa> \<ss>) (\<lambda>_ j. if j = sh_k\<^sub>0 \<ss> then - unit_inv p else 0))"

text \<open>
  Lean \<open>besselLatticeBasis \<ss> p : GL \<ss>.BesselIndex R\<close>, for a unit \<open>p\<close>: the invertible matrix whose
  columns are the basis \<open>e\<^sub>a\<close>; \<open>x\<^sub>i\<close> (\<open>i \<noteq> k\<^sub>0\<close>), \<open>v\<close>, \<open>z\<close>; \<open>e\<^sup>*\<^sub>a\<close> in standard coordinates, where
  \<open>v = x\<^bsub>k\<^sub>0\<^esub>/p\<bar> + z/(p p\<bar>)\<close>. (Lean also records the inverse matrix, built from
  \<open>middleBaseChange\<close>.)
\<close>
definition bessel_lattice_basis :: "shape \<Rightarrow> 'a::star_ring \<Rightarrow> 'a mat" where
  "bessel_lattice_basis \<ss> p =
     (let F = fin_index (sh_\<rho> \<ss>); K = sh_\<kappa> \<ss>; M = middle_index \<ss> in
      from_blocks (mat_one F) (mat_zero F (sum_index M F)) (mat_zero (sum_index M F) F)
        (from_blocks
           (from_blocks (scale_at K (star (unit_inv p)) (sh_k\<^sub>0 \<ss>)) (mat_zero K unit_index)
              (mat_of unit_index K (\<lambda>_ j. if j = sh_k\<^sub>0 \<ss> then unit_inv (p * star p) else 0))
              (mat_one unit_index))
           (mat_zero M F) (mat_zero F M) (mat_one F)))"

text \<open>
  Lean \<open>frameDisc N Z\<close>: for \<open>Z\<close> of size \<open>\<rho> + 1\<close> with leading minors \<open>D\<^sub>l\<close>, the quantity
  \<open>|D\<^bsub>\<rho>+1\<^esub>|\<^sup>2 - N\<^sup>2 |D\<^sub>\<rho>|\<^sup>2\<close>, where \<open>|x|\<^sup>2\<close> means \<open>x x\<bar>\<close>.
\<close>
definition frame_disc :: "shape \<Rightarrow> 'a::star_ring \<Rightarrow> 'a mat \<Rightarrow> 'a" where
  "frame_disc \<ss> N Z = (let d = leading_minor Z (sh_\<rho> \<ss>) in
     mat_det Z * star (mat_det Z) - N ^ 2 * (d * star d))"

text \<open>Lean \<open>gram_besselLatticeBasis\<close>.\<close>
lemma gram_bessel_lattice_basis:
  fixes p N :: "'a::star_ring"
  assumes "is_unit' p" "p * star p = N"
  shows "mat_ct (bessel_lattice_basis \<ss> p) * split_gram \<ss> (middle_gram \<ss> N) * bessel_lattice_basis \<ss> p
    = split_gram \<ss> (lat_middle_gram \<ss> N)"
  sorry

text \<open>
  Lean \<open>framePair \<gamma>\<close>: for \<open>\<gamma>\<close> in the unitary group, the matrix \<open>(f | \<gamma>f)\<close> of the frame \<open>f\<close> and its
  image, side by side.
\<close>
definition frame_pair :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat" where
  "frame_pair \<ss> \<gamma> = from_cols (frame_image \<ss> (mat_one (bessel_index \<ss>))) (frame_image \<ss> \<gamma>)"

text \<open>Lean \<open>isotropicFramePair \<gamma>\<close>: the matrix with columns \<open>e\<^sub>1, \<dots>, e\<^sub>\<rho>, \<gamma>e\<^sub>1, \<dots>, \<gamma>e\<^sub>\<rho>\<close>.\<close>
definition isotropic_frame_pair :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat" where
  "isotropic_frame_pair \<ss> \<gamma> = submatrix (bessel_index \<ss>)
     (sum_index (fin_index (sh_\<rho> \<ss>)) (fin_index (sh_\<rho> \<ss>))) (frame_pair \<ss> \<gamma>) id id"

text \<open>
  Lean \<open>linkMatrix \<gamma>\<close>: for \<open>\<gamma>\<close> in the unitary group of the whole space, the matrix of the map
  sending \<open>t\<close> to the pair of middle blocks (coordinates on \<open>V\<^sub>\<rho>\<close>) of \<open>t\<close> and of \<open>\<gamma>\<inverse>t\<close>.
\<close>
definition link_matrix :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat" where
  "link_matrix \<ss> \<gamma> = (let m = (\<lambda>x. submatrix (middle_index \<ss>) (bessel_index \<ss>) x (\<lambda>i. IInr (IInl i)) id)
     in from_rows (m (mat_one (bessel_index \<ss>))) (m (mat_inv \<gamma>)))"

text \<open>
  Lean \<open>link \<gamma>\<close> (for \<open>\<gamma> : T.G\<close>): the module of pairs (class of \<open>y\<close>, class of \<open>\<gamma>\<inverse>y\<close>) in
  \<open>(X\<^sup>\<bottom>/X)\<^sup>2\<close>, for \<open>y\<close> orthogonal to \<open>X\<close> and \<open>\<gamma>X\<close>, where \<open>X\<close> is spanned by \<open>e\<^sub>1, \<dots>, e\<^sub>\<rho>\<close>: the image
  under \<open>linkMatrix \<gamma>\<close> of the kernel of \<open>(isotropicFramePair \<gamma>)\<^sup>H J\<close>. Vectors are functions on
  \<open>index\<close>, here restricted to the index set \<open>middle \<oplus> middle\<close>.
\<close>
definition link :: "shape \<Rightarrow> 'a::{zero,one} mat \<Rightarrow> 'a mat \<Rightarrow> (index \<Rightarrow> 'a) set" where
  "link \<ss> T \<gamma> = (\<lambda>y. restrict (link_matrix \<ss> \<gamma> *\<^sub>v y) (sum_index (middle_index \<ss>) (middle_index \<ss>))) `
     {y. \<forall>i\<in>sum_index (fin_index (sh_\<rho> \<ss>)) (fin_index (sh_\<rho> \<ss>)).
           ((mat_ct (isotropic_frame_pair \<ss> \<gamma>) * split_gram \<ss> T) *\<^sub>v y) i = 0}"

text \<open>Lean \<open>dampedPower k r\<close>: the real number \<open>\<ell>\<^sub>k(r) = r\<^sup>k min(1, r)\<^sup>6\<close>.\<close>
definition damped_power :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "damped_power k r = r ^ k * min 1 r ^ 6"

text \<open>
  Lean \<open>headWeight K i p\<close> (\<open>p : \<nat> \<rightarrow> \<complex>\<^sup>\<times>\<close>): the product over \<open>l < i\<close> of \<open>dampedPower K\<close> at
  \<open>|p\<^sub>0 p\<^sub>1 \<cdots> p\<^sub>l|\<inverse>\<close>.
\<close>
definition head_weight :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> real" where
  "head_weight K i p = (\<Prod>l<i. damped_power K (inverse (norm (\<Prod>a<l + 1. p a))))"

text \<open>The sequences with values in a set (Lean \<open>\<nat> \<rightarrow> U\<close>, for \<open>U\<close> a subset of a type here).\<close>
abbreviation seqs :: "'u set \<Rightarrow> (nat \<Rightarrow> 'u) set" where "seqs US \<equiv> UNIV \<rightarrow> US"

text \<open>
  Lean structure \<open>SieveSystem u \<iota> n J \<psi> En \<Lambda> \<beta>\<close>: a system of forms \<open>J\<^sub>i(p, q)\<close>, \<open>i \<le> n + 1\<close>, over a
  measured ring \<open>C\<close>: \<open>J\<^sub>i\<close> integrates \<open>J\<^bsub>i+1\<^esub>\<close> over a common entry; \<open>J\<^bsub>n+1\<^esub>\<close> is continuous, positive on
  equal entries \<open>n\<close>; \<open>|J\<^sub>0| \<le> En\<close>; \<open>\<beta>\<Lambda>\<Lambda>\<close> bounds unit frequencies and unequal entries.

  Here the ring \<open>C\<close> is given by its operations \<open>R\<close> and its measure \<open>\<mu>\<close> (Lean: \<open>volume\<close>), and the
  space \<open>U\<close> is a subset \<open>US\<close> of a topological space (Lean: a type, for instance \<open>\<complex>\<^sup>\<times>\<close>). The finite
  index type \<open>\<kappa>\<close> of the field \<open>posSemidef\<close> is \<open>{..<m}\<close>.
\<close>
definition sieve_system ::
  "'c ring_ops \<Rightarrow> 'c measure \<Rightarrow> 'u::topological_space set \<Rightarrow> ('c \<Rightarrow> 'u) \<Rightarrow> ('u \<Rightarrow> 'c) \<Rightarrow> nat \<Rightarrow>
   (nat \<Rightarrow> (nat \<Rightarrow> 'u) \<Rightarrow> (nat \<Rightarrow> 'u) \<Rightarrow> complex) \<Rightarrow> ('c \<Rightarrow> complex) \<Rightarrow> real \<Rightarrow>
   (nat \<Rightarrow> (nat \<Rightarrow> 'u) \<Rightarrow> real) \<Rightarrow> ('c \<Rightarrow> real) \<Rightarrow> bool" where
  "sieve_system R \<mu> US u \<iota> n J \<psi> En \<Lambda> \<beta> \<longleftrightarrow>
     \<psi> (r_zero R) = 1 \<and>
     (\<forall>i. \<forall>p\<in>seqs US. \<forall>q\<in>seqs US. \<forall>\<xi>\<in>r_carrier R. i \<le> n \<longrightarrow>
        (let f = (\<lambda>c. \<psi> (r_mul R \<xi> c) * J (i + 1) (p(i := u c)) (q(i := u c))) in
         integrable \<mu> f \<and> (\<xi> = r_zero R \<longrightarrow> (LINT c|\<mu>. f c) = J i p q) \<and>
         (r_unit R \<xi> \<longrightarrow> norm (LINT c|\<mu>. f c) \<le> \<beta> \<xi> * (\<Lambda> i p * \<Lambda> i q)))) \<and>
     (\<forall>m a t. (\<forall>i<m. a i \<in> seqs US \<and> a i n = t) \<longrightarrow> pos_semidef m (\<lambda>i j. J (n + 1) (a i) (a j))) \<and>
     continuous_on (seqs US \<times> seqs US) (\<lambda>(p, q). J (n + 1) p q) \<and>
     (\<forall>p\<in>seqs US. \<forall>q\<in>seqs US. norm (J 0 p q) \<le> En) \<and>
     (\<forall>i. \<forall>p\<in>seqs US. \<forall>q\<in>seqs US. i < n \<longrightarrow>
        (let \<xi> = r_sub R (\<iota> (p i)) (\<iota> (q i)) in
         r_unit R \<xi> \<longrightarrow> norm (J (i + 1) p q) \<le> \<beta> \<xi> * (\<Lambda> (i + 1) p * \<Lambda> (i + 1) q)))"

text \<open>
  Lean \<open>SieveSystem.pi\<close>: finitely many systems on \<open>\<complex>\<close> for \<open>unitOrOne\<close> and \<open>wave\<close>, sharing \<open>\<iota>'\<close> and
  the head bounds \<open>\<Lambda>'\<close>, and a system on \<open>C\<close> of the same length give a system on \<open>\<complex>\<^sup>\<tau> \<times> C\<close>: forms,
  characters and bounds are multiplied, \<open>u\<close> and \<open>\<iota>\<close> taken factorwise. The finite type \<open>\<tau>\<close> is the
  finite set \<open>T\<close>; \<open>\<complex>\<^sup>\<times>\<close> is the set of nonzero complex numbers.
\<close>
lemma sieve_system_pi:
  fixes T :: "'t set" and J' :: "'t \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> complex"
  assumes "finite T"
    and "sieve_system R \<mu> US u \<iota> n J \<psi> En \<Lambda> \<beta>"
    and "s_finite_measure' \<mu>"
    and "\<And>v. v \<in> T \<Longrightarrow>
      sieve_system class_ring lborel {z. z \<noteq> 0} unit_or_one \<iota>' n (J' v) wave (En' v) \<Lambda>' (\<gamma> v)"
  shows "sieve_system (pi_prod_ring T R) (Pi\<^sub>M T (\<lambda>_. lborel) \<Otimes>\<^sub>M \<mu>)
      ((T \<rightarrow>\<^sub>E {z. z \<noteq> 0}) \<times> US)
      (\<lambda>x. (\<lambda>v\<in>T. unit_or_one (fst x v), u (snd x)))
      (\<lambda>x. (\<lambda>v\<in>T. \<iota>' (fst x v), \<iota> (snd x)))
      n
      (\<lambda>i p q. (\<Prod>v\<in>T. J' v i (\<lambda>l. fst (p l) v) (\<lambda>l. fst (q l) v)) * J i (snd \<circ> p) (snd \<circ> q))
      (\<lambda>x. (\<Prod>v\<in>T. wave (fst x v)) * \<psi> (snd x))
      ((\<Prod>v\<in>T. En' v) * En)
      (\<lambda>i p. (\<Prod>v\<in>T. \<Lambda>' i (\<lambda>l. fst (p l) v)) * \<Lambda> i (snd \<circ> p))
      (\<lambda>x. (\<Prod>v\<in>T. \<gamma> v (fst x v)) * \<beta> (snd x))"
  sorry

text \<open>
  Lean \<open>SieveSystem.step_sum\<close>: for \<open>i \<le> n\<close> and a finite family \<open>a\<^sub>p\<close>,
  \<open>F(c) = \<Sum>\<^bsub>p,q\<^esub> J\<^bsub>i+1\<^esub>((a\<^sub>p, c), (a\<^sub>q, c))\<close> is integrable, \<open>\<integral>F = \<Sum> J\<^sub>i(a\<^sub>p, a\<^sub>q)\<close>, and
  \<open>|\<integral>\<psi>(\<xi>c)F(c) dc| \<le> \<beta>(\<xi>)(\<Sum>\<^sub>p \<Lambda>\<^sub>i(a\<^sub>p))\<^sup>2\<close> for units \<open>\<xi>\<close>.
\<close>
lemma sieve_system_step_sum:
  fixes T :: "'t set" and a :: "'t \<Rightarrow> nat \<Rightarrow> 'u::topological_space"
  assumes "sieve_system R \<mu> US u \<iota> n J \<psi> En \<Lambda> \<beta>" "i \<le> n" "finite T" "\<And>p. p \<in> T \<Longrightarrow> a p \<in> seqs US"
  defines "F \<equiv> \<lambda>c. \<Sum>p\<in>T. \<Sum>q\<in>T. J (i + 1) ((a p)(i := u c)) ((a q)(i := u c))"
  shows "integrable \<mu> F"
    and "(LINT c|\<mu>. F c) = (\<Sum>p\<in>T. \<Sum>q\<in>T. J i (a p) (a q))"
    and "\<And>\<xi>. r_unit R \<xi> \<Longrightarrow>
      norm (LINT c|\<mu>. \<psi> (r_mul R \<xi> c) * F c) \<le> \<beta> \<xi> * (\<Sum>p\<in>T. \<Lambda> i (a p)) ^ 2"
  sorry

text \<open>
  Lean \<open>SieveSystem.nonneg_and_lowerSemicontinuous\<close>: if finitely many sequences \<open>b\<^sub>p(x)\<close> share
  their entry \<open>i \<le> n\<close> at each \<open>x\<close>, then \<open>F(x) = \<Sum>\<^bsub>p,q\<^esub> J\<^bsub>i+1\<^esub>(b\<^sub>p(x), b\<^sub>q(x))\<close> is real and nonnegative,
  and lower semicontinuous wherever all \<open>b\<^sub>p\<close> are continuous. (Lean: \<open>C\<close> a first countable
  topological space; here the carrier of \<open>R\<close> in such a space.)
\<close>
lemma sieve_system_nonneg_and_lower_semicontinuous:
  fixes T :: "'t set" and b :: "'c::first_countable_topology \<Rightarrow> 't \<Rightarrow> nat \<Rightarrow> 'u::topological_space"
  assumes "sieve_system R \<mu> US u \<iota> n J \<psi> En \<Lambda> \<beta>" "i \<le> n" "finite T"
    and "\<And>x p. x \<in> r_carrier R \<Longrightarrow> p \<in> T \<Longrightarrow> b x p \<in> seqs US \<and> b x p i = c x"
  defines "F \<equiv> \<lambda>x. \<Sum>p\<in>T. \<Sum>q\<in>T. J (i + 1) (b x p) (b x q)"
  shows "\<And>x. x \<in> r_carrier R \<Longrightarrow> Im (F x) = 0 \<and> 0 \<le> Re (F x)"
    and "\<And>x. x \<in> r_carrier R \<Longrightarrow> (\<And>p. p \<in> T \<Longrightarrow> ((\<lambda>y. b y p) \<longlongrightarrow> b x p) (at x within r_carrier R)) \<Longrightarrow>
      lsc_at_within (\<lambda>y. ennreal (Re (F y))) x (r_carrier R)"
  sorry

text \<open>
  Lean \<open>finHeadWeight K i p\<close> (over a \<open>SemilocalField A\<close>, \<open>p : \<nat> \<rightarrow> A\<^sup>\<times>\<close>): the product over \<open>l < i\<close> of
  \<open>[R : D\<^sub>l R]\<^bsup>K/2\<^esup>\<close>, \<open>D\<^sub>l = p\<^sub>0 \<cdots> p\<^sub>l\<close>, which is taken to be 0 as soon as some \<open>D\<^sub>l\<close> is not in \<open>O\<close>.
\<close>
definition fin_head_weight :: "'f semilocal \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> real" where
  "fin_head_weight A K i p = (\<Prod>l<i. let D = r_prod (sl_ring A) p (l + 1) in
     if D \<in> sl_O A then sqrt (gen_index A D) ^ K else 0)"

text \<open>Subrings of a ring of class \<open>comm_ring_1\<close> (Mathlib \<open>Subring\<close>, as sets).\<close>
definition is_subring :: "'a::comm_ring_1 set \<Rightarrow> bool" where
  "is_subring S \<longleftrightarrow> 0 \<in> S \<and> 1 \<in> S \<and> (\<forall>x\<in>S. \<forall>y\<in>S. x + y \<in> S \<and> x * y \<in> S \<and> - x \<in> S)"

text \<open>Lean \<open>isUnimodular_latMiddleGram\<close>.\<close>
lemma is_unimodular_lat_middle_gram:
  fixes N :: "'a::star_ring"
  assumes "is_subring S" "N \<in> S" "star N = N"
  shows "is_unimodular (middle_index \<ss>) S (lat_middle_gram \<ss> N)"
  sorry

text \<open>Lean \<open>frameImage_one_mulVec\<close> (\<open>i' : Fin (\<rho> + 1) \<rightarrow> A\<close>).\<close>
lemma frame_image_one_mulvec:
  fixes i' :: "index \<Rightarrow> 'a::comm_ring_1"
  assumes "x \<in> bessel_index \<ss>"
  shows "(frame_image \<ss> (mat_one (bessel_index \<ss>)) *\<^sub>v i') x =
    sum_elim i' (sum_elim (sum_elim (\<lambda>_. 0) (\<lambda>_. i' (IFin (sh_\<rho> \<ss>)))) (\<lambda>_. 0)) x"
  sorry

text \<open>Lean \<open>frameImage_mulVec\<close>.\<close>
lemma frame_image_mulvec:
  fixes \<gamma> :: "'a::comm_ring_1 mat"
  assumes "mat_rows \<gamma> = bessel_index \<ss>" "mat_cols \<gamma> = bessel_index \<ss>" "i \<in> bessel_index \<ss>"
  shows "(frame_image \<ss> \<gamma> *\<^sub>v x) i = (\<gamma> *\<^sub>v frame_image \<ss> (mat_one (bessel_index \<ss>)) *\<^sub>v x) i"
  sorry

text \<open>Lean \<open>exists_star_vecMul_eq\<close>.\<close>
lemma exists_star_vecmul_eq:
  fixes J :: "'a::star_ring mat"
  assumes "is_herm_unit (bessel_index \<ss>) J"
  shows "\<exists>v. \<forall>i\<in>bessel_index \<ss>. mat_vecmul (star \<circ> v) J i = l i"
  sorry

text \<open>
  Lean \<open>exists_mem_besselU_eq_eichlerMap\<close>: let \<open>x = r \<Sum>\<^sub>b j\<^sub>b f\<^sub>b\<close> with \<open>j\<^sub>b = 0\<close> for \<open>b \<ge> a\<close>, and
  \<open>m = h(v, \<cdot>)\<close> vanish at \<open>f\<^sub>b\<close> for \<open>b < a\<close>. The Eichler map
  \<open>1 + x h(v, \<cdot>) - (v + \<tau>h(v,v)x) h(x, \<cdot>)\<close> is an element \<open>u\<close> of \<open>\<UU>\<close> with
  \<open>\<sigma>(u) = r \<Sum>\<^sub>b j\<^sub>b m(f\<^bsub>b+1\<^esub>)\<close>; \<open>f\<close> is the frame, \<open>\<sigma>\<close> = \<open>simple_root_sum\<close>, \<open>\<tau>\<close> has trace 1 (Lean class
  \<open>TraceOne A\<close> with its element \<open>TraceOne.\<tau>\<close>).
\<close>
lemma exists_mem_bessel_U_eq_eichler_map:
  fixes T :: "'a::star_ring mat" and j v m :: "index \<Rightarrow> 'a" and a :: nat
  assumes "is_form \<ss> T" "is_herm_unit (bessel_index \<ss>) (split_gram \<ss> T)"
    and "\<tau> + star \<tau> = 1"
    and "a \<le> sh_\<rho> \<ss>"
    and "\<And>i. i \<in> bessel_index \<ss> \<Longrightarrow> mat_vecmul (star \<circ> v) (split_gram \<ss> T) i = m i"
    and "\<And>b. a \<le> b \<Longrightarrow> b \<le> sh_\<rho> \<ss> \<Longrightarrow> j (IFin b) = 0"
    and "\<And>b. b < a \<Longrightarrow> m (bessel_frame \<ss> b) = 0"
  shows "\<exists>u\<in>bessel_U \<ss> T.
    simple_root_sum \<ss> u =
      r * (\<Sum>b\<le>sh_\<rho> \<ss>. m (bessel_frame \<ss> b) * (if b = 0 then 0 else j (IFin (b - 1)))) \<and>
    u = eichler_map (bessel_index \<ss>) (split_gram \<ss> T)
          (\<lambda>i. r * (frame_image \<ss> (mat_one (bessel_index \<ss>)) *\<^sub>v j) i) v
          (\<tau> * dotp (bessel_index \<ss>) (star \<circ> v) (split_gram \<ss> T *\<^sub>v v))"
  sorry

end
