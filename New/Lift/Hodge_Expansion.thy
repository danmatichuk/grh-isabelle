(*  Port of src/New/Lift/HodgeExpansion.lean (statements only).
    Invariants modulo a submodule, improved exponents, one step of depth, pairings of the modules
    W(C\<^sup>\<flat>) \<otimes> L and additivity of exponents. *)
theory Hodge_Expansion
  imports Exponent_Lattices
begin

text \<open>
  Lean \<open>instance : Module ℤ_[p] L.kisinLoc\<close> (the \<open>\<int>\<^sub>p\<close>-module structure of \<open>\<N>\<close> = \<open>kisin_loc\<close>,
  by restriction of scalars from \<open>S\<close>): here \<open>\<int>\<^sub>p\<close> acts on \<open>amb\<close> through \<open>\<bullet>\<close>; no separate
  statement.
\<close>

text \<open>
  Lean \<open>JumpLattice.locKisinPart Q\<close>. For an \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-submodule \<open>Q\<close> of \<open>W(C\<^sup>\<flat>) \<otimes> L\<close>, the
  \<open>\<int>\<^sub>p\<close>-submodule of \<open>\<N>\<close> = \<open>kisin_loc\<close> of the elements that lie in \<open>Q\<close>.
\<close>
definition loc_kisin_part :: "jump_lattice \<Rightarrow> amb set \<Rightarrow> amb set" where
  "loc_kisin_part L Q = kisin_loc L \<inter> Q"

text \<open>
  Lean \<open>JumpLattice.invariantsMod Q\<close>. The \<open>\<int>\<^sub>p\<close>-module of the \<open>x\<close> in \<open>W(C\<^sup>\<flat>) \<otimes> L\<close> that are
  invariant modulo \<open>Q\<close>: \<open>g x - x\<close> lies in \<open>Q\<close> for all \<open>g\<close> in \<open>\<Gamma>'\<close>.
\<close>
definition invariants_mod :: "jump_lattice \<Rightarrow> amb set \<Rightarrow> amb set" where
  "invariants_mod L Q = {x \<in> jl_ambient L. \<forall>g \<in> gal_monoid (jl_chart L). g \<bullet> x - x \<in> Q}"

text \<open>Lean \<open>JumpLattice.cost_le_of_isUnramified\<close>.\<close>
lemma cost_le_of_is_unramified:
  fixes k :: kummer_chart and n :: int
  assumes "is_unramified k" "int (kc_prime k) dvd n \<Longrightarrow> n = 0"
  shows "cost k a n \<le> 3 * a"
  sorry

text \<open>
  Lean \<open>JumpLattice.improvedExponent lo hi\<close>. The exponents \<open>hi(a, u)\<close> where \<open>lo(a, u) > 0\<close> and
  \<open>min(hi(a, u), 0)\<close> elsewhere; an element of \<open>\<N>\<close> with exponents \<open>lo\<close> and deep for \<open>hi\<close> has them.
\<close>
definition improved_exponent ::
  "(nat \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where
  "improved_exponent lo hi a u = min (hi a u) (if 0 < lo a u then hi a u else 0)"

text \<open>
  Lean \<open>JumpLattice.frobExponent l n c\<close>. The family of exponents \<open>c\<close> shifted by \<open>l\<close> levels: the
  value at \<open>(a, u)\<close> is \<open>n\<close> for \<open>a < l\<close> and \<open>c(a - l, u)\<close> for \<open>a \<ge> l\<close>. (Stated before its first use;
  in Lean it follows \<open>wittPairing_mem_saturateBy\<close>.)
\<close>
definition frob_exponent :: "nat \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where
  "frob_exponent l n c a u = (if a < l then n else c (a - l) u)"

text \<open>
  Lean \<open>JumpLattice.wittPairing b\<close>. For an \<open>O\<close>-bilinear map \<open>b: A \<times> L \<rightarrow> C\<close> of lattices, its
  \<open>W(C\<^sup>\<flat>)\<close>-bilinear extension \<open>(W(C\<^sup>\<flat>) \<otimes> A) \<times> (W(C\<^sup>\<flat>) \<otimes> L) \<rightarrow> W(C\<^sup>\<flat>) \<otimes> C\<close>, tensor products over
  \<open>\<int>\<^sub>p\<close>.
\<close>
abbreviation jl_witt_pairing :: "(lat_elt \<Rightarrow> lat_elt \<Rightarrow> lat_elt) \<Rightarrow> amb \<Rightarrow> amb \<Rightarrow> amb" where
  "jl_witt_pairing b \<equiv> witt_pair b"

text \<open>\<open>b\<close> is an \<open>O\<close>-bilinear map \<open>A \<times> L \<rightarrow> C\<close> of the underlying lattices (Lean
  \<open>b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier\<close>).\<close>
definition lat_bilinear ::
  "jump_lattice \<Rightarrow> jump_lattice \<Rightarrow> jump_lattice \<Rightarrow> (lat_elt \<Rightarrow> lat_elt \<Rightarrow> lat_elt) \<Rightarrow> bool" where
  "lat_bilinear A L C b \<longleftrightarrow>
     (\<forall>y \<in> gl_carrier (jl_gal A).
        linear_on (ring_carrier (fst (jl_coeffs L))) (gl_carrier (jl_gal L))
          (gl_carrier (jl_gal C)) (b y)) \<and>
     (\<forall>x \<in> gl_carrier (jl_gal L).
        linear_on (ring_carrier (fst (jl_coeffs L))) (gl_carrier (jl_gal A))
          (gl_carrier (jl_gal C)) (\<lambda>y. b y x))"

context jump_lat
begin

text \<open>
  Lean \<open>JumpLattice.mem_withExponents_of_deep\<close>. If \<open>x\<close> has exponents \<open>lo\<close> at the letter \<open>i\<close> and
  \<open>g x - x\<close> has exponents \<open>hi\<close> for all \<open>g\<close> in \<open>\<Gamma>'\<close>, then \<open>x\<close> has exponents \<open>hi(a, u)\<close> where
  \<open>lo(a, u) > 0\<close> and \<open>min(hi(a, u), 0)\<close> elsewhere.
\<close>
lemma mem_with_exponents_of_deep:
  assumes "i \<in> letters k" "x \<in> with_exponents L i lo"
    and "x \<in> invariants_mod L (with_exponents L i hi)"
  shows "x \<in> with_exponents L i (improved_exponent lo hi)"
  sorry

end

text \<open>Lean \<open>JumpLattice.galMonoid_smul_localFieldOf\<close>: \<open>\<Gamma>'\<close> fixes the local field cut out by
  \<open>j(\<Gamma>')\<close>, read in \<open>B\<^sub>d\<^sub>R\<close>.\<close>
lemma gal_monoid_smul_local_field_of:
  assumes "c \<in> local_field_bdr k" "g \<in> gal_monoid k"
  shows "g \<bullet> c = c"
  sorry

context jump_lat
begin

text \<open>
  Lean \<open>JumpLattice.exists_reaches_depth_succ\<close>. For all \<open>a\<close>, \<open>n\<close> there are \<open>t\<^sub>1, \<dots>, t\<^sub>m\<close> in \<open>\<Gamma>'\<close>
  and \<open>\<upsilon>\<close> in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> such that, for \<open>x\<close> in \<open>\<N>\<close> and forms \<open>\<mu>\<close>, if \<open>\<mu>(\<phi>\<^bsup>-a\<^esup> x)\<close> is in \<open>K'\<close> modulo
  \<open>t\<^sup>n\<close>, then \<open>\<mu> \<phi>\<^bsup>-a\<^esup>\<close> of \<open>p\<^sup>c x + \<upsilon> \<Sum>(t\<^sub>l - 1) x/(z \<tau>)\<close> is in \<open>K'\<close> modulo \<open>t\<^bsup>n+1\<^esup>\<close>,
  \<open>c = v\<^sub>p(n) + d + 3a\<close>.
\<close>
lemma exists_reaches_depth_succ:
  fixes a :: nat and n :: int
  shows "\<exists>m. \<exists>t :: nat \<Rightarrow> frob_elt. \<exists>\<upsilon> \<in> Ainf. (\<forall>l < m. t l \<in> gal_monoid k) \<and>
           (\<forall>x \<in> kisin_loc L. \<forall>\<mu> \<in> forms L.
              (\<exists>c \<in> local_field_bdr k. value_at L a \<mu> x - c \<in> hodge_fil p n) \<longrightarrow>
              (\<exists>c \<in> local_field_bdr k.
                 value_at L a \<mu>
                   ((of_nat (p ^ cost k a n) :: ainf) \<bullet> x +
                    (\<Sum>l < m. \<upsilon> \<bullet> inverse (zTau_unit k) \<bullet> (t l \<bullet> x - x))) - c
                 \<in> hodge_fil p (n + 1)))"
  sorry

text \<open>Lean \<open>JumpLattice.wittPairing_letterProj_left\<close>.\<close>
lemma witt_pairing_letter_proj_left:
  assumes "same_base L A" "same_base L C" "lat_bilinear A L C b"
    and "i \<in> letters k" "x \<in> amb" "y \<in> jl_ambient A"
  shows "jl_witt_pairing b (letter_proj A i y) x = letter_proj C i (jl_witt_pairing b y x)"
  sorry

text \<open>Lean \<open>JumpLattice.wittPairing_mem_saturateBy\<close>, for a submonoid \<open>T\<close> of \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> and
  \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-submodules \<open>s\<close>, \<open>t\<close>, \<open>Q\<close>.\<close>
lemma witt_pairing_mem_saturate_by:
  assumes "same_base L A" "same_base L C" "lat_bilinear A L C b"
    and "T \<subseteq> Ainf" "1 \<in> T" "\<And>u v. u \<in> T \<Longrightarrow> v \<in> T \<Longrightarrow> u * v \<in> T"
    and "submodule_on Ainf (jl_ambient A) s" "submodule_on Ainf amb t"
    and "submodule_on Ainf (jl_ambient C) Q"
    and "y \<in> saturate_by T (jl_ambient A) s" "x \<in> saturate_by T amb t"
    and "\<And>y x. y \<in> s \<Longrightarrow> x \<in> t \<Longrightarrow> jl_witt_pairing b y x \<in> Q"
  shows "jl_witt_pairing b y x \<in> saturate_by T (jl_ambient C) Q"
  sorry

text \<open>
  Lean \<open>JumpLattice.mem_hodgeFil_of_hodge_basis\<close>. For \<open>x\<close> in \<open>Frac(A\<^sub>i\<^sub>n\<^sub>f) \<otimes> L\<close>:
  \<open>\<mu>(x) \<in> t\<^sup>n B\<^sub>d\<^sub>R\<^sup>+\<close> provided \<open>D(\<mu>) \<nu>(x) \<in> t\<^sup>n B\<^sub>d\<^sub>R\<^sup>+\<close> for all \<open>\<kappa>\<close>, all \<open>\<nu>\<close> of type \<open>\<kappa>\<close> at \<open>i\<close>, and all
  \<open>\<Gamma>'\<close>-equivariant \<open>B\<^sub>d\<^sub>R\<close>-linear maps \<open>D\<close> on functionals with \<open>D(\<mu>') \<in> t\<^bsup>m+\<kappa>\<^esup> B\<^sub>d\<^sub>R\<^sup>+\<close> whenever
  \<open>\<mu>'(1 \<otimes> L) \<subseteq> t\<^sup>m B\<^sub>d\<^sub>R\<^sup>+\<close>.
\<close>
lemma mem_hodge_fil_of_hodge_basis:
  fixes n :: int and \<mu> :: "amb \<Rightarrow> bdr"
  assumes "i \<in> letters k" "\<mu> \<in> functionals L" "x \<in> frac_span L"
    and "\<And>\<kappa> \<nu> D. \<nu> \<in> forms_of_type L i \<kappa> \<Longrightarrow>
           (\<forall>\<mu>\<^sub>1 \<in> functionals L. \<forall>\<mu>\<^sub>2 \<in> functionals L. D (\<lambda>y. \<mu>\<^sub>1 y + \<mu>\<^sub>2 y) = D \<mu>\<^sub>1 + D \<mu>\<^sub>2) \<Longrightarrow>
           (\<forall>\<mu>\<^sub>1 \<in> functionals L. \<forall>c. D (\<lambda>y. c * \<mu>\<^sub>1 y) = c * D \<mu>\<^sub>1) \<Longrightarrow>
           (\<forall>\<mu>\<^sub>1 \<in> functionals L. \<forall>m.
              (\<forall>t \<in> gl_carrier (jl_gal L). \<mu>\<^sub>1 (amb_mk 1 t) \<in> hodge_fil p m) \<longrightarrow>
              D \<mu>\<^sub>1 \<in> hodge_fil p (m + \<kappa>)) \<Longrightarrow>
           (\<forall>\<mu>\<^sub>1 \<in> functionals L. \<forall>\<mu>\<^sub>2 \<in> functionals L. \<forall>g \<in> kc_Gamma' k.
              (\<forall>t \<in> gl_carrier (jl_gal L).
                 \<mu>\<^sub>2 (amb_mk 1 (gl_rho (jl_gal L) g t)) = to_gp (kc_group k) g \<bullet> \<mu>\<^sub>1 (amb_mk 1 t)) \<longrightarrow>
              D \<mu>\<^sub>2 = to_gp (kc_group k) g \<bullet> D \<mu>\<^sub>1) \<Longrightarrow>
           D \<mu> * \<nu> x \<in> hodge_fil p n"
  shows "\<mu> x \<in> hodge_fil p n"
  sorry

text \<open>Lean \<open>JumpLattice.valueAt_coordRetract_sub_mem_hodgeFil\<close>.\<close>
lemma value_at_coord_retract_sub_mem_hodge_fil:
  fixes n :: int
  assumes "\<mu> \<in> forms L" "y \<in> kisin_loc_ainf L" "v \<in> value_field k l"
    and "value_at L l \<mu> y - v \<in> hodge_fil p n"
  shows "value_at L l \<mu> (coord_retract y) - v \<in> hodge_fil p n"
  sorry

text \<open>Lean \<open>JumpLattice.coordRetract_mem_withExponents\<close>.\<close>
lemma coord_retract_mem_with_exponents:
  assumes "i \<in> letters k" "y \<in> kisin_loc_ainf L" "y \<in> with_exponents L i c"
  shows "coord_retract y \<in> with_exponents L i c"
  sorry

text \<open>Lean \<open>JumpLattice.phi_pow_mem_withExponents\<close>.\<close>
lemma phi_pow_mem_with_exponents:
  assumes "i \<in> letters k" "x \<in> with_exponents L (step_back k l i) c"
  shows "(\<phi> ^ l) \<bullet> x \<in> with_exponents L i (frob_exponent l 0 c)"
  sorry

text \<open>
  Lean \<open>JumpLattice.mem_withExponents_stdExponent_iff\<close>. An element \<open>x\<close> of \<open>W(C\<^sup>\<flat>) \<otimes> L\<close> lies in
  \<open>kisin_loc_ainf\<close> at the letter \<open>i\<close> with the standard exponents (0 at \<open>\<phi>\<^sup>a E\<close> for \<open>a < l\<close>, \<open>-u\<close>
  for \<open>a \<ge> l\<close>) if and only if \<open>x\<close> lies in \<open>frob_kisin_ainf l\<close> and in the part at \<open>i\<close>.
\<close>
lemma mem_with_exponents_std_exponent_iff:
  assumes "i \<in> letters k" "x \<in> amb"
  shows "x \<in> with_exponents L i (std_exponent l) \<longleftrightarrow>
         x \<in> frob_kisin_ainf L l \<and> x \<in> letter_part L i"
  sorry

text \<open>Lean \<open>JumpLattice.letterProj_mem_withExponents\<close>.\<close>
lemma letter_proj_mem_with_exponents:
  assumes "i \<in> letters k" "x \<in> frob_kisin_ainf L l"
  shows "letter_proj L i x \<in> with_exponents L i (std_exponent l)"
  sorry

text \<open>Lean \<open>JumpLattice.letterProj_mem_of_valueFieldPoints\<close>.\<close>
lemma letter_proj_mem_of_value_field_points:
  assumes "i \<in> letters k" "x \<in> value_field_points L (frob_kisin_ainf L l)"
  shows "letter_proj L i x \<in> loc_letter_part L l i"
  sorry

text \<open>
  Lean \<open>JumpLattice.wittPairing_mem_withExponents\<close>. Exponents add: for an equivariant
  \<open>O\<close>-bilinear \<open>b: A \<times> L \<rightarrow> C\<close>, if \<open>y\<close>, \<open>x\<close> have exponents \<open>c'\<close>, \<open>c\<close> at the letter \<open>i\<close> and
  \<open>c''\<^sub>a(v) \<le> c'\<^sub>a(u) + c\<^sub>a(u')\<close> for allowed jumps with \<open>u + u' \<le> v\<close>, then \<open>b(y, x)\<close> has exponents \<open>c''\<close>.
\<close>
lemma witt_pairing_mem_with_exponents:
  assumes "same_base L A" "same_base L C" "lat_bilinear A L C b" "i \<in> letters k"
    and "\<And>g y x. g \<in> gog_carrier (kc_group k) \<Longrightarrow> y \<in> gl_carrier (jl_gal A) \<Longrightarrow>
           x \<in> gl_carrier (jl_gal L) \<Longrightarrow>
           b (gl_rho (jl_gal A) g y) (gl_rho (jl_gal L) g x) = gl_rho (jl_gal C) g (b y x)"
    and "y \<in> with_exponents A i c'" "x \<in> with_exponents L i c"
    and "\<And>a u u' v. u \<in> jl_U A (step_back k a i) \<Longrightarrow> u' \<in> jl_U L (step_back k a i) \<Longrightarrow>
           v \<in> jl_U C (step_back k a i) \<Longrightarrow> u + u' \<le> v \<Longrightarrow> c'' a v \<le> c a u' + c' a u"
  shows "jl_witt_pairing b y x \<in> with_exponents C i c''"
  sorry

end

end
