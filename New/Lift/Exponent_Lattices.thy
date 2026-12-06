(*  Port of src/New/Lift/ExponentLattices.lean (statements only).
    Depth steps at the primes \<phi>\<^sup>a(E); the modules of elements of A_inf\<cdot>\<N> with prescribed
    exponents at a letter; the coordinate retraction A_inf\<cdot>\<N> \<rightarrow> \<N>. *)
theory Exponent_Lattices
  imports Lift_Prereqs
begin

text \<open>
  Lean \<open>Lift.KummerChart.cost a n\<close>. The cost of the step \<open>n\<close> at \<open>p\<^sub>a = \<phi>\<^sup>a(E)\<close>: the number
  \<open>v\<^sub>p(n) + d + 3a\<close>, with \<open>v\<^sub>p(0) = 0\<close> and \<open>d\<close> = \<open>different_exp\<close>.
\<close>
definition cost :: "kummer_chart \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat" where
  "cost k a n = padic_val_int (kc_prime k) n + (different_exp k + 3 * a)"

text \<open>
  Lean \<open>Lift.KummerChart.exists_depth_step\<close>. For \<open>n \<noteq> 0\<close> there are \<open>g\<close> in \<open>\<Gamma>'\<close>, a unit \<open>\<omega>\<close> and
  \<open>\<upsilon>\<close>, \<open>X\<close> in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> with \<open>g p\<^sub>a = \<omega> p\<^sub>a\<close>, \<open>p\<^sub>a \<bar> g s - s\<close> for all \<open>s\<close> in \<open>S\<close>, \<open>z \<tau> X = \<omega>\<^sup>n - 1\<close>, and
  \<open>\<upsilon> X \<equiv> p^cost(a,n)\<close> modulo \<open>p\<^sub>a = \<phi>\<^sup>a E\<close>. The unit \<open>\<omega>\<close> is given with its inverse \<open>\<omega>'\<close>; the
  power \<open>\<omega>\<^sup>n\<close> has an integer exponent.
\<close>
lemma exists_depth_step:
  fixes k :: kummer_chart and a :: nat and n :: int
  defines "p \<equiv> kc_prime k"
  assumes "n \<noteq> 0"
  shows "\<exists>g \<in> gal_monoid k. \<exists>\<omega> \<in> ainf_ring p. \<exists>\<omega>' \<in> ainf_ring p. \<exists>\<upsilon> \<in> ainf_ring p. \<exists>X \<in> ainf_ring p.
           \<omega> * \<omega>' = 1 \<and> g \<bullet> frobE k a = \<omega> * frobE k a \<and>
           (\<forall>s \<in> kc_S k. ainf_dvd p (frobE k a) (g \<bullet> s - s)) \<and>
           ainf_dvd p (frobE k a) (\<upsilon> * X - of_nat p ^ cost k a n) \<and>
           zTau k * X = (if 0 \<le> n then \<omega> ^ nat n else \<omega>' ^ nat (- n)) - 1"
  sorry

text \<open>
  Lean \<open>Lift.KummerChart.exists_depth_step_zero\<close>. There are \<open>p^(d+3a)\<close> elements \<open>t\<^sub>l\<close> of \<open>\<Gamma>'\<close>,
  \<open>d\<close> = \<open>different_exp\<close>, such that \<open>\<phi>\<^sup>a(E)\<close> divides \<open>g(\<Sum> t\<^sub>l s) - \<Sum> t\<^sub>l s\<close> in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> for all \<open>g\<close> in
  \<open>\<Gamma>'\<close> and \<open>s\<close> in \<open>S\<close>.
\<close>
lemma exists_depth_step_zero:
  fixes k :: kummer_chart and a :: nat
  defines "p \<equiv> kc_prime k"
  shows "\<exists>t :: nat \<Rightarrow> frob_elt. (\<forall>l < p ^ cost k a 0. t l \<in> gal_monoid k) \<and>
           (\<forall>g \<in> gal_monoid k. \<forall>s \<in> kc_S k.
              ainf_dvd p (frobE k a)
                (g \<bullet> (\<Sum>l < p ^ cost k a 0. t l \<bullet> s) - (\<Sum>l < p ^ cost k a 0. t l \<bullet> s)))"
  sorry

text \<open>
  Lean \<open>Lift.KummerChart.JumpLattice.withExponents i c\<close>. The \<open>x\<close> in \<open>kisin_loc_ainf\<close>
  (\<open>A\<^sub>i\<^sub>n\<^sub>f\<cdot>\<N>\<close>, \<open>\<N>\<close> = \<open>kisin_loc\<close>) at the letter \<open>i\<close> with exponents \<open>c\<close>:
  \<open>\<mu>(\<phi>\<^bsup>-a\<^esup> x) \<in> t\<^bsup>c(a,u)\<^esup> B\<^sub>d\<^sub>R\<^sup>+\<close> for all \<open>a\<close> and all forms \<open>\<mu>\<close> of type \<open>u \<in> U\<close> at \<open>\<sigma>\<^bsup>-a\<^esup> i\<close>, the letter \<open>a\<close>
  steps before \<open>i\<close> (\<open>step_back\<close>).
\<close>
definition with_exponents :: "jump_lattice \<Rightarrow> letter \<Rightarrow> (nat \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> amb set" where
  "with_exponents L i c =
     kisin_loc_ainf L \<inter> letter_part L i \<inter>
     {x \<in> jl_ambient L. \<forall>a. \<forall>u \<in> jl_U L (step_back (jl_chart L) a i).
        \<forall>\<mu> \<in> forms_of_type L (step_back (jl_chart L) a i) u.
          value_at L a \<mu> x \<in> hodge_fil (kc_prime (jl_chart L)) (c a u)}"

text \<open>
  Lean \<open>Lift.KummerChart.JumpLattice.locLetterPart l i\<close>. The \<open>S\<close>-module of \<open>x\<close> in \<open>kisin_loc\<close> at
  the letter \<open>i\<close> with the standard exponents of level \<open>l\<close>: 0 at \<open>\<phi>\<^sup>a E\<close> for \<open>a < l\<close>, \<open>-u\<close> for
  \<open>a \<ge> l\<close>.
\<close>
definition loc_letter_part :: "jump_lattice \<Rightarrow> nat \<Rightarrow> letter \<Rightarrow> amb set" where
  "loc_letter_part L l i = kisin_loc L \<inter> with_exponents L i (std_exponent l)"

context jump_lat
begin

text \<open>Lean \<open>JumpLattice.valueAt_zero\<close>.\<close>
lemma value_at_zero:
  assumes "\<mu> \<in> functionals L" "x \<in> amb"
  shows "value_at L 0 \<mu> x = \<mu> x"
  sorry

text \<open>Lean \<open>JumpLattice.frobE_smul_mem_kisinLocAinf_iff\<close>.\<close>
lemma frobE_smul_mem_kisin_loc_ainf_iff:
  assumes "x \<in> amb"
  shows "frobE k a \<bullet> x \<in> kisin_loc_ainf L \<longleftrightarrow> x \<in> kisin_loc_ainf L"
  sorry

text \<open>Lean \<open>JumpLattice.frobEUnit_zpow_smul_mem_kisinLoc\<close> (integer power of the unit
  \<open>\<phi>\<^sup>a(E)\<close> of \<open>W(C\<^sup>\<flat>)\<close>).\<close>
lemma frobE_unit_zpow_smul_mem_kisin_loc:
  fixes n :: int
  assumes "x \<in> amb"
  shows "(frobE_unit k a powi n) \<bullet> x \<in> kisin_loc L \<longleftrightarrow> x \<in> kisin_loc L"
  sorry

text \<open>Lean \<open>JumpLattice.Hom.wittMap_mem_kisinLocAinf\<close>.\<close>
lemma hom_witt_map_mem_kisin_loc_ainf:
  assumes "same_base L L'" "jl_hom L L' F" "x \<in> kisin_loc_ainf L"
  shows "witt_map F x \<in> kisin_loc_ainf L'"
  sorry

text \<open>Lean \<open>JumpLattice.Hom.wittMap_mem_kisinLoc\<close>.\<close>
lemma hom_witt_map_mem_kisin_loc:
  assumes "same_base L L'" "jl_hom L L' F" "x \<in> kisin_loc L"
  shows "witt_map F x \<in> kisin_loc L'"
  sorry

text \<open>Lean \<open>JumpLattice.gal_smul_mem_kisinLocAinf\<close>.\<close>
lemma gal_smul_mem_kisin_loc_ainf:
  assumes "g \<in> gal_monoid k" "x \<in> kisin_loc_ainf L"
  shows "g \<bullet> x \<in> kisin_loc_ainf L"
  sorry

text \<open>Lean \<open>JumpLattice.mem_withExponents_of_mem_hodgeFil\<close>.\<close>
lemma mem_with_exponents_of_mem_hodge_fil:
  assumes "i \<in> letters k" "x \<in> with_exponents L i c"
    and "\<And>a u \<mu>. u \<in> jl_U L (step_back k a i) \<Longrightarrow> c a u < c' a u \<Longrightarrow>
           \<mu> \<in> forms_of_type L (step_back k a i) u \<Longrightarrow> value_at L a \<mu> x \<in> hodge_fil p (c' a u)"
  shows "x \<in> with_exponents L i c'"
  sorry

text \<open>Lean \<open>JumpLattice.mem_withExponents_of_le\<close>.\<close>
lemma mem_with_exponents_of_le:
  assumes "i \<in> letters k" "x \<in> with_exponents L i c"
    and "\<And>a u. u \<in> jl_U L (step_back k a i) \<Longrightarrow> c' a u \<le> c a u"
  shows "x \<in> with_exponents L i c'"
  sorry

text \<open>Lean \<open>JumpLattice.valueAt_mem_hodgeFil_of_mem_ainfLattice\<close>.\<close>
lemma value_at_mem_hodge_fil_of_mem_ainf_lattice:
  assumes "i \<in> letters k" "\<mu> \<in> forms_of_type L (step_back k a i) u"
    and "x \<in> ainf_lattice L" "x \<in> letter_part L i"
  shows "value_at L a \<mu> x \<in> hodge_fil p (- u)"
  sorry

text \<open>
  Lean \<open>JumpLattice.Hom.map_mem_withExponents\<close>. Let \<open>F: L \<rightarrow> L'\<close> be an equivariant map of lattice
  data, the jump set of \<open>L'\<close> lying in that of \<open>L\<close> at every letter. Then \<open>F\<close> sends elements with
  exponents \<open>c\<close> at the letter \<open>i\<close> to elements with exponents \<open>c\<close> at \<open>i\<close>.
\<close>
lemma hom_map_mem_with_exponents:
  assumes "same_base L L'" "jl_hom L L' F" "i \<in> letters k"
    and "\<And>j. j \<in> letters k \<Longrightarrow> jl_U L' j \<subseteq> jl_U L j"
    and "x \<in> with_exponents L i c"
  shows "witt_map F x \<in> with_exponents L' i c"
  sorry

text \<open>
  Lean \<open>JumpLattice.mem_withExponents_of_smul\<close>. Saturation: let \<open>r\<close> in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> be prime to
  \<open>\<phi>\<^sup>a E\<close> for all \<open>a\<close>, and let \<open>x\<close> lie in \<open>kisin_loc_ainf\<close>. If \<open>r x\<close> has exponents \<open>c\<close> at the
  letter \<open>i\<close>, then so does \<open>x\<close>.
\<close>
lemma mem_with_exponents_of_smul:
  assumes "i \<in> letters k" "r \<in> Ainf" "\<And>a. \<not> ainf_dvd p (frobE k a) r"
    and "x \<in> kisin_loc_ainf L" "r \<bullet> x \<in> with_exponents L i c"
  shows "x \<in> with_exponents L i c"
  sorry

text \<open>
  Lean \<open>JumpLattice.frobEUnit_zpow_mem_withExponents\<close>. If \<open>x\<close> has exponents \<open>c\<close> at the letter
  \<open>i\<close>, then \<open>(\<phi>\<^sup>b E)\<^sup>m \<cdot> x\<close>, \<open>m\<close> an integer, has any exponents \<open>c'\<close> with
  \<open>c'(a,u) \<le> c(a,u) + m\<close> for \<open>a = b\<close> and \<open>c'(a,u) \<le> c(a,u)\<close> otherwise, \<open>u\<close> in the jump sets.
\<close>
lemma frobE_unit_zpow_mem_with_exponents:
  fixes m :: int and b :: nat
  assumes "i \<in> letters k" "x \<in> with_exponents L i c"
    and "\<And>a u. u \<in> jl_U L (step_back k a i) \<Longrightarrow> c' a u \<le> c a u + (if b = a then m else 0)"
  shows "(frobE_unit k b powi m) \<bullet> x \<in> with_exponents L i c'"
  sorry

text \<open>Lean \<open>JumpLattice.kisinLocAinf_le_fracSpan\<close>.\<close>
lemma kisin_loc_ainf_le_frac_span: "kisin_loc_ainf L \<subseteq> frac_span L"
  sorry

text \<open>Lean \<open>JumpLattice.valueAt_smul_sub\<close>.\<close>
lemma value_at_smul_sub:
  assumes "g \<in> gal_monoid k" "x \<in> kisin_loc_ainf L" "\<mu> \<in> forms L"
  shows "value_at L a \<mu> (g \<bullet> x - x) = g \<bullet> value_at L a \<mu> x - value_at L a \<mu> x"
  sorry

text \<open>Lean \<open>JumpLattice.smul_sub_mem_withExponents\<close>.\<close>
lemma smul_sub_mem_with_exponents:
  assumes "i \<in> letters k" "x \<in> with_exponents L i c" "g \<in> gal_monoid k"
  shows "g \<bullet> x - x \<in> with_exponents L i c"
  sorry

text \<open>
  Lean \<open>JumpLattice.smul_sub_mem_zTau_kisinLocAinf\<close>. For \<open>x\<close> in \<open>\<N>\<close> and \<open>g\<close> in \<open>\<Gamma>'\<close>, \<open>g x - x\<close>
  is divisible by \<open>z \<tau>\<close> in \<open>A\<^sub>i\<^sub>n\<^sub>f\<cdot>\<N>\<close>, i.e. \<open>(g x - x)/(z \<tau>)\<close> lies in \<open>A\<^sub>i\<^sub>n\<^sub>f\<cdot>\<N>\<close>.
\<close>
lemma smul_sub_mem_zTau_kisin_loc_ainf:
  assumes "g \<in> gal_monoid k" "x \<in> kisin_loc L"
  shows "inverse (zTau_unit k) \<bullet> (g \<bullet> x - x) \<in> kisin_loc_ainf L"
  sorry

text \<open>Lean \<open>JumpLattice.phi_pow_mem_kisinLoc\<close>.\<close>
lemma phi_pow_mem_kisin_loc:
  assumes "x \<in> kisin_loc L"
  shows "(\<phi> ^ l) \<bullet> x \<in> kisin_loc L"
  sorry

text \<open>Lean \<open>JumpLattice.span_kisinLoc\<close>: the \<open>A\<^sub>i\<^sub>n\<^sub>f\<close>-span of \<open>\<N>\<close> is \<open>kisin_loc_ainf\<close>.\<close>
lemma span_kisin_loc: "span_on Ainf amb (kisin_loc L) = kisin_loc_ainf L"
  sorry

text \<open>Lean \<open>JumpLattice.valueAt_mem_valueField\<close>.\<close>
lemma value_at_mem_value_field:
  assumes "\<mu> \<in> forms L" "x \<in> kisin_loc L"
  shows "value_at L a \<mu> x \<in> value_field k a"
  sorry

text \<open>Lean \<open>JumpLattice.exists_coordRetract\<close>: there is an \<open>S\<close>-linear map
  \<open>r: A\<^sub>i\<^sub>n\<^sub>f\<cdot>\<N> \<rightarrow> \<N>\<close> with \<open>r(a x) = \<lambda>\<^sub>0(a) x\<close> for \<open>a\<close> in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> and \<open>x\<close> in \<open>\<N>\<close>.\<close>
definition is_coord_retract :: "(amb \<Rightarrow> amb) \<Rightarrow> bool" where
  "is_coord_retract r \<longleftrightarrow>
     linear_on (kc_S k) (kisin_loc_ainf L) (kisin_loc L) r \<and>
     (\<forall>a \<in> Ainf. \<forall>x \<in> kisin_loc L. a \<bullet> x \<in> kisin_loc_ainf L \<longrightarrow> r (a \<bullet> x) = coord\<^sub>0 k a \<bullet> x)"

lemma exists_coord_retract: "\<exists>r. is_coord_retract r"
  sorry

text \<open>
  Lean \<open>JumpLattice.coordRetract\<close>. A chosen \<open>S\<close>-linear map \<open>A\<^sub>i\<^sub>n\<^sub>f\<cdot>\<N> \<rightarrow> \<N>\<close> sending \<open>a\<cdot>x\<close> to
  \<open>\<lambda>\<^sub>0(a)\<cdot>x\<close> for \<open>a\<close> in \<open>A\<^sub>i\<^sub>n\<^sub>f\<close> and \<open>x\<close> in \<open>\<N>\<close>, where \<open>\<lambda>\<^sub>0: A\<^sub>i\<^sub>n\<^sub>f \<rightarrow> S\<close> is the coordinate of 1.
\<close>
definition coord_retract :: "amb \<Rightarrow> amb" where
  "coord_retract = (SOME r. is_coord_retract r)"

text \<open>Lean \<open>JumpLattice.coordRetract_sum\<close>.\<close>
lemma coord_retract_sum:
  fixes a :: "'i::finite \<Rightarrow> ainf" and v :: "'i \<Rightarrow> amb"
  assumes "\<And>i. a i \<in> Ainf" "\<And>i. v i \<in> kisin_loc L"
    and "y \<in> kisin_loc_ainf L" "(\<Sum>i\<in>UNIV. a i \<bullet> v i) = y"
  shows "coord_retract y = (\<Sum>i\<in>UNIV. coord\<^sub>0 k (a i) \<bullet> v i)"
  sorry

text \<open>Lean \<open>JumpLattice.coordRetract_of_mem_kisinLoc\<close>.\<close>
lemma coord_retract_of_mem_kisin_loc:
  assumes "x \<in> kisin_loc L" "x \<in> kisin_loc_ainf L"
  shows "coord_retract x = x"
  sorry

end

text \<open>Lean \<open>JumpLattice.Hom.map_coordRetract\<close>.\<close>
lemma (in jump_lat) hom_map_coord_retract:
  assumes "same_base L L'" "jl_hom L L' F"
    and "y \<in> kisin_loc_ainf L" "y' \<in> kisin_loc_ainf L'" "witt_map F y = y'"
  shows "witt_map F (coord_retract y) = jump_lat.coord_retract L' y'"
  sorry

context jump_lat
begin

text \<open>
  Lean \<open>JumpLattice.valueAt_mem_of_hodgeFil_le\<close>. If \<open>x\<close> has exponents \<open>c\<close> at \<open>i\<close> and \<open>\<mu>\<close> is a
  form of type \<open>u\<close> at the letter \<open>a\<close> steps before \<open>i\<close>, then \<open>\<mu>(\<phi>\<^bsup>-a\<^esup> x)\<close> lies in every
  \<open>B\<^sub>d\<^sub>R\<^sup>+\<close>-submodule \<open>W\<close> containing \<open>t\<^bsup>c\<^sub>a(v)\<^esup> B\<^sub>d\<^sub>R\<^sup>+\<close> for all allowed jumps \<open>v \<le> u\<close>; \<open>u\<close> itself need not be
  allowed.
\<close>
lemma value_at_mem_of_hodge_fil_le:
  assumes "bdr_plus_submodule p W" "i \<in> letters k" "x \<in> with_exponents L i c"
    and "\<mu> \<in> forms_of_type L (step_back k a i) u"
    and "\<And>v. v \<in> jl_U L (step_back k a i) \<Longrightarrow> v \<le> u \<Longrightarrow> hodge_fil p (c a v) \<subseteq> W"
  shows "value_at L a \<mu> x \<in> W"
  sorry

text \<open>
  Lean \<open>JumpLattice.smul_sub_mem_zTauUnit_smul_of_deep\<close>. If \<open>x\<close> lies in \<open>\<N>\<close>, \<open>g\<close> in \<open>\<Gamma>'\<close>, and
  \<open>g x - x\<close> has exponents \<open>c\<close> at the letter \<open>i\<close>, then \<open>(g x - x)/(z \<tau>)\<close> also has exponents \<open>c\<close> at
  \<open>i\<close>.
\<close>
lemma smul_sub_mem_zTau_unit_smul_of_deep:
  assumes "i \<in> letters k" "g \<in> gal_monoid k" "x \<in> kisin_loc L"
    and "g \<bullet> x - x \<in> with_exponents L i c"
  shows "inverse (zTau_unit k) \<bullet> (g \<bullet> x - x) \<in> with_exponents L i c"
  sorry

end

end
