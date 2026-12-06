(*  The top-level statements of grh-compact (src/Statements.lean, src/Main.lean) in standard
    Isabelle/HOL: the AFP's Riemann zeta function (Zeta_Function) and Dirichlet L-functions
    (Dirichlet_L), primitive characters from Gauss_Sums. Nothing here depends on a CIC
    formalisation.
*)
theory Statement_Defs
  imports Dirichlet_L.Dirichlet_L_Functions Gauss_Sums.Gauss_Sums
begin

text \<open>The vector binder \<open>\<chi>\<close> of HOL-Analysis clashes with the usual name for characters.\<close>
no_notation vec_lambda (binder \<open>\<chi>\<close> 10)

section \<open>Conventions, compared with Mathlib\<close>

text \<open>
  \<^item> Characters. Mathlib's \<open>DirichletCharacter \<complex> N\<close> is \<open>MulChar (ZMod N) \<complex>\<close>; applied to a
    natural number \<open>k\<close> it is \<open>\<chi> (k : ZMod N)\<close>, which is how it enters \<open>LFunction\<close>. As a function
    \<open>nat \<Rightarrow> complex\<close> this is exactly a character in the sense of the AFP's \<^const>\<open>dcharacter\<close>
    (completely multiplicative, \<open>N\<close>-periodic, zero exactly off the units) when \<open>N > 1\<close>. The AFP
    excludes \<open>N = 1\<close>; Mathlib allows it, with the single character \<open>1\<close>, which is \<open>\<lambda>k. 1\<close> on
    \<open>\<nat>\<close> (\<open>ZMod 1\<close> is trivial, so even \<open>\<chi> 0 = 1\<close>), i.e. \<^term>\<open>principal_dchar 1\<close>. The
    predicates below cover all moduli \<open>N \<ge> 1\<close>; Mathlib's \<open>[NeZero N]\<close> is \<open>N \<noteq> 0\<close>.
  \<^item> Principal versus trivial. Mathlib's \<open>\<chi> = 1\<close> (the unit of the group of characters) is the
    principal character \<^term>\<open>principal_dchar N\<close>: \<open>1\<close> on units, \<open>0\<close> elsewhere (\<open>MulChar\<close>s
    vanish off the units by definition).
  \<^item> Primitive. Mathlib: \<open>\<chi>.IsPrimitive \<longleftrightarrow> conductor \<chi> = N\<close>, the conductor being the least
    \<open>d \<mid> N\<close> through which \<open>\<chi>\<close> factors. The AFP's \<^const>\<open>primitive_dchar\<close>: no induced modulus
    \<open>d < N\<close>, an induced modulus being a \<open>d \<mid> N\<close> with \<open>\<chi> a = 1\<close> for all units \<open>a \<equiv> 1 (mod d)\<close>; these
    are the same moduli. For \<open>N = 1\<close> the trivial character has conductor \<open>1\<close>, so it is primitive
    in Mathlib; the AFP's principal characters (\<open>N > 1\<close>) are never primitive, nor are they in
    Mathlib (conductor \<open>1 < N\<close>).
  \<^item> L-functions. Mathlib's \<open>LFunction \<chi> s = N\<^sup>-\<^sup>s \<Sum>\<^sub>j\<^sub>\<in>\<^sub>Z\<^sub>M\<^sub>o\<^sub>d \<^sub>N \<chi> j \<zeta>(j/N, s)\<close> (\<open>ZMod.LFunction\<close>), the AFP's
    \<^const>\<open>Dirichlet_L\<close> is \<open>N powr -s * (\<Sum>k=1..N. \<chi> k * hurwitz_zeta (k/N) s)\<close> for \<open>s \<noteq> 1\<close>.
    Both are the analytic continuation of \<open>\<Sum> \<chi>(k) k\<^sup>-\<^sup>s\<close>; for \<open>N = 1\<close> Mathlib's is \<open>riemannZeta\<close>
    and so is the AFP's (lemma \<open>Dirichlet_L_1\<close> below).
  \<^item> Values at the pole \<open>s = 1\<close>. Mathlib's \<open>riemannZeta 1 = (\<gamma> - log (4\<pi>)) / 2\<close>; the AFP has
    \<^term>\<open>zeta 1 = 0\<close> and \<^term>\<open>Dirichlet_L N (principal_dchar N) 1 = 0\<close>. Each statement below
    excludes \<open>s = 1\<close> exactly where the Lean statement does (RH: \<open>s \<noteq> 1\<close>; non-vanishing:
    \<open>\<chi> \<noteq> 1 \<or> s \<noteq> 1\<close>; zeros on the line: \<open>Re s < 1\<close>), so the junk values do not matter. For
    a non-principal character both libraries take the true value at \<open>s = 1\<close> (Mathlib's
    \<open>LFunction\<close> is differentiable there, the AFP sets \<open>eval_fds (fds \<chi>) 1\<close>, the sum of the
    convergent series, and proves holomorphy on \<open>\<complex>\<close>), and that value matters in the non-vanishing
    statement.
  \<^item> Trivial zeros. Lean: \<open>\<not>\<exists>n : \<nat>, s = -2 * (n + 1)\<close>, i.e. \<open>s \<notin> {-2, -4, \<dots>}\<close>; the same here.
  \<^item> Real parts: \<open>1/2 < Re s\<close>, \<open>0 < Re s < 1\<close>, \<open>Re s = 1/2\<close>, as in Lean (\<open>s.re\<close> is \<^const>\<open>Re\<close>).
\<close>

section \<open>Characters of every modulus\<close>

definition dirichlet_character :: "nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> bool" where
  "dirichlet_character n \<chi> \<longleftrightarrow> n = 1 \<and> \<chi> = principal_dchar 1 \<or> dcharacter n \<chi>"

definition primitive_dirichlet_character :: "nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> bool" where
  "primitive_dirichlet_character n \<chi> \<longleftrightarrow> n = 1 \<and> \<chi> = principal_dchar 1 \<or> primitive_dchar n \<chi>"

text \<open>The set of all Dirichlet characters modulo \<open>n \<ge> 1\<close> (Mathlib: the \<open>Fintype\<close> of them).\<close>
definition dirichlet_characters :: "nat \<Rightarrow> (nat \<Rightarrow> complex) set" where
  "dirichlet_characters n = {\<chi>. dirichlet_character n \<chi>}"

lemma principal_dchar_1_eq: "principal_dchar 1 = (\<lambda>_. 1)"
  by (simp add: principal_dchar_def fun_eq_iff)

lemma primitive_dchar_imp_dcharacter: "primitive_dchar n \<chi> \<Longrightarrow> dcharacter n \<chi>"
  by (simp add: primitive_dchar_def)

lemma primitive_dirichlet_character_imp:
  "primitive_dirichlet_character n \<chi> \<Longrightarrow> dirichlet_character n \<chi>"
  by (auto simp: primitive_dirichlet_character_def dirichlet_character_def
           dest: primitive_dchar_imp_dcharacter)

lemma dirichlet_character_pos: "dirichlet_character n \<chi> \<Longrightarrow> n > 0"
  by (auto simp: dirichlet_character_def dcharacter_def residues_nat_def)

lemma dirichlet_character_cases:
  assumes "dirichlet_character n \<chi>"
  obtains "n = 1" "\<chi> = principal_dchar 1" | "n > 1" "dcharacter n \<chi>"
  using assms by (auto simp: dirichlet_character_def dcharacter_def residues_nat_def)

text \<open>The L-function of the character modulo 1 is \<open>\<zeta>\<close>, at the pole too (both are 0 there).\<close>
lemma Dirichlet_L_1: "Dirichlet_L 1 (principal_dchar 1) s = zeta s"
  by (simp add: Dirichlet_L_def zeta_def hurwitz_zeta_1)

lemma Dirichlet_L_Suc_0 [simp]: "Dirichlet_L (Suc 0) (principal_dchar (Suc 0)) = zeta"
  using Dirichlet_L_1 by (simp add: fun_eq_iff)

section \<open>The statements\<close>

text \<open>
  Mathlib's \<open>RiemannHypothesis\<close>, which is also \<open>RiemannZetaZerosOnLine\<close>
  (\<open>src/Statements.lean\<close>).
\<close>
definition riemann_hypothesis :: bool where
  "riemann_hypothesis \<longleftrightarrow>
     (\<forall>s::complex. zeta s = 0 \<longrightarrow> (\<nexists>n::nat. s = -2 * (of_nat n + 1)) \<longrightarrow> s \<noteq> 1 \<longrightarrow> Re s = 1 / 2)"

abbreviation (input) "riemann_zeta_zeros_on_line \<equiv> riemann_hypothesis"

text \<open>\<open>DirichletLNonvanishingRightOfHalf\<close>: the statement of \<open>New.grh\<close>, the core of the proof.\<close>
definition dirichlet_L_nonvanishing_right_of_half :: bool where
  "dirichlet_L_nonvanishing_right_of_half \<longleftrightarrow>
     (\<forall>n \<chi> s. dirichlet_character n \<chi> \<longrightarrow> 1 / 2 < Re s \<longrightarrow> (\<chi> \<noteq> principal_dchar n \<or> s \<noteq> 1) \<longrightarrow>
        Dirichlet_L n \<chi> s \<noteq> 0)"

text \<open>\<open>DirichletLZerosOnLine\<close>.\<close>
definition dirichlet_L_zeros_on_line :: bool where
  "dirichlet_L_zeros_on_line \<longleftrightarrow>
     (\<forall>n \<chi> s. dirichlet_character n \<chi> \<longrightarrow> 0 < Re s \<longrightarrow> Re s < 1 \<longrightarrow> Dirichlet_L n \<chi> s = 0 \<longrightarrow>
        Re s = 1 / 2)"

text \<open>\<open>PrimitiveDirichletLZerosOnLine\<close>.\<close>
definition primitive_dirichlet_L_zeros_on_line :: bool where
  "primitive_dirichlet_L_zeros_on_line \<longleftrightarrow>
     (\<forall>n \<chi> s. primitive_dirichlet_character n \<chi> \<longrightarrow> 0 < Re s \<longrightarrow> Re s < 1 \<longrightarrow>
        Dirichlet_L n \<chi> s = 0 \<longrightarrow> Re s = 1 / 2)"

end
