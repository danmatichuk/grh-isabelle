(*  What the CIC port must deliver, as a locale, and the core statement derived inside it.

    The port of GRHBridge.nonvanishingElementary (grh-lean/grh-compact/Bridge/GRHBridge.lean)
    produces a HOL theorem about the HOL types that stand for Lean's \<real> and \<complex>. The locale
    lean_numbers collects exactly what is needed about those types; inside it, the ported
    statement implies the core statement dirichlet_L_nonvanishing_right_of_half, through the
    isomorphisms of Ordered_Field_Iso and the transfer package.

    What remains on the CIC side is to instantiate the locale and to produce the ported theorem
    in the form nonvanishing_elementary re im:

    1. Types. HOL types 'r and 'c for Lean's Real and Complex, e.g. typedefs over the model's
       sets of the two Lean types (then Rep is a tyemb for the bridge, BRIDGE.md section 5).
    2. Instances. 'r :: archimedean_field and 'c :: field, whose operations are the ported
       constants (Real.add, Real.mul, Real.neg, Real.inv, Real.lt, Real.le, 0, 1 through Lean-side
       monomorphic wrappers; likewise for Complex, including sub and the cast from \<nat>). The class
       axioms come from ported Mathlib facts: the field and linear-order axioms, and Archimedes
       (\<forall>x. \<exists>z::int. x \<le> z, Mathlib: Archimedean \<real>).
    3. Constants re, im :: 'c \<Rightarrow> 'r (Complex.re, Complex.im), with the facts in the
       assumptions of complex_structure: ext (Complex.ext), mk (Complex.mk), add_re, add_im,
       mul_re, mul_im, one_re, one_im; and completeness of 'r for sequences (seq_complete;
       Mathlib: CauchySeq.tendsto / Real.instCompleteSpace, restated with epsilons).
    4. The ported theorem, rewritten to nonvanishing_elementary re im: the Lean definitions
       nsq, psum, ElemSums, ElemDifferentiableAt, ElemCharacter, NonPrincipal, ElemPower,
       NonvanishingElementary unfold to the bodies of the HOL definitions of Bridge_Elementary
       (Lean_Port.define), with Nat.Coprime = coprime (via Nat.gcd) and the casts \<nat> \<rightarrow> \<complex> = of_nat.
*)
theory Bridge_Port
  imports Bridge_Elementary Ordered_Field_Iso
begin

locale lean_numbers = complex_structure re im
  for re im :: "'c::field \<Rightarrow> 'r::archimedean_field"
begin

section \<open>Transfer relations\<close>

definition RR :: "'r \<Rightarrow> real \<Rightarrow> bool" where "RR x y \<longleftrightarrow> cut_real x = y"
definition RC :: "'c \<Rightarrow> complex \<Rightarrow> bool" where "RC z w \<longleftrightarrow> to_complex z = w"

lemma bi_unique_RR [transfer_rule]: "bi_unique RR"
  using inj_cut_real by (auto simp: bi_unique_def RR_def dest: injD)

lemma bi_total_RR [transfer_rule]: "bi_total RR"
proof -
  have "\<exists>x::'r. cut_real x = y" for y using surjD[OF surj_cut_real[OF complete], of y] by auto
  thus ?thesis by (auto simp: bi_total_def RR_def)
qed

lemma bi_unique_RC [transfer_rule]: "bi_unique RC"
  using bij_is_inj[OF bij_to_complex] by (auto simp: bi_unique_def RC_def dest: injD)

lemma bi_total_RC [transfer_rule]: "bi_total RC"
proof -
  have "\<exists>x. to_complex x = y" for y using surjD[OF bij_is_surj[OF bij_to_complex], of y] by auto
  thus ?thesis by (auto simp: bi_total_def RC_def)
qed

lemma RR_0 [transfer_rule]: "RR 0 0" and RR_1 [transfer_rule]: "RR 1 1"
  by (simp_all add: RR_def)

lemma RR_plus [transfer_rule]: "rel_fun RR (rel_fun RR RR) (+) (+)"
  by (auto simp: rel_fun_def RR_def cut_real_add)

lemma RR_times [transfer_rule]: "rel_fun RR (rel_fun RR RR) (*) (*)"
  by (auto simp: rel_fun_def RR_def cut_real_mult)

lemma RR_less [transfer_rule]: "rel_fun RR (rel_fun RR (=)) (<) (<)"
  by (auto simp: rel_fun_def RR_def cut_real_less_iff)

lemma RR_less_eq [transfer_rule]: "rel_fun RR (rel_fun RR (=)) (\<le>) (\<le>)"
  by (auto simp: rel_fun_def RR_def cut_real_le_iff)

lemma RC_0 [transfer_rule]: "RC 0 0" and RC_1 [transfer_rule]: "RC 1 1"
  by (simp_all add: RC_def)

lemma RC_plus [transfer_rule]: "rel_fun RC (rel_fun RC RC) (+) (+)"
  by (auto simp: rel_fun_def RC_def to_complex_add)

lemma RC_minus [transfer_rule]: "rel_fun RC (rel_fun RC RC) (-) (-)"
  by (auto simp: rel_fun_def RC_def to_complex_diff)

lemma RC_uminus [transfer_rule]: "rel_fun RC RC uminus uminus"
  by (auto simp: rel_fun_def RC_def to_complex_minus)

lemma RC_times [transfer_rule]: "rel_fun RC (rel_fun RC RC) (*) (*)"
  by (auto simp: rel_fun_def RC_def to_complex_mult)

lemma RC_of_nat [transfer_rule]: "rel_fun (=) RC of_nat of_nat"
  by (auto simp: rel_fun_def RC_def to_complex_of_nat)

lemma RC_re [transfer_rule]: "rel_fun RC RR re Re"
  and RC_im [transfer_rule]: "rel_fun RC RR im Im"
  by (auto simp: rel_fun_def RC_def RR_def)

lemma RC_psum [transfer_rule]: "rel_fun (rel_fun (=) RC) (rel_fun (=) RC) psum psum"
proof (intro rel_funI)
  fix f :: "nat \<Rightarrow> 'c" and g :: "nat \<Rightarrow> complex" and m m' :: nat
  assume fg: "rel_fun (=) RC f g" and "m = m'"
  thus "RC (psum f m) (psum g m')"
  proof (induction m arbitrary: m')
    case 0 thus ?case by (simp add: RC_0)
  next
    case (Suc m)
    thus ?case using fg by (auto simp: RC_def to_complex_add rel_fun_def)
  qed
qed

section \<open>The ported statement gives the core statement\<close>

lemma nonvanishing_elementary_transfer:
  "nonvanishing_elementary re im \<longleftrightarrow> dirichlet_L_nonvanishing_elementary"
proof -
  have "(=) (nonvanishing_elementary re im) (nonvanishing_elementary Re Im)"
    unfolding nonvanishing_elementary_def elem_power_def elem_character_def non_principal_def
              elem_sums_def elem_differentiable_at_def nsq_def
    by transfer_prover
  thus ?thesis by simp
qed

theorem nonvanishing_if_ported:
  assumes "nonvanishing_elementary re im"
  shows   dirichlet_L_nonvanishing_right_of_half
  using assms nonvanishing_elementary_transfer nonvanishing_if_elementary by blast

end

text \<open>HOL's own numbers satisfy the locale (a check that its assumptions are consistent).\<close>
interpretation hol_numbers: lean_numbers Re Im
proof unfold_locales
  show "seq_complete TYPE(real)"
    unfolding seq_complete_def
  proof (intro allI impI)
    fix f :: "nat \<Rightarrow> real" assume "\<forall>e>0. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. \<bar>f m - f n\<bar> < e"
    hence "Cauchy f" by (simp add: Cauchy_def dist_real_def)
    then obtain l where "f \<longlonglongrightarrow> l" using Cauchy_convergent_iff convergent_def by blast
    hence "\<forall>e>0. \<exists>N. \<forall>n\<ge>N. \<bar>f n - l\<bar> < e" by (simp add: lim_sequentially dist_real_def)
    thus "\<exists>l. \<forall>e>0. \<exists>N. \<forall>n\<ge>N. \<bar>f n - l\<bar> < e" ..
  qed
qed (auto simp: complex_eq_iff intro: exI[of _ "Complex _ _"])

end
