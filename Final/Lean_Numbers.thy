(*  Lean's real and complex numbers as HOL types, from the checked environment.

    The environment (Lean_Env: the last theory of the chain of Lean modules) has Mathlib's Real and
    Complex, and the declarations of lean/Bridge/GRHPort.lean: the operations of Nat, Real and
    Complex as plain constants, the facts that determine them, and the theorem
    GRHBridge.nonvanishingElementary stated with them. Here

      - the sets that Real and Complex are in the model of the environment become the types
        lreal and lcomplex (typedef), which the bridge (CIC_Port.CIC_Bridge) then takes as the
        HOL counterparts of the two Lean types;
      - the constants and the theorems of GRHPort are ported (Lean_Port.port);
      - from the ported theorems, lreal is an Archimedean ordered field in which Cauchy sequences
        converge, and lcomplex a field with real and imaginary parts in lreal: what the locale
        lean_numbers (GRH_Statement.Bridge_Port) asks for;
      - the ported theorem is stated with the operations of these instances.

    Nothing here depends on the AFP; the only import is the environment.
*)
theory Lean_Numbers
  imports Lean_Env
begin

section \<open>The environment and its model\<close>

text \<open>
  The chain of modules ends in an environment and a model of it, with the theorem that the model
  is valid. The model is a choice term; so everything that is known about the values of Lean's
  constants in it comes from ported theorems.
\<close>
local_setup \<open>fn lthy =>
  let
    val {env, model, inv, ...} = Lean_Module.current lthy;
    val (_, lthy1) = Local_Theory.abbrev Syntax.mode_default ((\<^binding>\<open>lean_C\<close>, NoSyn), env) lthy;
    val (_, lthy2) = Local_Theory.abbrev Syntax.mode_default ((\<^binding>\<open>lean_M\<close>, NoSyn), model) lthy1;
  in snd (Local_Theory.note ((\<^binding>\<open>lean_inv\<close>, []), [inv]) lthy2) end\<close>

ML \<open>
structure Lean_Numbers =
struct

(*for constants without universe parameters: the value of each lies in the value of its type;
  one evaluation and one proof by evaluation for all*)
fun memberships inv cs lthy =
  let
    val C =
      (case HOLogic.dest_Trueprop (Thm.concl_of inv) of
        _ $ _ $ C => C
      | _ => error "Expected a theorem of the form: inv M C");
    val tms = map (fn c => \<^Const>\<open>const_expr for C \<open>Lean_Exec.mk_name c\<close>\<close>) cs;
    val vals =
      Code_Evaluation.dynamic_value_strict lthy (HOLogic.mk_list \<^typ>\<open>expr option\<close> tms)
      |> HOLogic.dest_list;
    val eqs =
      Goal.prove lthy [] []
        (HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj (map HOLogic.mk_eq (tms ~~ vals))))
        (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1)
      |> HOLogic.conj_elims;
    val ss =
      lthy |> Simplifier.add_simps (map (fn th => inv RS th) @{thms inv_base_consts});
    fun mem (c, eq) =
      let
        val not_base =
          Goal.prove lthy [] []
            (HOLogic.mk_Trueprop (HOLogic.mk_not
              (HOLogic.mk_mem (Lean_Exec.mk_name c, \<^Const>\<open>base_names\<close>))))
            (fn {context = ctxt, ...} =>
              simp_tac (ctxt |> Simplifier.add_simps @{thms base_names_def}) 1);
      in
        (@{thm inv_const_expr0} OF [inv, eq, not_base])
        |> Conv.fconv_rule (HOLogic.Trueprop_conv (Conv.arg_conv (Conv.arg_conv
            (Simplifier.rewrite ss))))
      end;
  in map mem (cs ~~ eqs) end;

fun timed what f x =
  let
    val start = Timing.start ();
    val y = f x;
    val _ = writeln (what ^ ": " ^ Timing.message (Timing.result start));
  in y end;

(*Lean_Port.port, with the times of its parts: reading the declarations off the environment
  (one evaluation), the proof of what was read (one more), and the descriptions in HOL*)
fun port inv specs lthy =
  let
    val C =
      (case HOLogic.dest_Trueprop (Thm.concl_of inv) of
        _ $ _ $ C => C
      | _ => error "Expected a theorem of the form: inv M C");
    val kinds = map (fn (kind, c, _) => (kind, c)) specs;
    val vals =
      timed "port, evaluation"
        (Code_Evaluation.dynamic_value_strict lthy)
        (HOLogic.mk_list \<^typ>\<open>expr option\<close> (Lean_Port.lookup_terms C kinds))
      |> HOLogic.dest_list;
    val goals = Lean_Port.lookup_goals C kinds vals;
    val eqs =
      timed "port, proof by evaluation"
        (fn () =>
          Goal.prove lthy [] [] (HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj (map #2 goals)))
            (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1)) ()
      |> HOLogic.conj_elims;
  in
    timed ("port, " ^ string_of_int (length specs) ^ " descriptions in HOL")
      (Lean_Port.port_with inv specs (map #1 goals ~~ eqs)) lthy
  end;

end;
\<close>

text \<open>
  The connectives of the environment (\<open>Lean_connectives\<close>), for the bridge. (If the environment
  has the operations of \<open>lean/Ops.lean\<close>, they are ported as well, as \<open>Lean_nadd\<close> etc.)
\<close>
local_setup \<open>fn lthy =>
  Lean_Numbers.timed "connectives" (Lean_Setup.chain \<^binding>\<open>Lean\<close> @{thm lean_inv}) lthy\<close>

section \<open>The types\<close>

abbreviation lean_Real :: V where "lean_Real \<equiv> m_const lean_M (Name STR ''Real'') []"
abbreviation lean_Complex :: V where "lean_Complex \<equiv> m_const lean_M (Name STR ''Complex'') []"

text \<open>\<open>Real\<close> and \<open>Complex\<close> are types (in \<open>Type\<close>), and each has an element.\<close>
local_setup \<open>fn lthy =>
  let
    val [r, c, r0, c0] =
      Lean_Numbers.timed "memberships"
        (Lean_Numbers.memberships @{thm lean_inv}
          ["Real", "Complex", "GRHPort" ^ ".rzero", "GRHPort" ^ ".czero"]) lthy;
  in
    lthy
    |> Local_Theory.note ((\<^binding>\<open>lean_Real_sort\<close>, @{attributes [lean_emb]}), [r]) |> snd
    |> Local_Theory.note ((\<^binding>\<open>lean_Complex_sort\<close>, @{attributes [lean_emb]}), [c]) |> snd
    |> Local_Theory.note ((\<^binding>\<open>lean_rzero_mem\<close>, []), [r0]) |> snd
    |> Local_Theory.note ((\<^binding>\<open>lean_czero_mem\<close>, []), [c0]) |> snd
  end\<close>

lemma "lean_Real \<in> elts (sortV (Suc 0))" "lean_Complex \<in> elts (sortV (Suc 0))"
  by (rule lean_Real_sort lean_Complex_sort)+

text \<open>
  The environment is made of the declarations as the loader read them from the module files,
  which are constants without definitions (\<open>wires_id\<close> in \<open>CIC_Port.CIC_Module\<close>); the two types
  depend on them, hence \<open>overloaded\<close>.
\<close>
typedef (overloaded) lreal = "elts lean_Real"
  using lean_rzero_mem by blast

typedef (overloaded) lcomplex = "elts lean_Complex"
  using lean_czero_mem by blast

text \<open>The representation functions are the embeddings that the bridge works with.\<close>
lemma tyemb_lreal [lean_emb]: "tyemb lean_Real Rep_lreal"
  using type_definition.Rep_range[OF type_definition_lreal]
  by (simp add: tyemb_def inj_def Rep_lreal_inject)

lemma tyemb_lcomplex [lean_emb]: "tyemb lean_Complex Rep_lcomplex"
  using type_definition.Rep_range[OF type_definition_lcomplex]
  by (simp add: tyemb_def inj_def Rep_lcomplex_inject)

section \<open>The constants and theorems of \<open>GRHPort\<close>\<close>

text \<open>
  Every constant of \<open>lean/Bridge/GRHPort.lean\<close> as a HOL constant \<open>L_c\<close>, and every theorem as a
  HOL theorem \<open>L_t\<close> about these constants. The theorem \<open>L_nonvanishingElementary\<close> is
  \<open>Port.GRHBridge.nonvanishingElementary\<close>.
\<close>
local_setup \<open>fn lthy =>
  let
    open Lean_Port;
    fun spec kind c = (kind, "GRHPort" ^ "." ^ c, Binding.name ("L_" ^ c));
    val consts =
      ["nadd", "nmul", "nle", "nlt", "ncoprime",
       "rzero", "rone", "radd", "rmul", "rneg", "rinv", "rlt", "rle", "rofnat",
       "czero", "cone", "cadd", "cmul", "cneg", "csub", "cinv", "cre", "cim", "cofnat",
       "psum",
       "nsq", "ElemSums", "ElemDifferentiableAt", "ElemCharacter", "NonPrincipal", "ElemPower",
       "NonvanishingElementary"];
    val thms =
      ["nadd_zero", "nadd_succ", "nmul_zero", "nmul_succ", "nle_refl", "nle_step", "nle_zero",
       "nle_succ", "nlt_dest", "nlt_intro", "ncoprime_iff",
       "radd_assoc", "radd_comm", "rzero_add", "rneg_add", "rmul_assoc", "rmul_comm", "rone_mul",
       "radd_mul", "rzero_ne_one", "rinv_mul", "rinv_zero", "rle_refl", "rle_trans",
       "rle_antisymm", "rle_total", "rlt_iff", "radd_le_add", "rmul_lt_mul", "rofnat_zero",
       "rofnat_succ", "rarch", "rseq_complete",
       "cadd_assoc", "cadd_comm", "czero_add", "cneg_add", "cmul_assoc", "cmul_comm", "cone_mul",
       "cadd_mul", "czero_ne_one", "cinv_mul", "cinv_zero", "csub_eq", "cofnat_zero",
       "cofnat_succ", "cext", "cmk", "cadd_re", "cadd_im", "cmul_re", "cmul_im", "cone_re",
       "cone_im",
       "psum_zero", "psum_succ",
       "nsq_eq", "ElemSums_iff", "ElemDifferentiableAt_iff", "ElemCharacter_iff",
       "NonPrincipal_iff", "ElemPower_iff", "NonvanishingElementary_iff",
       "nonvanishingElementary'"];
    val specs =
      map (spec Constant) consts @ map (spec Theorem) thms @
      [(Theorem, "GRHBridge" ^ ".nonvanishingElementary", \<^binding>\<open>L_nonvanishingElementary\<close>)];
  in
    Lean_Numbers.port @{thm lean_inv} specs lthy
  end\<close>

section \<open>The operations of \<open>Nat\<close>\<close>

lemma L_nadd_eq: "L_nadd = (+)"
  by (rule nat_add_char[where f = L_nadd, OF L_nadd_zero L_nadd_succ])

lemma L_nmul_eq: "L_nmul = (*)"
  by (rule nat_mul_char[where g = L_nmul and f = L_nadd, OF L_nmul_zero L_nmul_succ L_nadd_eq])

lemma L_nle_eq: "L_nle = (\<le>)"
  by (rule nat_le_char[where l = L_nle, OF L_nle_refl L_nle_step L_nle_zero L_nle_succ])

lemma L_nlt_eq: "L_nlt = (<)"
  by (rule nat_lt_char[where t = L_nlt and l = L_nle, OF L_nlt_dest L_nlt_intro L_nle_eq])

lemma L_ncoprime_eq: "L_ncoprime = coprime"
proof (intro HOL.ext)
  fix a n :: nat
  have "L_ncoprime a n \<longleftrightarrow> (\<forall>d. d dvd a \<longrightarrow> d dvd n \<longrightarrow> d = Suc 0)"
    by (simp add: L_ncoprime_iff L_nmul_eq dvd_def)
  also have "\<dots> \<longleftrightarrow> coprime a n"
    by (simp add: coprime_def)
  finally show "L_ncoprime a n = coprime a n" .
qed

lemmas L_nat_ops = L_nadd_eq L_nmul_eq L_nle_eq L_nlt_eq L_ncoprime_eq

section \<open>\<open>lreal\<close> is an Archimedean ordered field\<close>

instantiation lreal :: field
begin

definition zero_lreal_def: "0 = L_rzero"
definition one_lreal_def: "1 = L_rone"
definition plus_lreal_def: "a + b = L_radd a b"
definition times_lreal_def: "a * b = L_rmul a b"
definition uminus_lreal_def: "- a = L_rneg a"
definition minus_lreal_def: "a - b = L_radd a (L_rneg b)"
definition inverse_lreal_def: "inverse a = L_rinv a"
definition divide_lreal_def: "a div b = L_rmul a (L_rinv b)"

lemmas lreal_field_ops =
  zero_lreal_def one_lreal_def plus_lreal_def times_lreal_def uminus_lreal_def minus_lreal_def
  inverse_lreal_def divide_lreal_def

instance
proof
  fix a b c :: lreal
  show "a + b + c = a + (b + c)" unfolding lreal_field_ops by (rule L_radd_assoc)
  show "a + b = b + a" unfolding lreal_field_ops by (rule L_radd_comm)
  show "0 + a = a" unfolding lreal_field_ops by (rule L_rzero_add)
  show "- a + a = 0" unfolding lreal_field_ops by (rule L_rneg_add)
  show "a - b = a + - b" unfolding lreal_field_ops by (rule refl)
  show "a * b * c = a * (b * c)" unfolding lreal_field_ops by (rule L_rmul_assoc)
  show "a * b = b * a" unfolding lreal_field_ops by (rule L_rmul_comm)
  show "1 * a = a" unfolding lreal_field_ops by (rule L_rone_mul)
  show "(a + b) * c = a * c + b * c" unfolding lreal_field_ops by (rule L_radd_mul)
  show "(0::lreal) \<noteq> 1" unfolding lreal_field_ops using L_rzero_ne_one by blast
  show "inverse a * a = 1" if "a \<noteq> 0"
    using that unfolding lreal_field_ops by (blast intro: L_rinv_mul)
  show "a div b = a * inverse b" unfolding lreal_field_ops by (rule refl)
  show "inverse (0::lreal) = 0" unfolding lreal_field_ops by (rule L_rinv_zero)
qed

end

instantiation lreal :: linordered_field
begin

definition less_eq_lreal_def: "a \<le> b \<longleftrightarrow> L_rle a b"
definition less_lreal_def: "a < b \<longleftrightarrow> L_rlt a b"
definition abs_lreal_def: "\<bar>a\<bar> = (if a < 0 then - a else a)" for a :: lreal
definition sgn_lreal_def: "sgn a = (if a = 0 then 0 else if 0 < a then 1 else - 1)" for a :: lreal

lemmas lreal_ops = lreal_field_ops less_eq_lreal_def less_lreal_def

instance
proof
  fix a b c :: lreal
  show "a < b \<longleftrightarrow> a \<le> b \<and> \<not> b \<le> a" unfolding lreal_ops by (simp add: L_rlt_iff)
  show "a \<le> a" unfolding lreal_ops by (rule L_rle_refl)
  show "a \<le> c" if "a \<le> b" "b \<le> c" using that unfolding lreal_ops by (rule L_rle_trans)
  show "a = b" if "a \<le> b" "b \<le> a" using that unfolding lreal_ops by (rule L_rle_antisymm)
  show "a \<le> b \<or> b \<le> a" unfolding lreal_ops by (rule L_rle_total)
  show "c + a \<le> c + b" if "a \<le> b" using that unfolding lreal_ops by (rule L_radd_le_add)
  show "c * a < c * b" if "a < b" "0 < c" using that unfolding lreal_ops by (rule L_rmul_lt_mul)
  show "\<bar>a\<bar> = (if a < 0 then - a else a)" by (rule abs_lreal_def)
  show "sgn a = (if a = 0 then 0 else if 0 < a then 1 else - 1)" by (rule sgn_lreal_def)
qed

end

lemma L_real_ops:
  "L_rzero = 0" "L_rone = 1" "L_radd = (+)" "L_rmul = (*)" "L_rneg = uminus" "L_rinv = inverse"
  "L_rlt = (<)" "L_rle = (\<le>)"
  by (simp_all add: fun_eq_iff lreal_ops)

lemma L_rofnat_eq: "L_rofnat = of_nat"
proof
  fix n show "L_rofnat n = of_nat n"
    by (induction n) (simp_all add: L_rofnat_zero L_rofnat_succ L_real_ops add.commute)
qed

instance lreal :: archimedean_field
proof
  fix x :: lreal
  from L_rarch obtain n where "L_rle x (L_rofnat n)" by blast
  then have "x \<le> of_int (int n)" by (simp add: L_real_ops L_rofnat_eq)
  then show "\<exists>z. x \<le> of_int z" ..
qed

text \<open>
  Cauchy sequences converge: this is \<open>seq_complete TYPE(lreal)\<close> of
  \<open>GRH_Statement.Ordered_Field_Iso\<close>, with its definition unfolded.
\<close>
theorem lreal_seq_complete:
  fixes f :: "nat \<Rightarrow> lreal"
  assumes cauchy: "\<forall>e>0. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. \<bar>f m - f n\<bar> < e"
  shows "\<exists>l. \<forall>e>0. \<exists>N. \<forall>n\<ge>N. \<bar>f n - l\<bar> < e"
proof -
  have "\<exists>l. \<forall>e>0. \<exists>N. \<forall>n\<ge>N. f n + - l < e \<and> l + - f n < e"
  proof (rule L_rseq_complete[unfolded L_real_ops L_nat_ops])
    fix e :: lreal assume "0 < e"
    with cauchy obtain N where "\<forall>m\<ge>N. \<forall>n\<ge>N. \<bar>f m - f n\<bar> < e" by blast
    then have "\<forall>m\<ge>N. \<forall>n\<ge>N. f m + - f n < e \<and> f n + - f m < e"
      by (simp add: abs_less_iff)
    then show "\<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. f m + - f n < e \<and> f n + - f m < e" ..
  qed
  then show ?thesis by (simp add: abs_less_iff)
qed

section \<open>\<open>lcomplex\<close> is a field\<close>

instantiation lcomplex :: field
begin

definition zero_lcomplex_def: "0 = L_czero"
definition one_lcomplex_def: "1 = L_cone"
definition plus_lcomplex_def: "a + b = L_cadd a b"
definition times_lcomplex_def: "a * b = L_cmul a b"
definition uminus_lcomplex_def: "- a = L_cneg a"
definition minus_lcomplex_def: "a - b = L_cadd a (L_cneg b)"
definition inverse_lcomplex_def: "inverse a = L_cinv a"
definition divide_lcomplex_def: "a div b = L_cmul a (L_cinv b)"

lemmas lcomplex_ops =
  zero_lcomplex_def one_lcomplex_def plus_lcomplex_def times_lcomplex_def uminus_lcomplex_def
  minus_lcomplex_def inverse_lcomplex_def divide_lcomplex_def

instance
proof
  fix a b c :: lcomplex
  show "a + b + c = a + (b + c)" unfolding lcomplex_ops by (rule L_cadd_assoc)
  show "a + b = b + a" unfolding lcomplex_ops by (rule L_cadd_comm)
  show "0 + a = a" unfolding lcomplex_ops by (rule L_czero_add)
  show "- a + a = 0" unfolding lcomplex_ops by (rule L_cneg_add)
  show "a - b = a + - b" unfolding lcomplex_ops by (rule refl)
  show "a * b * c = a * (b * c)" unfolding lcomplex_ops by (rule L_cmul_assoc)
  show "a * b = b * a" unfolding lcomplex_ops by (rule L_cmul_comm)
  show "1 * a = a" unfolding lcomplex_ops by (rule L_cone_mul)
  show "(a + b) * c = a * c + b * c" unfolding lcomplex_ops by (rule L_cadd_mul)
  show "(0::lcomplex) \<noteq> 1" unfolding lcomplex_ops using L_czero_ne_one by blast
  show "inverse a * a = 1" if "a \<noteq> 0" using that unfolding lcomplex_ops by (blast intro: L_cinv_mul)
  show "a div b = a * inverse b" unfolding lcomplex_ops by (rule refl)
  show "inverse (0::lcomplex) = 0" unfolding lcomplex_ops by (rule L_cinv_zero)
qed

end

lemma L_complex_ops:
  "L_czero = 0" "L_cone = 1" "L_cadd = (+)" "L_cmul = (*)" "L_cneg = uminus" "L_cinv = inverse"
  "L_csub = (-)"
  by (simp_all add: fun_eq_iff lcomplex_ops L_csub_eq)

lemma L_cofnat_eq: "L_cofnat = of_nat"
proof
  fix n show "L_cofnat n = of_nat n"
    by (induction n) (simp_all add: L_cofnat_zero L_cofnat_succ L_complex_ops add.commute)
qed

lemmas L_ops = L_nat_ops L_real_ops L_rofnat_eq L_complex_ops L_cofnat_eq

section \<open>Real and imaginary parts\<close>

text \<open>The assumptions of the locale \<open>complex_structure\<close> (\<open>GRH_Statement.Ordered_Field_Iso\<close>).\<close>

lemma lcomplex_eqI: "L_cre z = L_cre w \<Longrightarrow> L_cim z = L_cim w \<Longrightarrow> z = w"
  by (rule L_cext)

lemma lcomplex_ex: "\<exists>z. L_cre z = a \<and> L_cim z = b"
  by (rule L_cmk)

lemma L_cre_add: "L_cre (z + w) = L_cre z + L_cre w"
  and L_cim_add: "L_cim (z + w) = L_cim z + L_cim w"
  by (rule L_cadd_re[unfolded L_ops] L_cadd_im[unfolded L_ops])+

lemma L_cre_mult: "L_cre (z * w) = L_cre z * L_cre w - L_cim z * L_cim w"
  and L_cim_mult: "L_cim (z * w) = L_cre z * L_cim w + L_cim z * L_cre w"
  by (simp_all add: L_cmul_re[unfolded L_ops] L_cmul_im[unfolded L_ops])

lemma L_cre_one: "L_cre 1 = 1" and L_cim_one: "L_cim 1 = 0"
  by (rule L_cone_re[unfolded L_ops] L_cone_im[unfolded L_ops])+

section \<open>The vocabulary of the bridge theorem\<close>

text \<open>The squared modulus and the partial sums (\<open>nsq\<close> and \<open>psum\<close> of \<open>GRH_Statement.Bridge_Elementary\<close>).\<close>

lemma L_nsq_eq': "L_nsq z = L_cre z * L_cre z + L_cim z * L_cim z"
  by (rule L_nsq_eq[unfolded L_ops])

lemma L_psum_0: "L_psum f 0 = 0" and L_psum_Suc: "L_psum f (Suc m) = L_psum f m + f m"
  by (rule L_psum_zero[unfolded L_ops] L_psum_succ[unfolded L_ops])+

section \<open>The bridge theorem\<close>

text \<open>
  \<open>GRHBridge.nonvanishingElementary\<close>, as checked and ported, with the operations of the
  instances. The first two assumptions are the bodies of \<open>elem_power\<close> and \<open>elem_character\<close> of
  \<open>GRH_Statement.Bridge_Elementary\<close>, the next two say that \<open>F\<close> is the sum of the Dirichlet
  series where \<open>1 < re s\<close> and differentiable away from the pole; with these the statement is
  \<open>nonvanishing_elementary L_cre L_cim\<close>.
\<close>
theorem lean_nonvanishing_elementary:
  fixes P :: "nat \<Rightarrow> lcomplex \<Rightarrow> lcomplex" and \<chi> :: "nat \<Rightarrow> lcomplex" and F :: "lcomplex \<Rightarrow> lcomplex"
  assumes "(\<forall>k s t. P k (s + t) = P k s * P k t) \<and> (\<forall>k. P k 1 = of_nat k) \<and>
      (\<forall>k s. L_cim s = 0 \<longrightarrow> L_cim (P k s) = 0) \<and>
      (\<forall>k. \<exists>D. \<forall>e>0. \<exists>d>0. \<forall>h. L_nsq h < d \<longrightarrow>
         L_nsq (P k (0 + h) - P k 0 - D * h) \<le> e * L_nsq h)"
    and "0 < n \<and> \<chi> 1 = 1 \<and> (\<forall>a b. \<chi> (a * b) = \<chi> a * \<chi> b) \<and> (\<forall>a. \<chi> (a + n) = \<chi> a) \<and>
      (\<forall>a. \<chi> a = 0 \<longleftrightarrow> \<not> coprime a n)"
    and "\<And>s e. 1 < L_cre s \<Longrightarrow> 0 < e \<Longrightarrow>
      \<exists>N. \<forall>m\<ge>N. L_nsq (L_psum (\<lambda>k. \<chi> k * P k (- s)) m - F s) < e"
    and "\<And>s. (\<exists>k. coprime k n \<and> \<chi> k \<noteq> 1) \<or> s \<noteq> 1 \<Longrightarrow>
      \<exists>D. \<forall>e>0. \<exists>d>0. \<forall>h. L_nsq h < d \<longrightarrow> L_nsq (F (s + h) - F s - D * h) \<le> e * L_nsq h"
    and "1 < L_cre s + L_cre s"
    and "(\<exists>k. coprime k n \<and> \<chi> k \<noteq> 1) \<or> s \<noteq> 1"
  shows "F s \<noteq> 0"
proof
  assume "F s = 0"
  with assms show False
    unfolding L_nsq_eq' not_def One_nat_def
    by (rule L_nonvanishingElementary[unfolded L_ops, of P n \<chi> F s])
qed

end
