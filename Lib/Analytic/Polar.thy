(*  Port of the definition IsPolar from Lib/Analytic/Landau/PolarLandau.lean. *)
theory Polar
  imports "../General/Quad_Twist"
begin

text \<open>
  Lean \<open>IsPolar E r\<close>: \<open>E\<close> is measurable and \<open>O(e\<^sup>v)\<close> on \<open>v \<ge> 0\<close>; the transform
  \<open>\<integral>\<^sub>0\<^sup>\<infinity> E(v) e\<^bsup>(1 - s) v\<^esup> dv\<close> continues from \<open>Re s > 2\<close> to a meromorphic \<open>\<Phi>\<close> with
  \<open>(s - 1) \<Phi>(s)\<close> analytic on \<open>Re s \<ge> 1\<close> and at most simple poles, of residue \<open>r \<rho>\<close>, in
  \<open>Re \<rho> > 0\<close>.
\<close>
definition is_polar :: "(real \<Rightarrow> real) \<Rightarrow> (complex \<Rightarrow> complex) \<Rightarrow> bool" where
  "is_polar E r \<longleftrightarrow>
     E \<in> borel_measurable borel \<and>
     (\<exists>C \<Phi>. \<Phi> meromorphic_on UNIV \<and>
        (\<forall>v\<ge>0. \<bar>E v\<bar> \<le> C * exp v) \<and>
        (\<forall>s. 2 < Re s \<longrightarrow>
           \<Phi> s = (LINT v:{0<..}|lborel. of_real (E v) * exp ((1 - s) * of_real v))) \<and>
        (\<lambda>s. (s - 1) * \<Phi> s) analytic_on {s. 1 \<le> Re s} \<and>
        (\<forall>\<rho>. 0 < Re \<rho> \<longrightarrow> ((\<lambda>z. (z - \<rho>) * \<Phi> z) \<longlongrightarrow> r \<rho>) (at \<rho>)))"

end
