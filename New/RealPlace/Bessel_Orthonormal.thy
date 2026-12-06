(*  Port of New/RealPlace/BesselOrthonormal.lean (statements only).

    This file: the coordinates of the full function of a Bessel system are orthonormal. *)
theory Bessel_Orthonormal
  imports RealPlace_Bessel_Prereqs
begin

text \<open>Lean \<open>BesselSystem.orthonormal\<close>: the coordinates \<open>W\<^sub>i\<close> of the full function of a Bessel
  system are orthonormal in \<open>L\<^sup>2(\<UU>\<backslash>G\<^sub>1)\<close>: the integral of \<open>W\<^sub>i\<close> times the conjugate of \<open>W\<^sub>j\<close> is
  \<open>\<delta>\<^sub>i\<^sub>j\<close>. (\<open>bessel_system\<close> is the placeholder of RealPlace_Bessel_Prereqs for the structure
  \<open>BesselSystem\<close> of New/Filling/BesselSystem.lean; \<open>I\<close>, \<open>W\<close> are its fields.)\<close>
lemma bessel_system_orthonormal:
  fixes \<SS> :: "'k::finite shape"
    and W :: "side \<Rightarrow> ('k bessel_index \<Rightarrow> 'k bessel_index \<Rightarrow> complex) \<Rightarrow> 'i \<Rightarrow> complex"
  assumes "bessel_system \<SS> b f I W deg" and "i \<in> I" and "j \<in> I"
  shows "(\<integral>y. W Full y i * cnj (W Full y j) \<partial>bessel_quot_measure \<SS>) = (if i = j then 1 else 0)"
  sorry

end
