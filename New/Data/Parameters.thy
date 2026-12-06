(*  Port of the elementary part of New/Data/Different.lean: the structure Parameters and the
    numbers derived from it. The fields K, E and their places are ported separately. *)
theory Parameters
  imports "../Endgame/Prime_Error" "HOL-Library.Log_Nat"
begin

text \<open>
  Lean \<open>towerDeg s\<close>: the natural number \<open>3\<^sup>c 2\<^sup>s\<close> with \<open>c = \<lfloor>log\<^sub>3 s\<rfloor> + 5\<close> (\<open>c = 5\<close> for \<open>s = 0\<close>).
\<close>
definition tower_deg :: "nat \<Rightarrow> nat" where
  "tower_deg s = 3 ^ (floorlog 3 s - 1 + 5) * 2 ^ s"

text \<open>
  Lean structure \<open>Parameters\<close>: a positive multiple \<open>N\<^sub>0\<close> of 18480 and a prime
  \<open>d \<equiv> N\<^sub>0/2 - 1 mod N\<^sub>0\<close> (stated as: \<open>N\<^sub>0\<close> divides \<open>2 (d + 1)\<close>, not \<open>d + 1\<close>).
\<close>
locale grh_parameters =
  fixes N\<^sub>0 d :: nat
  assumes dvd_N\<^sub>0: "18480 dvd N\<^sub>0"
    and d_prime: "prime d"
    and d_congr: "N\<^sub>0 dvd 2 * (d + 1)" "\<not> N\<^sub>0 dvd d + 1"
begin

lemma N\<^sub>0_pos: "N\<^sub>0 > 0"
  sorry

lemma prime_seven_mod_eight_d: "prime_seven_mod_eight d"
  sorry

text \<open>Lean \<open>Parameters.N\<^sub>1\<close>: the natural number \<open>N\<^sub>1 = 3\<^sup>c 2\<^sup>s N\<^sub>0\<close>.\<close>
definition N\<^sub>1 :: "nat \<Rightarrow> nat" where
  "N\<^sub>1 s = N\<^sub>0 * tower_deg s"

text \<open>Lean \<open>Parameters.M\<omega>\<close>: the natural number \<open>M\<^sub>\<omega> = (N\<^sub>0 d)\<^bsup>s+6\<^esup>\<close>.\<close>
definition M\<omega> :: "nat \<Rightarrow> nat" where
  "M\<omega> s = (N\<^sub>0 * d) ^ (s + 6)"

lemma dvd_norm_c\<^sub>0:
  assumes "prime p" "p dvd N\<^sub>1 s"
  shows "p dvd (d + 1) div 4"
  sorry

lemma lt_d: "64 < d"
  sorry

lemma chiK_eq_one_of_dvd:
  assumes "prime p" "p dvd N\<^sub>1 s"
  shows "chiK d p = 1"
  sorry

lemma thirteen_le_of_chiK_ne_one:
  assumes "prime p" "chiK d p \<noteq> 1"
  shows "13 \<le> p"
  sorry

lemma N\<^sub>1_mul_d_dvd_M\<omega>: "N\<^sub>1 s * d dvd M\<omega> s"
  sorry

lemma coprime_N\<^sub>1_d: "coprime (N\<^sub>1 s) d"
  sorry

end

end
