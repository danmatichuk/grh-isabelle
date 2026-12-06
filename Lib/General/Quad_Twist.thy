(*  Port of the analytic definitions at the top of Lib/General/NumberTheory/QuadField.lean:
    chiK, quadTwist, entireL, chowlaSelbergConst, PrimeSevenModEight. *)
theory Quad_Twist
  imports "../../GRH_Statements"
begin

text \<open>Lean \<open>chiK d\<close>: the Legendre symbol \<open>(\<cdot>/d)\<close> as a function on naturals.\<close>
definition chiK :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "chiK d \<nu> = Legendre (int \<nu>) (int d)"

text \<open>
  Lean \<open>quadTwist \<chi> d\<close>: for a character \<open>\<chi>\<close> mod \<open>N\<close> and a prime \<open>d\<close>, the character mod \<open>N * d\<close>
  that is the product of \<open>\<chi>\<close> and the Legendre symbol \<open>(\<cdot>/d)\<close>.
\<close>
definition quad_twist :: "(nat \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "quad_twist \<chi> d = (\<lambda>k. \<chi> k * of_int (chiK d k))"

text \<open>
  Lean \<open>entireL \<chi>\<close>: the entire function equal to \<open>L(s, \<chi>)\<close> if \<open>\<chi>\<close> is not principal, and to
  the continuation of \<open>(s - 1) L(s, \<chi>)\<close> if \<open>\<chi>\<close> is principal (Mathlib's
  \<open>LFunctionTrivChar\<^sub>1\<close>, with value \<open>\<Prod>p | n. (1 - p\<inverse>)\<close> at \<open>s = 1\<close>).
  The modulus is an explicit argument.
\<close>
definition entire_L :: "nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> complex \<Rightarrow> complex" where
  "entire_L n \<chi> =
     (if \<chi> = principal_dchar n then
        (\<lambda>s. if s = 1 then (\<Prod>p | prime p \<and> p dvd n. 1 - inverse (of_nat p))
              else (s - 1) * Dirichlet_L n \<chi> s)
      else Dirichlet_L n \<chi>)"

text \<open>The logarithmic derivative (Mathlib \<open>logDeriv\<close>).\<close>
definition log_deriv :: "(complex \<Rightarrow> complex) \<Rightarrow> complex \<Rightarrow> complex" where
  "log_deriv f s = deriv f s / f s"

text \<open>
  Lean \<open>chowlaSelbergConst d\<close>: for an odd prime \<open>d\<close>, the number \<open>\<gamma> - Re L'/L(1, \<chi>)\<close>, with \<open>\<gamma>\<close>
  Euler's constant and \<open>\<chi>\<close> the Legendre symbol modulo \<open>d\<close>.
\<close>
definition chowla_selberg_const :: "nat \<Rightarrow> real" where
  "chowla_selberg_const d =
     euler_mascheroni - Re (log_deriv (entire_L d (quad_twist (principal_dchar 1) d)) 1)"

text \<open>Lean class \<open>PrimeSevenModEight d\<close>.\<close>
definition prime_seven_mod_eight :: "nat \<Rightarrow> bool" where
  "prime_seven_mod_eight d \<longleftrightarrow> prime d \<and> d mod 8 = 7"

end
