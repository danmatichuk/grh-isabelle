(*  Port of New/Endgame/PrimeError.lean (statements). *)
theory Prime_Error
  imports "../../Lib/Analytic/Polar"
begin

text \<open>
  Lean \<open>lambdaClass d M \<nu>\<close>: the weight \<open>\<lambda>(\<nu>) = \<Lambda>(\<nu>) (1 - (\<nu>/d))\<close> for \<open>\<nu> \<equiv> 1 mod M\<close>, and \<open>0\<close>
  otherwise.
\<close>
definition lambda_class :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "lambda_class d M \<nu> = (if [\<nu> = 1] (mod M) then mangoldt \<nu> else 0) * (1 - of_int (chiK d \<nu>))"

text \<open>Lean \<open>lambdaSum d M r y\<close>: the sum \<open>y\<^bsup>-r\<^esup> \<Sum>\<^bsub>1\<le>\<nu>\<le>y\<^esub> \<lambda>(\<nu>) \<nu>\<^bsup>r-1\<^esup>\<close>.\<close>
definition lambda_sum :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real" where
  "lambda_sum d M r y = (\<Sum>k = 1..nat \<lfloor>y\<rfloor>. lambda_class d M k / of_nat k * of_nat k ^ r) / y ^ r"

text \<open>
  Lean \<open>logDerivMean d M s\<close>: \<open>\<phi>(M)\<inverse> (\<Sum>\<^sub>\<xi> (L\<^sup>~'/L\<^sup>~(s, \<xi>\<cdot>(\<cdot>/d)) - L\<^sup>~'/L\<^sup>~(s, \<xi>)) - 1)\<close>, summed over the
  characters \<open>\<xi>\<close> mod \<open>M\<close>, where \<open>L\<^sup>~\<close> is \<^const>\<open>entire_L\<close>.
\<close>
definition log_deriv_mean :: "nat \<Rightarrow> nat \<Rightarrow> complex \<Rightarrow> complex" where
  "log_deriv_mean d M s =
     ((\<Sum>\<xi>\<in>dirichlet_characters M.
         log_deriv (entire_L (M * d) (quad_twist \<xi> d)) s - log_deriv (entire_L M \<xi>) s) - 1) /
     of_nat (totient M)"

text \<open>
  Lean \<open>primeError d M x\<close>: the remainder
  \<open>R\<^sub>M(x) = \<Sum>\<^bsub>\<nu>\<le>x\<^esub> \<lambda>(\<nu>) (1/\<nu> - 1/x) - log x / \<phi>(M) - Re log_deriv_mean(1)\<close>.
\<close>
definition prime_error :: "nat \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real" where
  "prime_error d M x =
     lambda_sum d M 0 x - lambda_sum d M 1 x - ln x / of_nat (totient M) - Re (log_deriv_mean d M 1)"

lemma lambda_class_nonneg_and_abs_le:
  "0 \<le> lambda_class d M \<nu> \<and> \<bar>lambda_class d M \<nu>\<bar> \<le> 2 * of_nat \<nu>"
  sorry

lemma abs_lambda_sum_exp_le: "\<bar>lambda_sum d M r (exp v)\<bar> \<le> 2 * exp v"
  sorry

lemma re_log_deriv_mean_one:
  assumes "prime d"
  shows "Re (log_deriv_mean d 1 1) = -1 - chowla_selberg_const d"
  sorry

lemma prime_error_eq_sum:
  fixes A :: nat and z :: real
  assumes "prime d" "M > 0" "0 < z" "z \<le> of_nat A"
  shows "prime_error d M z =
           (\<Sum>\<nu> = 1..A. lambda_class d M \<nu> * max (of_nat A / of_nat \<nu> - of_nat A / z) 0 / of_nat A)
           - ln z / of_nat (totient M) - Re (log_deriv_mean d M 1)"
  sorry

text \<open>
  For a prime \<open>d \<equiv> 7 mod 8\<close> prime to \<open>M\<close>, \<open>v \<mapsto> R\<^sub>M(e\<^sup>v)\<close> is polar with residue at \<open>s\<close> equal to
  \<open>\<Sum>\<^sub>\<xi> (ord\<^sub>s L\<^sup>~(\<xi>) - ord\<^sub>s L\<^sup>~(\<xi>(\<cdot>/d))) / (\<phi>(M) s (1 - s))\<close>.
\<close>
lemma is_polar_prime_error:
  assumes "prime d" "M > 0" "d mod 8 = 7" "coprime M d"
  shows "is_polar (\<lambda>v. prime_error d M (exp v))
           (\<lambda>s. (\<Sum>\<xi>\<in>dirichlet_characters M.
                    of_int (zorder (entire_L M \<xi>) s) -
                    of_int (zorder (entire_L (M * d) (quad_twist \<xi> d)) s))
                 / of_nat (totient M) / (s * (1 - s)))"
  sorry

end
