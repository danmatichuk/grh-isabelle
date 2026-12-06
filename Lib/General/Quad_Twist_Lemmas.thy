(*  Port of the lemmas about chiK, quadTwist, entireL, chowlaSelbergConst in
    Lib/General/NumberTheory/QuadField.lean (the definitions are in Quad_Twist; the number-field
    part of that Lean file, about QuadField, is ported elsewhere). *)
theory Quad_Twist_Lemmas
  imports Quad_Twist
begin

text \<open>
  Lean \<open>chiK_eq_legendreSym\<close>: for a prime \<open>d\<close> and a natural number \<open>n\<close>, \<open>chiK d n\<close> is the
  Legendre symbol \<open>(n/d)\<close>. (In Lean \<open>chiK d\<close> is the quadratic character of \<open>\<int>/d\<close>; here it is
  defined through \<^const>\<open>Legendre\<close>, so the statement holds by definition.)
\<close>
lemma chiK_eq_legendre_sym:
  assumes "prime d"
  shows "chiK d n = Legendre (int n) (int d)"
  by (simp add: chiK_def)

end
