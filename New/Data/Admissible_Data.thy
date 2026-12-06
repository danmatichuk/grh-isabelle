(*  Port of New/Data/AdmissibleData.lean, first part: the record of admissible data and the
    elementary names derived from it (ranks, weights, the prime sum, the error budget).

    Encoding of places. In Lean, \<Phi> = InfinitePlace E for E = K(\<zeta>), \<zeta> of order N\<^sub>1, and \<Phi> is
    identified with the group (\<int>/N\<^sub>1)\<^sup>\<times> (Lean: Parameters.placeMulEquiv; the place named by a is the
    embedding of E over K with \<zeta> \<mapsto> \<zeta>\<^sup>a). Here a place IS its class: a natural number in
    \<open>totatives (N\<^sub>1 s)\<close>, with multiplication modulo N\<^sub>1. Lean's \<open>placeClass (h : m \<bar> N\<^sub>1) \<sigma>\<close> is then
    reduction of \<sigma> modulo m, written with congruences. *)
theory Admissible_Data
  imports Parameters
begin

section \<open>Placeholders\<close>

text \<open>
  Placeholder for the constant \<open>C\<close> chosen from Lean's
  \<open>Parameters.exists_isJetConjugate_generator : \<exists>C : \<nat>, \<forall>s, \<dots>\<close> (New/Curve/ConjugateGenerator.lean),
  as a function of the parameters \<open>N\<^sub>0\<close>, \<open>d\<close>. To be replaced by \<open>SOME C. \<dots>\<close> once that statement
  is ported.
\<close>
consts jet_conjugate_const :: "nat \<Rightarrow> nat \<Rightarrow> nat"  (* DUPLICATE-OF: New/Curve/ConjugateGenerator.lean *)

section \<open>Quadratic integers\<close>

text \<open>
  The ring of integers \<open>\<O>\<^sub>K\<close> of \<open>K = \<rat>(\<surd>-d)\<close> for \<open>d \<equiv> 3 mod 4\<close>, as a subset of \<open>\<complex>\<close>:
  the numbers \<open>(u + v \<surd>-d) / 2\<close> with integers \<open>u \<equiv> v mod 2\<close>. (Lean: \<open>\<O> P.K\<close>, with \<open>star\<close> the
  complex conjugation.)
\<close>
definition quad_ints :: "nat \<Rightarrow> complex set" where
  "quad_ints d = {(of_int u + of_int v * \<i> * of_real (sqrt (real d))) / 2 | u v :: int. even (u - v)}"

text \<open>The complex primitive \<open>n\<close>-th roots of unity (Mathlib \<open>primitiveRoots n \<complex>\<close>).\<close>
definition primitive_roots :: "nat \<Rightarrow> complex set" where
  "primitive_roots n = {w. w ^ n = 1 \<and> (\<forall>k. 0 < k \<and> k < n \<longrightarrow> w ^ k \<noteq> 1)}"

section \<open>Places as residue classes\<close>

context grh_parameters
begin

text \<open>Lean \<open>Parameters.\<Phi> s\<close>: the set of infinite places of \<open>E\<close>, as classes modulo \<open>N\<^sub>1\<close>.\<close>
definition places :: "nat \<Rightarrow> nat set" where
  "places s = totatives (N\<^sub>1 s)"

text \<open>The group law on places (Lean: the \<open>CommGroup\<close> instance on \<open>P.\<Phi> s\<close>).\<close>
definition place_mult :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "place_mult s \<sigma> \<tau> = (\<sigma> * \<tau>) mod N\<^sub>1 s"

text \<open>
  Lean \<open>Parameters.placeOfInt s \<nu>\<close>: the place named by the class of the integer \<open>\<nu>\<close> modulo \<open>N\<^sub>1\<close>
  if \<open>\<nu>\<close> is prime to \<open>N\<^sub>1\<close>, and the identity place otherwise.
\<close>
definition place_of_int :: "nat \<Rightarrow> int \<Rightarrow> nat" where
  "place_of_int s \<nu> = (if coprime \<nu> (int (N\<^sub>1 s)) then nat (\<nu> mod int (N\<^sub>1 s)) else 1)"

text \<open>
  Lean \<open>Parameters.c\<close>: the constant
  \<open>C + 2d + 6 + N\<^sub>0 + |chowla_selberg_const d| + \<Sum>\<^sub>\<xi> |log |P\<^sub>0'(\<xi>)||\<close>, with \<open>\<xi>\<close> over the roots of the
  cyclotomic polynomial \<open>P\<^sub>0\<close> of order \<open>N\<^sub>0\<close>. Here \<open>P\<^sub>0'(\<xi>)\<close> is written as the product of
  \<open>\<xi> - \<xi>'\<close> over the other primitive roots \<open>\<xi>'\<close>.
\<close>
definition c :: real where
  "c = real (jet_conjugate_const N\<^sub>0 d) + (2 * real d + 6) +
       (real N\<^sub>0 + \<bar>chowla_selberg_const d\<bar> +
        (\<Sum>w \<in> primitive_roots N\<^sub>0. \<bar>ln (norm (\<Prod>w' \<in> primitive_roots N\<^sub>0 - {w}. w - w'))\<bar>))"

end

section \<open>Admissible data\<close>

text \<open>
  Lean structure \<open>Data P\<close>. Admissible data: scales \<open>x, x\<^sub>1, b\<close> (stored as logarithms); exponent
  \<open>s\<close> and numbers \<open>m, r\<close>; thick places with a three-term condition; primes \<open>g\<^sub>0 \<noteq> g\<^sub>1\<close> and an
  integer of \<open>K\<close> of norm \<open>g\<^sub>0 g\<^sub>1\<close>; existence of primes \<open>\<equiv> 1 mod M\<^sub>\<omega>\<^sup>2\<close> in short windows.
  The pair \<open>g : Fin 2 \<rightarrow> \<nat>\<close> is a function on naturals used at \<open>0\<close> and \<open>1\<close> only.
\<close>
locale grh_data = grh_parameters +
  fixes logX logB logX\<^sub>1 :: real
    and s m r :: nat
    and thick :: "nat set"
    and g :: "nat \<Rightarrow> nat"
    and piG :: complex
  assumes s_le: "real s \<le> 32 * logX"
    and thick_subset: "thick \<subseteq> places s"
    and piG_mem: "piG \<in> quad_ints d"
    and scale: "10 ^ 12 * c \<le> ln logB" "100 * ln logB \<le> logX" "10 ^ 6 * logX \<le> logX\<^sub>1"
      "10 ^ 6 * logX\<^sub>1 \<le> logB" "6 * ln logX\<^sub>1 \<le> ln logB"
    and m_mem: "real m \<in> {exp (logX / 2) .. 2 * exp (logX / 2)}"
    and r_mem: "real r \<in> {exp (5 * logX) .. 3 * exp (5 * logX)}"
    and m_pow: "\<exists>e. m = 2 ^ (e + 1) \<and> s = (e + 1) * 22"
    and r_pow: "\<exists>e. r = 3 ^ (e + 1)"
    and thick_eq_neg_one_mod:
      "\<And>m' \<sigma>. m' dvd N\<^sub>1 s \<Longrightarrow> m' dvd N\<^sub>0 * 3 ^ (floorlog 3 s - 1 + 5) \<Longrightarrow> \<sigma> \<in> thick \<Longrightarrow>
         [int \<sigma> = -1] (mod int m')"
    and three_term:
      "\<And>i j \<sigma> \<tau> \<rho>. 0 < i \<Longrightarrow> i < j \<Longrightarrow> j \<le> 324 * s \<Longrightarrow> \<sigma> \<in> thick \<Longrightarrow> \<tau> \<in> thick \<Longrightarrow> \<rho> \<in> thick \<Longrightarrow>
         [\<tau> ^ j * \<sigma> ^ i = \<rho> ^ i * \<sigma> ^ j] (mod 2 ^ (s + 1)) \<Longrightarrow> [\<tau> = \<sigma>] (mod 2 ^ (s + 1))"
    and g_prime: "\<And>i. i < 2 \<Longrightarrow> prime (g i)"
    and g_modEq_one: "\<And>i. i < 2 \<Longrightarrow> [g i = 1] (mod N\<^sub>1 s * d)"
    and dvd_g_sub_one: "\<And>i. i < 2 \<Longrightarrow> M\<omega> s ^ 2 dvd g i - 1"
    and g_injective: "g 0 \<noteq> g 1"
    and g_mem: "\<And>i. i < 2 \<Longrightarrow> real (g i) \<in> {exp logB ^ 10 .. exp logB ^ 11}"
    and norm_piG: "piG * cnj piG = of_nat (g 0 * g 1)"
    and exists_prime_window:
      "\<And>U. U \<in> {100 * logB .. 2 ^ s} \<Longrightarrow>
         \<exists>p. prime p \<and> [p = 1] (mod M\<omega> s ^ 2) \<and> ln (real p) \<in> {U .. U + sqrt logB}"
begin

text \<open>Lean \<open>Data.x\<close>, \<open>Data.x\<^sub>1\<close>, \<open>Data.b\<close>: the scales, stored through their logarithms.\<close>
definition x :: real where "x = exp logX"
definition x\<^sub>1 :: real where "x\<^sub>1 = exp logX\<^sub>1"
definition b :: real where "b = exp logB"

text \<open>Lean \<open>Data.\<Phi>\<close>: the infinite places of \<open>E\<close>, for the exponent \<open>s\<close> of the data.\<close>
abbreviation \<Phi> :: "nat set" where "\<Phi> \<equiv> places s"

text \<open>Lean \<open>Data.N\<^sub>1\<close>.\<close>
abbreviation N\<^sub>1' :: nat where "N\<^sub>1' \<equiv> N\<^sub>1 s"

text \<open>Lean \<open>Data.f\<close>: the number of infinite places of \<open>E\<close>.\<close>
definition f :: nat where "f = card \<Phi>"

text \<open>Lean \<open>Data.cycloConductor\<close>: the number \<open>N\<^sub>1 d\<close>.\<close>
definition cyclo_conductor :: nat where "cyclo_conductor = N\<^sub>1' * d"

text \<open>Lean \<open>Data.k\<close>: the rank \<open>k = r - m + 1\<close> (truncated subtraction).\<close>
definition k :: nat where "k = r + 1 - m"

text \<open>Lean \<open>Data.t\<close>: \<open>t = 5 r\<close>.\<close>
definition t :: nat where "t = 5 * r"

text \<open>Lean \<open>Data.roundUp y\<close>: the least natural multiple of \<open>N\<^sub>1\<close> that is at least \<open>y\<close> (0 if \<open>y \<le> 0\<close>).\<close>
definition round_up :: "real \<Rightarrow> nat" where "round_up y = N\<^sub>1' * nat \<lceil>y / real N\<^sub>1'\<rceil>"

text \<open>Lean \<open>Data.h\<^sub>2\<close>: \<open>h\<^sub>2 = r\<^sup>8\<close>, half of the gap between successive weights.\<close>
definition h\<^sub>2 :: nat where "h\<^sub>2 = r ^ 8"

text \<open>Lean \<open>Data.h\<close>: the gap \<open>h = 2 h\<^sub>2\<close>.\<close>
definition h :: nat where "h = 2 * h\<^sub>2"

text \<open>Lean \<open>Data.reducedHalfGap\<close>: \<open>h\<^sub>2 - \<lfloor>(t + 1) / 2\<rfloor>\<close> (truncated subtraction).\<close>
definition reduced_half_gap :: nat where "reduced_half_gap = h\<^sub>2 - (t + 1) div 2"

text \<open>Lean \<open>Data.a\<close>: the least multiple of \<open>N\<^sub>1\<close> that is at least \<open>x b\<close>.\<close>
definition a :: nat where "a = round_up (x * b)"

text \<open>Lean \<open>Data.b\<^sub>1\<close>: the least multiple of \<open>N\<^sub>1\<close> that is at least \<open>a / x\<close>.\<close>
definition b\<^sub>1 :: nat where "b\<^sub>1 = round_up (real a / x)"

text \<open>Lean \<open>Data.b\<^sub>2\<close>: the least multiple of \<open>N\<^sub>1\<close> that is at least \<open>a / x\<^sub>1\<close>.\<close>
definition b\<^sub>2 :: nat where "b\<^sub>2 = round_up (real a / x\<^sub>1)"

text \<open>Lean \<open>Data.placeOfInt j\<close>.\<close>
abbreviation place_of_int' :: "int \<Rightarrow> nat" where "place_of_int' \<equiv> place_of_int s"

text \<open>The group law on \<open>\<Phi>\<close>.\<close>
abbreviation pmult :: "nat \<Rightarrow> nat \<Rightarrow> nat" (infixl \<open>\<otimes>\<^sub>p\<close> 70) where "pmult \<equiv> place_mult s"

text \<open>Lean \<open>Data.n j\<close>: the rank \<open>n\<^sub>j = k + j (t + 1)\<close>.\<close>
definition n :: "nat \<Rightarrow> nat" where "n j = k + j * (t + 1)"

text \<open>Lean \<open>Data.posRank j\<close>: \<open>k + j - 1\<close>, the number of positive basis vectors of \<open>W\<^sub>j\<close>.\<close>
definition pos_rank :: "nat \<Rightarrow> nat" where "pos_rank j = k + j - 1"

text \<open>Lean \<open>Data.gProd\<close>: the product \<open>g = g\<^sub>0 g\<^sub>1\<close> of the two primes of the data.\<close>
definition g_prod :: nat where "g_prod = g 0 * g 1"

text \<open>
  Lean \<open>Data.tops\<close>: the infinite places of \<open>E\<close> whose class in \<open>(\<int>/N\<^sub>1)\<^sup>\<times>\<close> is congruent to 1
  modulo \<open>N\<^sub>0\<close>.
\<close>
definition tops :: "nat set" where "tops = {\<tau> \<in> \<Phi>. [\<tau> = 1] (mod N\<^sub>0)}"

text \<open>
  Lean \<open>Data.w j \<sigma>\<close>: the weight \<open>w\<^sub>j(\<sigma>) = w\<^sub>j\<^sup>-(\<sigma>) + h\<^sub>2\<close>, with \<open>w\<^sub>j\<^sup>-(\<sigma>) = b\<^sub>1 + j h\<close> if \<open>\<sigma>\<close> is thick
  and \<open>b\<^sub>2 + j h\<close> if not.
\<close>
definition w :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "w j \<sigma> = (if \<sigma> \<in> thick then b\<^sub>1 else b\<^sub>2) + j * h + h\<^sub>2"

text \<open>
  Lean \<open>Data.nominalWeight \<sigma>\<close>: the real weight, \<open>a / x\<close> if \<open>\<sigma>\<close> is thick and \<open>a / x\<^sub>1\<close> otherwise.
\<close>
definition nominal_weight :: "nat \<Rightarrow> real" where
  "nominal_weight \<sigma> = real a / (if \<sigma> \<in> thick then x else x\<^sub>1)"

text \<open>
  Lean \<open>Data.primeSum y \<sigma>\<close>: the sum over \<open>1 \<le> \<nu> \<le> a\<close> of
  \<open>\<Lambda>(\<nu>) (1 - (\<nu>/d)) max (y/\<nu> - w(-\<nu> \<cdot> \<sigma>)) 0\<close>, with \<open>w\<close> the nominal weight.
\<close>
definition prime_sum :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "prime_sum y \<sigma> =
     (\<Sum>\<nu> = 1..a. lambda_class d 1 \<nu> *
        max (y / real \<nu> - nominal_weight (place_of_int' (- int \<nu>) \<otimes>\<^sub>p \<sigma>)) 0)"

text \<open>Lean \<open>Data.budget\<close>: the error budget \<open>f a (log b)\<^sup>3\<close>.\<close>
definition budget :: real where "budget = real f * real a * logB ^ 3"

end

end
