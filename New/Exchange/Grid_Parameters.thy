(*  Port of New/Exchange/GridParameters.lean (statements).
    Index sets, signs, parameters of grids and triangles; gaps, interlacing and matching.

    The Boolean z selects the grid: V for False, Z for True; Lean z.toNat is of_bool z.
    Index types are subsets of the universal type index; functions on them are functions on index
    and equalities of such functions are stated pointwise on the index set. *)
theory Grid_Parameters
  imports Exchange_Prereqs
begin

text \<open>The value of an index \<open>IFin n\<close>, and the eliminator of pairs \<open>(l, b) : Fin _ \<times> Fin _\<close>.\<close>
definition fin_val :: "index \<Rightarrow> nat" where
  "fin_val y = (case y of IFin n \<Rightarrow> n | _ \<Rightarrow> undefined)"
definition fin_pair_elim :: "(nat \<Rightarrow> nat \<Rightarrow> 'a) \<Rightarrow> index \<Rightarrow> 'a" where
  "fin_pair_elim F y = (case y of IPair u v \<Rightarrow> F (fin_val u) (fin_val v) | _ \<Rightarrow> undefined)"

text \<open>Lean \<open>negIf d l = cond d (-l) l\<close>, for families of parameters.\<close>
definition neg_if :: "bool \<Rightarrow> (nat \<Rightarrow> hc_param) \<Rightarrow> nat \<Rightarrow> hc_param" where
  "neg_if e l = (if e then (\<lambda>\<tau> y. - l \<tau> y) else l)"

context grh_data
begin

text \<open>
  Lean \<open>Data.GridIndex z i j\<close>: the index set of the node \<open>(i, j)\<close>: of \<open>V\<^bsub>i,j\<^esub>\<close>, rank \<open>r + (i+j)t\<close>, for
  \<open>z\<close> false; of \<open>Z\<^bsub>j,i\<^esub>\<close>, rank \<open>r + 1 + i(t+1) + j(t-1)\<close>, for \<open>z\<close> true.
\<close>
definition grid_base :: "bool \<Rightarrow> index set" where
  "grid_base z = block_index row_index unit_index (of_bool z)"
definition grid_index :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> index set" where
  "grid_index z i j =
     block_index (block_index (grid_base z) (fin_index (t + of_bool z)) i) (fin_index (t - of_bool z)) j"

text \<open>
  Lean \<open>Data.gridNumber z : BlockIndex RowIndex Unit z.toNat \<simeq> Fin (r + z.toNat)\<close>: the numbering
  of the base index set: the given numbering on \<open>R\<close>, and \<open>r\<close> for the extra point.
\<close>
definition grid_number :: "bool \<Rightarrow> index \<Rightarrow> index" where
  "grid_number z y =
     (if z then (case y of IInl u \<Rightarrow> IFin (basis_number \<DD> u) | _ \<Rightarrow> IFin r)
      else IFin (basis_number \<DD> y))"

text \<open>
  Lean \<open>Data.gridBlockEquiv\<close>: a bijection listing the indices of node \<open>(i, j)\<close> of grid \<open>z\<close>:
  \<open>r + z\<close> base indices, \<open>i\<close> blocks of size \<open>t + z\<close>, \<open>j\<close> blocks of size \<open>t - z\<close>; the target is
  \<open>(Fin (r + z) \<oplus> Fin i \<times> Fin (t + z)) \<oplus> Fin j \<times> Fin (t - z)\<close>.
\<close>
definition grid_block_equiv :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> index \<Rightarrow> index" where
  "grid_block_equiv z i j =
     block_equiv_sum (block_index (grid_base z) (fin_index (t + of_bool z)) i) (fin_index (t - of_bool z))
       (sum_index (fin_index (r + of_bool z)) (prod_index (fin_index i) (fin_index (t + of_bool z))))
       (block_equiv_sum (grid_base z) (fin_index (t + of_bool z)) (fin_index (r + of_bool z))
          (grid_number z) i) j"

text \<open>
  Lean \<open>Data.entrySign_eq\<close>: the sign \<open>entrySign\<close> at \<open>(o, j, a)\<close> is \<open>-1\<close> if \<open>o + a + min(a - o, j)\<close>
  is odd and 1 otherwise, with truncated subtraction of natural numbers.
\<close>
lemma entry_sign_eq:
  "entry_sign o' j a' = (if (o' + a' + min (a' - o') j) mod 2 = 1 then -1 else 1)"
  sorry

text \<open>
  Lean \<open>Data.gridSigns z o i j\<close>: the signs at node \<open>(i, j)\<close> of grid \<open>z\<close> with offset \<open>o\<close>:
  \<open>entrySign o j\<close> on the \<open>r\<close> (in \<open>Z\<close>, \<open>r + 1\<close>) base indices, and \<open>+1\<close> on all added blocks.
\<close>
definition grid_signs :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> signs" where
  "grid_signs z o' i j y =
     sum_elim (sum_elim (\<lambda>u. entry_sign o' j (fin_val u + 1 - k)) (\<lambda>_. 1)) (\<lambda>_. 1)
       (grid_block_equiv z i j y)"

text \<open>
  Lean \<open>Data.gridParam z o i j \<tau>\<close>: doubled parameter at node \<open>(i, j)\<close>, offset \<open>o\<close>. \<open>V\<close>: \<open>\<varsigma>\<close>, blocks
  at \<open>w\<^sub>l\<close> (\<open>l \<le> i\<close>), \<open>-w\<^bsub>o+l\<^esub>\<close> (\<open>l \<le> j\<close>), lowered by \<open>\<onehalf>\<close> if \<open>i + j\<close> is odd. \<open>Z\<close>: \<open>\<varsigma> + \<onehalf>\<close>, blocks
  at \<open>w\<^sub>l\<close>, \<open>-w\<^bsub>o+l\<^esub>\<close>. Here \<open>\<varsigma>\<close> is \<open>row_parameter\<close> and \<open>w\<close> the weights of the data.
\<close>
definition grid_param :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> hc_param" where
  "grid_param z o' i j \<tau> y =
     (let v = sum_elim
                (sum_elim (\<lambda>u. 2 * row_parameter \<tau> (fin_val u))
                   (fin_pair_elim (\<lambda>l e. 2 * int (w (l + 1) \<tau>) + int t - 1 - 2 * int e)))
                (fin_pair_elim (\<lambda>l e. int t - 1 - 2 * (int (w (l + 1 + o') \<tau>) + of_bool z) - 2 * int e))
                (grid_block_equiv z i j y)
      in if z then v + 1 else if (j + i) mod 2 = 1 then v - 1 else v)"

text \<open>
  Lean \<open>Data.signsY j\<close>: the signs on the basis indices of \<open>Y\<^sub>j\<close>: \<open>-1\<close> exactly at the \<open>i\<close> in block
  \<open>R\<close> with \<open>num(i) - k - j\<close> non-negative and even, \<open>+1\<close> elsewhere.
\<close>
definition signs_Y :: "nat \<Rightarrow> signs" where
  "signs_Y j = grid_signs False 0 0 j"

text \<open>
  Lean \<open>Data.paramY j\<close>: doubled parameter of \<open>Y\<^sub>j\<close> at \<open>\<tau>\<close>: \<open>2\<varsigma>\<close> on block \<open>R\<close>,
  \<open>t - 1 - 2w\<^sub>l - 2b\<close> (\<open>0 \<le> b < t\<close>) on block \<open>l\<close>, all lowered by 1 when \<open>j\<close> is odd.
\<close>
definition param_Y :: "nat \<Rightarrow> nat \<Rightarrow> hc_param" where
  "param_Y j = grid_param False 0 0 j"

text \<open>
  Lean \<open>Data.gridWeight c l n \<tau>\<close> for a finite index type \<open>n\<close> (here a set \<open>A\<close>): the weight at \<open>\<tau>\<close>
  of the character \<open>gridChar\<close>: \<open>\<lfloor>|n|/2\<rfloor> - w\<^bsub>l+1\<^esub>(\<tau>)\<close> if \<open>c\<close> is true, \<open>\<lceil>|n|/2\<rceil> - w\<^bsub>l+1\<^esub>(\<tau>)\<close> if not.
\<close>
definition grid_weight :: "bool \<Rightarrow> nat \<Rightarrow> index set \<Rightarrow> nat \<Rightarrow> int" where
  "grid_weight c' l A \<tau> = int ((card A + of_bool (\<not> c')) div 2) - int (w (l + 1) \<tau>)"

text \<open>
  Lean \<open>Data.gridHarmonic o d c l z a b i j\<close>: the product over the infinite places of the chosen
  joint harmonics for the nodes \<open>(a, b)\<close>, \<open>(i, j)\<close> of grid \<open>z\<close>, weights \<open>gridWeight\<close>, parameters
  negated if \<open>d\<close> is true.
\<close>
definition grid_harmonic ::
  "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> place_poly" where
  "grid_harmonic o' e c' l z i' j' i j =
     joint_harmonic \<Phi> (grid_index z i' j') (grid_index z i j)
       (grid_weight c' l (grid_index z i' j')) (grid_weight c' l (grid_index z i j))
       (neg_if e (grid_param z o' i' j')) (neg_if e (grid_param z o' i j))
       (grid_signs z o' i' j') (grid_signs z o' i j)"

text \<open>
  Lean \<open>Data.card_gridIndex\<close>: the index set of the node \<open>(i, j)\<close> has \<open>r + 1 + i(t+1) + j(t-1)\<close>
  elements in the grid \<open>Z\<close> (\<open>z\<close> true) and \<open>r + jt + it\<close> elements in the grid \<open>V\<close> (\<open>z\<close> false).
\<close>
lemma card_grid_index:
  "card (grid_index z i j) = r + of_bool z + i * (t + of_bool z) + j * (t - of_bool z)"
  sorry

text \<open>Lean \<open>Data.card_neg_gridSigns_eq_sum\<close>.\<close>
lemma card_neg_grid_signs_eq_sum:
  "neg_count (grid_index z i j) (grid_signs z o' i j) =
     (\<Sum>l<r + of_bool z. if entry_sign o' j (l + 1 - k) = -1 then 1 else 0)"
  sorry

text \<open>
  Lean \<open>Data.card_neg_gridSigns\<close>: for offset 0, the number of signs \<open>-1\<close> at the node \<open>(i, j)\<close> is
  \<open>\<lfloor>(m - j + 1)/2\<rfloor>\<close> in the grid \<open>Z\<close> and \<open>\<lfloor>(m - j)/2\<rfloor>\<close> in the grid \<open>V\<close>, with \<open>m - j\<close> truncated at 0.
\<close>
lemma card_neg_grid_signs:
  "neg_count (grid_index z i j) (grid_signs z 0 i j) = (m - j + of_bool z) div 2"
  sorry

text \<open>
  Lean \<open>Data.gridSigns_zero\<close>: for offset 0, the signs of \<open>Z\<^bsub>0,0\<^esub>\<close> are those of \<open>Y\<^sub>0\<close> followed by
  \<open>+1\<close> on the extra index.
\<close>
lemma grid_signs_zero:
  assumes "y \<in> grid_index True 0 0"
  shows "grid_signs True 0 0 0 y = sum_elim (signs_Y 0) (\<lambda>_. 1) y"
  sorry

text \<open>
  Lean \<open>Data.gridDiagEquiv j : GridIndex false j j \<oplus> Unit \<simeq> GridIndex true j j\<close>: a bijection
  from the index set of \<open>V\<^bsub>j,j\<^esub>\<close> plus one point to that of \<open>Z\<^bsub>j,j\<^esub>\<close>: the identity for \<open>j = 0\<close>,
  otherwise chosen to keep signs, the point having sign \<open>(-1)\<^bsup>min(j,m)\<^esup>\<close>.
\<close>
definition grid_diag_equiv :: "nat \<Rightarrow> index \<Rightarrow> index" where
  "grid_diag_equiv j =
     (if j = 0 then (\<lambda>y. y)
      else (SOME e. bij_betw e (sum_index (grid_index False j j) unit_index) (grid_index True j j) \<and>
              (\<forall>y \<in> sum_index (grid_index False j j) unit_index.
                 grid_signs True 0 j j (e y) =
                 sum_elim (grid_signs False 0 j j) (\<lambda>_. (-1) ^ min j m) y)))"

text \<open>
  Lean \<open>Data.gridDiagEquiv_spec\<close>: for \<open>j \<le> m\<close> and offset 0, the signs of \<open>Z\<^bsub>j,j\<^esub>\<close> are, through the
  bijection \<open>gridDiagEquiv\<close>, those of \<open>V\<^bsub>j,j\<^esub>\<close> together with the sign \<open>(-1)\<^sup>j\<close> on the extra index.
\<close>
lemma grid_diag_equiv_spec:
  assumes "j \<le> m" "y \<in> grid_index True j j"
  shows "sum_elim (grid_signs False 0 j j) (\<lambda>_. (-1) ^ j)
           (inv_into (sum_index (grid_index False j j) unit_index) (grid_diag_equiv j) y) =
         grid_signs True 0 j j y"
  sorry

text \<open>Lean \<open>Data.card_gridIndex_mod_two\<close>.\<close>
lemma card_grid_index_mod_two:
  "card (grid_index z i j) mod 2 = (if z then 0 else (i + j + 1) mod 2)"
  sorry

text \<open>Lean \<open>Data.w_add_gap_le\<close>.\<close>
lemma w_add_gap_le:
  assumes "\<tau> \<in> \<Phi>" "i < j"
  shows "w i \<tau> + (if i + 1 < j then 2 else 1) * h \<le> w j \<tau>"
  sorry

text \<open>Lean \<open>Data.gridSigns_eq_one\<close>.\<close>
lemma grid_signs_eq_one:
  assumes "m \<le> j" "y \<in> grid_index z i j"
  shows "grid_signs z 0 i j y = 1"
  sorry

text \<open>
  Lean \<open>Data.hasGap_gridParam\<close>: if \<open>o = 0\<close> or \<open>i = 0\<close>, then at each infinite place \<open>\<tau>\<close> the
  doubled parameter \<open>gridParam\<close> at node \<open>(i, j)\<close> of grid \<open>z\<close>, offset \<open>o\<close>, is a Harish-Chandra
  parameter with gap \<open>h\<close> (\<open>HCParam.HasGap\<close>).
\<close>
lemma has_gap_grid_param:
  assumes "\<tau> \<in> \<Phi>" "o' = 0 \<or> i = 0"
  shows "has_gap (grid_index z i j) (grid_signs z o' i j) (grid_param z o' i j \<tau>) (real h)"
  sorry

text \<open>
  Lean \<open>Data.gridParam_interlace\<close>: at the node \<open>(m, m)\<close> the negated parameter of one grid and the
  parameter of the other interlace: for each integer \<open>x\<close> the numbers of entries above \<open>x\<close> differ
  by 0 or 1.
\<close>
lemma grid_param_interlace:
  fixes y :: int
  assumes "\<tau> \<in> \<Phi>"
  shows "int (card {j \<in> grid_index True m m. y < - grid_param True 0 m m \<tau> j}) -
         int (card {i \<in> grid_index False m m. y < grid_param False 0 m m \<tau> i}) \<in> {0..1}"
  sorry

text \<open>Lean \<open>Data.abs_gridParam_le\<close>.\<close>
lemma abs_grid_param_le:
  assumes "\<tau> \<in> \<Phi>" "i \<le> m" "j \<le> m" "y \<in> grid_index z i j"
  shows "\<bar>grid_param z 0 i j \<tau> y\<bar> \<le> int (nat \<lceil>20 * b\<rceil>)"
  sorry

text \<open>Lean \<open>Data.card_gridIndex_le\<close>.\<close>
lemma card_grid_index_le:
  assumes "i \<le> m \<and> j \<le> m"
  shows "card (grid_index z i j) \<le> 2 * n m"
  sorry

text \<open>Lean instance \<open>Nonempty (D.GridIndex z i j)\<close>.\<close>
lemma grid_index_nonempty: "grid_index z i j \<noteq> {}"
  sorry

text \<open>
  Lean \<open>Data.paramsCorrespond_grid\<close>: every step of either grid is an edge (\<open>ParamsCorrespond\<close>):
  from \<open>(i, j)\<close> to \<open>(i+1, j)\<close> with both parameters negated, or to \<open>(i, j+1)\<close> with them unchanged,
  provided the target indices \<open>i'\<close>, \<open>j'\<close> are at most \<open>m\<close> and \<open>o = 0\<close> or \<open>i' = 0\<close>.
\<close>
lemma params_correspond_grid:
  assumes "(c', l, i', j') = (if e then (z, i, i + 1, j) else (\<not> z, j + o', i, j + 1))"
    and "i' \<le> m" "j' \<le> m" "o' = 0 \<or> i' = 0"
  shows "params_correspond \<Phi> (grid_index z i j) (grid_index z i' j')
           (grid_weight c' l (grid_index z i j)) (grid_weight c' l (grid_index z i' j'))
           (neg_if e (grid_param z o' i j)) (neg_if e (grid_param z o' i' j'))
           (grid_signs z o' i j) (grid_signs z o' i' j')"
  sorry

text \<open>Lean \<open>Data.paramsCorrespond_first_arrow\<close>.\<close>
lemma params_correspond_first_arrow:
  fixes z :: bool and i :: nat
  defines "\<delta> \<equiv> (\<lambda>l \<tau>. int (card (grid_index z 0 l)) -
                    grid_weight (\<not> z) (0 + i) (grid_index z 0 l) \<tau>)"
  defines "P \<equiv> (\<lambda>o1 j1 o2 j2. params_correspond \<Phi> (grid_index z 0 j1) (grid_index z 0 j2)
                    (\<delta> j1) (\<delta> j2) (neg_if True (grid_param z o1 0 j1)) (neg_if True (grid_param z o2 0 j2))
                    (grid_signs z o1 0 j1) (grid_signs z o2 0 j2))"
  assumes "i + j < m"
  shows "P (i + 1) j i (j + 1) \<and> P i (j + 1) (i + 1) j"
  sorry

end

end
