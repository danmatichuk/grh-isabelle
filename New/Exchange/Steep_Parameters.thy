(*  Port of New/Exchange/SteepParameters.lean (statements).
    The chosen parameters satisfy the steepness hypothesis of the Laplace-method lemma. *)
theory Steep_Parameters
  imports Grid_Parameters
begin

text \<open>
  Lean \<open>Data.exists_isSteep\<close>: for either grid \<open>z\<close>, one ordering \<open>e\<close> of the indices (a bijection
  from \<open>InitIndex 0 \<oplus> Fin (2\<varrho> + 2 + z)\<close> to the index set of the node \<open>(0, 0)\<close>) gives the signs and
  parameter of the node \<open>(0, 0)\<close>, offset 0, the shape \<open>IsSteep\<close> with bound \<open>w\<^sub>0(\<tau>)\<close> at every
  infinite place \<open>\<tau>\<close>.
\<close>
lemma (in grh_data) exists_is_steep:
  "\<exists>e. bij_betw e (sum_index (init_index 0) (fin_index (2 * \<rho> + 2 + of_bool z))) (grid_index z 0 0) \<and>
       (\<forall>\<tau>\<in>\<Phi>. is_steep (grid_index z 0 0) (grid_signs z 0 0 0) (init_index 0) (2 * \<rho> + 2 + of_bool z)
                 (grid_param z 0 0 0 \<tau>) (real (w 0 \<tau>)) e)"
  sorry

end
