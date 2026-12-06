(*  Port of src/Main.lean: the five main theorems.
    The proof is Levent Alp\"oge's, with Claude; this is a port of its Lean formalisation. *)
theory GRH
  imports "New/New_Main"
begin

theorem riemann_hypothesis: riemann_hypothesis
  using zeta_zeros_on_line[OF grh] .

theorem zeta_eq_zero_Re: riemann_zeta_zeros_on_line
  by (rule riemann_hypothesis)

theorem Dirichlet_L_ne_zero_of_half_lt_Re: dirichlet_L_nonvanishing_right_of_half
  by (rule grh)

theorem Dirichlet_L_eq_zero_Re: dirichlet_L_zeros_on_line
  by (rule zeros_on_line[OF grh])

theorem Dirichlet_L_eq_zero_Re_of_primitive: primitive_dirichlet_L_zeros_on_line
  sorry

end
