(*  Port of src/Statements.lean: the top-level statements, in terms of the AFP's
    Riemann zeta function and Dirichlet L-functions only.
    The definitions now live in session GRH_Statement (Statement/Statement_Defs.thy), together
    with the proof of Dirichlet_L_1 and the derivations of the five theorems from the core
    statement (Statement/Statement_Derivations.thy, Statement/GRH_Main.thy). This theory keeps
    the old name for the theories of the by-hand port that import it. *)
theory GRH_Statements
  imports GRH_Statement.Statement_Defs
begin

end
