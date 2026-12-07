# Plan for the checker side of the bridge (2026-12-06)

From a read-only scoping of `Leanabelle/Port` (CIC_Bridge.thy, lean_port.ML, lean_setup.ML). Nothing in
it has been built yet. Complements `BRIDGE.md` (sections 4 and 7).

## Findings

- No change to `Port/` is needed: a type embedding is registered by `[lean_emb]` facts
  (`lean_port.ML:93-96`).
- Statements that are ported must avoid type classes, universe parameters, `¬`/`≠` (write `→ False`)
  and numerals (write `Nat.succ Nat.zero`). Hence `lean/Bridge/GRHPort.lean`: monomorphic wrappers
  (`radd`, `cmul`, `cre`, `nle`, ...), one theorem per needed fact, and
  `Port.GRHBridge.nonvanishingElementary`, the bridge theorem restated over the wrappers.
- `Lean_Port.define` cannot port Prop-valued definitions or `psum` (compiled recursion): the statement
  has them unfolded; `psum` is a constant with two `rfl` equations.
- The model of a chain link is a choice term (`Eps (λM. inv M env)`): every fact about the types for
  `ℝ`, `ℂ` must be a ported Lean theorem.
- `#port_cone_modules` writes only constants of imported modules: `GRHBridge` and `GRHPort` must be
  compiled and imported by the export file.

## Steps (HOL)

1. Theory `Lean_Numbers` on the last chain theory (no AFP): name the model (`lean_M`, `lean_inv`),
   `Lean_Setup.chain` for the connectives, memberships of `Real`, `Complex` in `sortV 1` and of
   `GRHPort.rzero`, `czero` in them (by `Lean_Port.eval_eq` + `inv_const_expr0`), `typedef lreal`,
   `typedef lcomplex`, `tyemb ... Rep_lreal` etc. declared `[lean_emb]`.
2. One `Lean_Port.port lean_inv [...]`: the wrappers as `Constant`, the facts as `Theorem`.
   `instantiation lreal :: archimedean_field`, `lcomplex :: field` with the ported constants as
   operations; `L_rofnat = of_nat` etc. by induction.
3. Port `GRHBridge.nonvanishingElementary` (found as `Port.GRHBridge.nonvanishingElementary`), rewrite
   with the operation equations, prove `ported: nonvanishing_elementary L_cre L_cim` by unfolding the
   definitions of `Bridge_Elementary`.
4. `Final/GRH_Lean.thy`: `interpretation L: lean_numbers L_cre L_cim`,
   `L.nonvanishing_if_ported[OF ported]`, the five theorems, the audit.

Steps 1-3 can be developed on a small cone (`#port_cone` of the roots below, base with
`lean_skip_proofs`), before the full chain exists.

## Roots of the export

`Port.GRHBridge.nonvanishingElementary` and every theorem of namespace `GRHPort` (the list is in
`lean/Bridge/GRHPort.lean`). The five theorems of `Main.lean` are no longer needed as roots.
