import Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology
import SplitTools

/-! Re-proof of `ellAdicCohom.isCrystalline_and_linearFrob_rel`
(src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean) split into smaller
declarations. -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open SplitTools

namespace Split.CrysFrobTools

open Lean Elab Tactic Meta

/-- The variables of the context that the terms `es` depend on, through types and values. -/
def usedFVars (es : Array Expr) : MetaM FVarIdSet := do
  let lctx ← getLCtx
  let mut seen : FVarIdSet := {}
  let mut todo := es
  while !todo.isEmpty do
    let e ← instantiateMVars todo.back!
    todo := todo.pop
    for fv in (collectFVars {} e).fvarIds do
      unless seen.contains fv do
        seen := seen.insert fv
        if let some ld := lctx.find? fv then
          todo := todo.push ld.type
          if let some v := ld.value? then todo := todo.push v
  pure seen

/-- The context in which every hypothesis among `used` (not a local definition, not a class
instance) whose type has more than `bound` distinct subterms has as its type a reducible top-level
definition `<declaration>.ty_<name>` applied to the context it uses. Statements closed over this
context mention the constant and not the type written out. A definition made earlier for the same
type is used again. -/
def foldedLCtx (d : Name) (bound : Nat) (used : FVarIdSet) : MetaM LocalContext := do
  let insts ← getLocalInstances
  let mut lctx ← getLCtx
  for ld in (← getLCtx) do
    if ld.isImplementationDetail || ld.isLet || !used.contains ld.fvarId then continue
    let ty ← instantiateMVars ld.type
    if ty.hasExprMVar then continue
    if SplitTools.dagSize ty ≤ bound then continue
    if (← isClass? ty).isSome then continue
    let c ← withLCtx lctx insts do
      let r ← Closure.mkValueTypeClosure (← inferType ty) ty (zetaDelta := true)
      let base := d ++ Name.mkSimple ("ty_" ++ ld.userName.eraseMacroScopes.toString)
      let mut name := base
      let mut i := 1
      let mut reuse := false
      while (← getEnv).contains name do
        if let some (.defnInfo dv) := (← getEnv).find? name then
          if dv.value == r.value && dv.type == r.type
              && dv.levelParams == r.levelParams.toList then
            reuse := true
            break
        i := i + 1
        name := base.appendIndexAfter i
      unless reuse do
        addDecl <| .defnDecl <| mkDefinitionValEx name r.levelParams.toList r.type r.value
          .abbrev .safe [name]
        setReducibleAttribute name
      pure (mkAppN (mkConst name r.levelArgs.toList) r.exprArgs)
    lctx := lctx.modifyLocalDecl ld.fvarId (·.setType c)
  pure lctx

/-- The bound on the size of the types of the hypotheses in the statements made by `lift_let` and
`part`. -/
def typeBound : Nat := 100

/-- The size above which a proof inside the proof of a `part` becomes a theorem of its own. -/
def proofBound : Nat := 3000

/-- The term `v : ty` closed over the context it uses, the types of the hypotheses in `outer`
folded (`foldedLCtx`) and the local definitions replaced by their values. -/
def foldedClosure (d : Name) (outer : FVarIdSet) (ty v : Expr) :
    MetaM Closure.MkValueTypeClosureResult := do
  let used := (← usedFVars #[ty, v]).filter fun fv => outer.contains fv
  let lctx ← foldedLCtx d typeBound used
  withLCtx lctx (← getLocalInstances) do Closure.mkValueTypeClosure ty v (zetaDelta := true)

/-- The variables of the context. -/
def ctxFVars : MetaM FVarIdSet := do
  let mut s : FVarIdSet := {}
  for ld in (← getLCtx) do s := s.insert ld.fvarId
  pure s

/-- A proof inside the proof of a `part` becomes a theorem of its own only if its statement, before
it is closed over the context, has at most this size. -/
def statementBound : Nat := 4000

/-- A proof inside the proof of a `part` becomes a theorem of its own only if it is larger than its
statement by at least this much (a chain of small steps between large terms stays together). -/
def contentBound : Nat := 2000

structure SplitState where
  next : Nat := 1
  cache : Std.HashMap Expr Expr := {}

/-- The proofs of more than `proofBound` distinct subterms inside `e` (after the same has been
done inside them) become theorems `<d>.<nm>_<i>`, stated as their types closed over the context
they use. -/
partial def splitProofs (d nm : Name) (outer : FVarIdSet) (e : Expr) :
    StateRefT SplitState MetaM Expr := do
  if SplitTools.dagSize e ≤ proofBound then return e
  if let some r := (← get).cache[e]? then return r
  let e' ← match e with
    | .app .. =>
      let f ← splitProofs d nm outer e.getAppFn
      let args ← e.getAppArgs.mapM (splitProofs d nm outer)
      pure (mkAppN f args)
    | .lam n t b bi =>
      withLocalDecl n bi t fun x => do
        let b' ← splitProofs d nm outer (b.instantiate1 x)
        pure (.lam n t (b'.abstract #[x]) bi)
    | .letE n t v b nd =>
      let v' ← splitProofs d nm outer v
      if nd then
        withLocalDeclD n t fun x => do
          let b' ← splitProofs d nm outer (b.instantiate1 x)
          pure (.letE n t v' (b'.abstract #[x]) nd)
      else
        withLetDecl n t v fun x => do
          let b' ← splitProofs d nm outer (b.instantiate1 x)
          pure (.letE n t v' (b'.abstract #[x]) nd)
    | .mdata m b => pure (.mdata m (← splitProofs d nm outer b))
    | .proj s i b => pure (.proj s i (← splitProofs d nm outer b))
    | _ => pure e
  let mut r := e'
  if SplitTools.dagSize e' > proofBound && !e'.hasExprMVar && !e'.hasLooseBVars then
    if (← isProof e') then
      let ty ← instantiateMVars (← inferType e')
      let tySize := SplitTools.dagSize ty
      unless ty.hasExprMVar || tySize > statementBound
          || SplitTools.dagSize e' < tySize + contentBound do
        let c ← foldedClosure d (← ctxFVars) ty e'
        let i := (← get).next
        modify fun s => { s with next := i + 1 }
        let name := d ++ (nm.appendIndexAfter i)
        let lps := c.levelParams.toList
        addDecl <| .thmDecl { name, levelParams := lps, type := c.type, value := c.value }
        r := mkAppN (mkConst name c.levelArgs.toList) c.exprArgs
  modify fun s => { s with cache := s.cache.insert e r }
  return r

/-- `lift_let x as nm`: the value of the local definition `x` becomes the top-level definition
`<declaration>.nm`, closed over the context it uses (`foldedClosure`); `x` is then that constant
applied to the context, so that later statements mention the constant and not the value. With
`reducible` the definition is reducible (for instances). -/
elab "lift_let " x:ident " as " nm:ident red:(" reducible")? : tactic => do
  let some d ← Term.getDeclName? | throwError "lift_let: no declaration name"
  let g ← getMainGoal
  let rest := (← getGoals).filter (· != g)
  let gNew ← g.withContext do
    let fv ← getFVarId x
    let decl ← fv.getDecl
    let some val := decl.value? | throwError "lift_let: {x} is not a local definition"
    let val ← instantiateMVars val
    let ty ← instantiateMVars decl.type
    if val.hasExprMVar || ty.hasExprMVar then throwError "lift_let: metavariables"
    let r ← foldedClosure d (← ctxFVars) ty val
    let name := d ++ nm.getId
    let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) r.value + 1)
    addDecl <| .defnDecl <| mkDefinitionValEx name r.levelParams.toList r.type r.value hints
      .safe [name]
    if red.isSome then setReducibleAttribute name
    let c := mkAppN (mkConst name r.levelArgs.toList) r.exprArgs
    let lctx := (← getLCtx).modifyLocalDecl fv (·.setValue c)
    let gNew ← mkFreshExprMVarAt lctx (← getLocalInstances) (← g.getType) .syntheticOpaque
      (← g.getTag)
    g.assign gNew
    pure gNew.mvarId!
  setGoals (gNew :: rest)

/-- `let_def x as nm := e`: like `let x := e`, but the value becomes the top-level definition
`<declaration>.nm`, closed over the context it uses (`foldedClosure`), and `x` is that constant
applied to the context: the value is not written into the proof, and later statements mention
the constant. With `reducible` the definition is reducible (for instances). -/
elab "let_def " x:ident " as " nm:ident red:(" reducible")? " := " e:term : tactic => do
  let some d ← Term.getDeclName? | throwError "let_def: no declaration name"
  let g ← getMainGoal
  let rest := (← getGoals).filter (· != g)
  let gNew ← g.withContext do
    let val ← Tactic.elabTerm e none
    Term.synthesizeSyntheticMVarsNoPostponing
    let val ← instantiateMVars val
    let ty ← instantiateMVars (← inferType val)
    if val.hasExprMVar || ty.hasExprMVar then throwError "let_def: metavariables in{indentExpr val}"
    let r ← foldedClosure d (← ctxFVars) ty val
    let name := d ++ nm.getId
    let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) r.value + 1)
    addDecl <| .defnDecl <| mkDefinitionValEx name r.levelParams.toList r.type r.value hints
      .safe [name]
    if red.isSome then setReducibleAttribute name
    let c := mkAppN (mkConst name r.levelArgs.toList) r.exprArgs
    let g1 ← g.define x.getId ty c
    let (_, g2) ← g1.intro1P
    pure g2
  setGoals (gNew :: rest)

/-- `part nm tac`: the goal is proved by `tac` as the separate theorem `<declaration>.nm`, whose
statement is the goal closed over the hypotheses the proof uses (`foldedClosure`); the large
proofs inside it become theorems `<declaration>.nm_<i>` (`splitProofs`). -/
elab "part " nm:ident tac:tacticSeq : tactic => do
  let some d ← Term.getDeclName? | throwError "part: no declaration name"
  let g ← getMainGoal
  let rest := (← getGoals).filter (· != g)
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasExprMVar then
      logInfo m!"part {nm.getId}: goal has metavariables, proved inline"
      evalTactic tac
      return
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let gs ← Tactic.run m.mvarId! do
      evalTactic tac
      Term.synthesizeSyntheticMVarsNoPostponing
    unless gs.isEmpty do throwError "part: unsolved goals {goalsToMessageData gs}"
    let v ← instantiateMVars m
    if v.hasExprMVar then throwError "part: proof still has metavariables"
    let outer ← ctxFVars
    let (v, _) ← (splitProofs d nm.getId outer v).run {}
    let r ← foldedClosure d outer ty v
    let name := d ++ nm.getId
    addDecl <| .thmDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
    g.assign (mkAppN (mkConst name r.levelArgs.toList) r.exprArgs)
    setGoals rest

/-- `fold_ctx`: the types of the hypotheses are folded (`foldedLCtx`) in the goal itself.
`open_ctx` writes them out again. -/
elab "fold_ctx" : tactic => do
  let some d ← Term.getDeclName? | throwError "fold_ctx: no declaration name"
  let g ← getMainGoal
  let rest := (← getGoals).filter (· != g)
  let gNew ← g.withContext do
    let lctx ← foldedLCtx d typeBound (← ctxFVars)
    let gNew ← mkFreshExprMVarAt lctx (← getLocalInstances) (← g.getType) .syntheticOpaque
      (← g.getTag)
    g.assign gNew
    pure gNew.mvarId!
  setGoals (gNew :: rest)

/-- The term `e` with the definition at its head (one of the `ty_` definitions of the declaration
`d`) unfolded. -/
def unfoldTy? (d : Name) (e : Expr) : MetaM (Option Expr) := do
  let .const c _ := e.getAppFn | return none
  unless d.isPrefixOf c && (c.getString!.startsWith "ty_") do return none
  let some e' ← unfoldDefinition? e | return none
  return some e'.headBeta

@[inherit_doc tacticFold_ctx]
elab "open_ctx" : tactic => do
  let some d ← Term.getDeclName? | throwError "open_ctx: no declaration name"
  let g ← getMainGoal
  let rest := (← getGoals).filter (· != g)
  let gNew ← g.withContext do
    let mut g := g
    for ld in (← getLCtx) do
      if ld.isImplementationDetail then continue
      if let some ty ← unfoldTy? d (← instantiateMVars ld.type) then
        g ← g.replaceLocalDeclDefEq ld.fvarId ty
    pure g
  setGoals (gNew :: rest)

/-- `fold_goal`: the goal becomes a reducible top-level definition `<declaration>.ty_goal` applied
to the context it uses. `open_goal` writes it out again. -/
elab "fold_goal" : tactic => do
  let some d ← Term.getDeclName? | throwError "fold_goal: no declaration name"
  let g ← getMainGoal
  let rest := (← getGoals).filter (· != g)
  let gNew ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let r ← Closure.mkValueTypeClosure (← inferType ty) ty (zetaDelta := true)
    let name := d ++ `ty_goal
    addDecl <| .defnDecl <| mkDefinitionValEx name r.levelParams.toList r.type r.value
      .abbrev .safe [name]
    setReducibleAttribute name
    g.replaceTargetDefEq (mkAppN (mkConst name r.levelArgs.toList) r.exprArgs)
  setGoals (gNew :: rest)

@[inherit_doc tacticFold_goal]
elab "open_goal" : tactic => do
  let some d ← Term.getDeclName? | throwError "open_goal: no declaration name"
  let g ← getMainGoal
  let rest := (← getGoals).filter (· != g)
  let some ty ← unfoldTy? d (← instantiateMVars (← g.getType)) | throwError "open_goal: not folded"
  setGoals ((← g.replaceTargetDefEq ty) :: rest)

end Split.CrysFrobTools

namespace Split

open CrysFrobTools CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set
open _root_.ellAdicCohom

section Retype
/-! The cohomology of the proof below is read in two ways: H^n of ℤ[V.whisker (φ₁ ⋙ φ₂)] with
coefficients through G (the period map side), and H^n of ℤ[φ₁ ⋙ φ₂ ⋙ V] with coefficients through
`Pr.lift G hG ⋙ Pr.ι` (the crystalline comparison side). The two are the same definitionally, but
checking that for the concrete functors unfolds them deeply. The maps below move classes, maps and
comparisons between the two readings; they are identities stated over variables, so that checking
them, and every statement obtained from them by instantiation, compares only variables. -/

universe u v
variable {C : Type 1} [Category.{0,1} C] {D₁ : Type u} [Category.{v} D₁] {D₂ : Type 1}
  [Category.{0,1} D₂] {X : D₂ ⥤ Type 1} (V : Subfunctor X) (φ₁ : C ⥤ D₁) (φ₂ : D₁ ⥤ D₂) {S : Type}
  [CommRing S] (Pr : ObjectProperty (CommAlg S)) (G : C ⥤ CommAlg S) (hG : ∀ c, Pr (G.obj c))
  {K : Type} [CommRing K] (T : ModuleCat.{0} S ⥤ ModuleCat.{0} K)

/-- A class of the comparison side read on the period map side. -/
noncomputable def retypeL (n : ℕ) :
    H (freeAb.obj (φ₁ ⋙ φ₂ ⋙ V.toFunctor))
        (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T)) n ≃ₗ[K]
      H (freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor) (moduleCoeff (asModules G ⋙ T)) n :=
  LinearEquiv.refl _ _

/-- Only the coefficients changed, and ℤ[·] moved past a functor φ. -/
noncomputable def retypeCF {C₀ : Type 1} [Category.{0,1} C₀] (φ : C ⥤ C₀) (Y : C₀ ⥤ Type 1)
    (n : ℕ) :
    H (φ ⋙ freeAb.obj Y) (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T)) n →+
      H (freeAb.obj (φ ⋙ Y)) (moduleCoeff (asModules G ⋙ T)) n :=
  AddMonoidHom.id _

variable {V φ₁ φ₂ Pr G hG T}

/-- A map into ℤ... of V.whisker (φ₁ ⋙ φ₂), read as a map into φ₁ ⋙ φ₂ ⋙ V. -/
abbrev retypeNat {Z : C ⥤ Type 1} (w : Z ⟶ (V.whisker (φ₁ ⋙ φ₂)).toFunctor) :
    Z ⟶ φ₁ ⋙ φ₂ ⋙ V.toFunctor := w

/-- A map into ℤ[φ₁ ⋙ φ₂ ⋙ V] after ψ, read as a map into ℤ[V.whisker (φ₁ ⋙ φ₂)] after ψ. -/
abbrev retypeTw {N' : C ⥤ Ab.{1}} (ψ : C ⥤ C)
    (b : N' ⟶ (ψ ⋙ φ₁ ⋙ φ₂) ⋙ freeAb.obj V.toFunctor) :
    N' ⟶ ψ ⋙ freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor := b

/-- A comparison out of the period map coefficients, read out of the comparison coefficients. -/
abbrev retypeCmp {C' : Type 1} [Category.{0,1} C'] {F'' : AbFunctor C'}
    (c : Comparison (moduleCoeff (asModules G ⋙ T)) F'') :
    Comparison (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T)) F'' :=
  .of c.φ c.coeffHom

/-- The map of a pull-back, read on the comparison side. -/
abbrev retypeα {C' : Type 1} [Category.{0,1} C'] {F'' N' : AbFunctor C'}
    (c : Comparison (moduleCoeff (asModules G ⋙ T)) F'')
    (α : N' ⟶ c.φ ⋙ freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor) :
    N' ⟶ (retypeCmp (Pr := Pr) (hG := hG) c).φ ⋙ freeAb.obj (φ₁ ⋙ φ₂ ⋙ V.toFunctor) := α

/-- The restriction and push-forward of a comparison (its pull-back before the map). -/
noncomputable abbrev pushRestrict {C₀ : Type 1} [Category.{0,1} C₀] {F₀ : AbFunctor C₀}
    {C' : Type 1} [Category.{0,1} C'] {F'' : AbFunctor C'} (c : Comparison F₀ F'')
    (N : AbFunctor C₀) (n : ℕ) : H N F₀ n →+ H (c.φ ⋙ N) F'' n :=
  (H.push _ c.coeffHom n).comp ((restrictAlong c.φ).mapExtAddHom _ _ n)

/-- Spans of ranges agree under `retypeL`. -/
lemma retypeL_span {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : M →+ H (freeAb.obj (φ₁ ⋙ φ₂ ⋙ V.toFunctor))
        (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T)) n) :
    Submodule.span K (Set.range ⇑((retypeL V φ₁ φ₂ Pr G hG T n).toLinearMap.toAddMonoidHom.comp f))
      = ⊤ ↔ Submodule.span K (Set.range ⇑f) = ⊤ := Iff.rfl

/-- A pull-back of a class moved by `retypeL` is the pull-back on the comparison side. -/
lemma pull_retypeL {C' : Type 1} [Category.{0,1} C'] {F'' N' : AbFunctor C'}
    (c : Comparison (moduleCoeff (asModules G ⋙ T)) F'')
    (α : N' ⟶ c.φ ⋙ freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor) (n : ℕ)
    (x : H (freeAb.obj (φ₁ ⋙ φ₂ ⋙ V.toFunctor))
        (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T)) n) :
    c.pull α n (retypeL V φ₁ φ₂ Pr G hG T n x) =
      (retypeCmp (Pr := Pr) (hG := hG) c).pull (retypeα c α) n x := rfl

/-- The map along w of a class `retypeL (c.pull ℤ[v] z)` is the map along w ≫ v of the
restriction and push-forward of z (coefficients moved by `retypeC`). -/
lemma map_pull_retypeL {C₀ : Type 1} [Category.{0,1} C₀] {F₀ : AbFunctor C₀}
    (c : Comparison F₀ (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T)))
    {Yf : C₀ ⥤ Type 1} (v : φ₁ ⋙ φ₂ ⋙ V.toFunctor ⟶ c.φ ⋙ Yf) {Z : C ⥤ Type 1}
    (w : Z ⟶ (V.whisker (φ₁ ⋙ φ₂)).toFunctor) (n : ℕ) (z : H (freeAb.obj Yf) F₀ n) :
    H.map (moduleCoeff (asModules G ⋙ T)) (freeAb.map w) n
        (((retypeL V φ₁ φ₂ Pr G hG T n).toLinearMap.toAddMonoidHom.comp
          (c.pull (freeAbMap v) n)) z) =
      H.map (moduleCoeff (asModules G ⋙ T)) (freeAb.map (retypeNat w ≫ v)) n
        (retypeCF Pr G hG T c.φ Yf n (pushRestrict c (freeAb.obj Yf) n z)) :=
  H.map_map (F := moduleCoeff (asModules G ⋙ T)) (n := n) (retypeNat w) v
    (H.push _ c.coeffHom n ((restrictAlong c.φ).mapExtAddHom _ _ n z))

/-- A map from ℤ[V] after φ₁ ⋙ φ₂ to ℤ[V] after ψ ⋙ φ₁ ⋙ φ₂, read as a map from
ℤ[V.whisker (φ₁ ⋙ φ₂)] to ℤ[V.whisker (φ₁ ⋙ φ₂)] after ψ. -/
abbrev retypeTw2 (ψ : C ⥤ C)
    (b : (φ₁ ⋙ φ₂) ⋙ freeAb.obj V.toFunctor ⟶ (ψ ⋙ φ₁ ⋙ φ₂) ⋙ freeAb.obj V.toFunctor) :
    freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor ⟶ ψ ⋙ freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor :=
  b

/-- The compatibility `map_pull_eq_pull_map` needs for a map η : φ₁ ⋙ φ₂ ⟶ ψ ⋙ φ₁ ⋙ φ₂, with
ℤ[V.whisker (φ₁ ⋙ φ₂)] on both sides (`map_pull_eq_pull_map` itself is unchanged). -/
lemma w_whisker (ψ : C ⥤ C) (η : φ₁ ⋙ φ₂ ⟶ ψ ⋙ φ₁ ⋙ φ₂) :
    freeAb.map (V.whisker (φ₁ ⋙ φ₂)).ι ≫ freeAbMap (Y := (φ₁ ⋙ φ₂) ⋙ X) (Functor.whiskerRight η X) =
      retypeTw2 ψ (Functor.whiskerRight η (freeAb.obj V.toFunctor)) ≫
        Functor.whiskerLeft ψ (freeAb.map (V.whisker (φ₁ ⋙ φ₂)).ι) :=
  freeAb.hom_ext

/-- `pull_retypeL` for a class given as `retypeL ∘ f` applied to z (the form of the maps P'). -/
lemma pull_retypeL_comp {C' : Type 1} [Category.{0,1} C'] {F'' N' : AbFunctor C'}
    (c : Comparison (moduleCoeff (asModules G ⋙ T)) F'')
    (α : N' ⟶ c.φ ⋙ freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor) (n : ℕ) {M : Type*}
    [AddCommGroup M]
    (f : M →+ H (freeAb.obj (φ₁ ⋙ φ₂ ⋙ V.toFunctor))
      (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T)) n) (z : M) :
    c.pull α n (((retypeL V φ₁ φ₂ Pr G hG T n).toLinearMap.toAddMonoidHom.comp f) z) =
      (retypeCmp (Pr := Pr) (hG := hG) c).pull (retypeα c α) n (f z) := rfl

/-- A map out of ℤ[V.whisker (φ₁ ⋙ φ₂)], read as a map out of ℤ[φ₁ ⋙ φ₂ ⋙ V]. -/
abbrev retypeSrc {Z : AbFunctor C} (f : freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor ⟶ Z) :
    freeAb.obj (φ₁ ⋙ φ₂ ⋙ V.toFunctor) ⟶ Z := f

/-- Extensionality for maps ℤ[φ₁ ⋙ φ₂ ⋙ V] → ψ ⋙ ℤ[ρ ⋙ V], with the components typed as maps
ℤ[V](φ₁ ⋙ φ₂)(c) → ℤ[V](ρ(ψ c)) (over variables). -/
lemma retypeSrc_ext {C₀ : Type 1} [Category.{0,1} C₀] {ψ : C ⥤ C₀} {ρ : C₀ ⥤ D₂}
    {f g : freeAb.obj (φ₁ ⋙ φ₂ ⋙ V.toFunctor) ⟶ ψ ⋙ freeAb.obj (ρ ⋙ V.toFunctor)}
    (h : ∀ c, @Eq ((freeAb.obj V.toFunctor).obj ((φ₁ ⋙ φ₂).obj c) ⟶
      (freeAb.obj V.toFunctor).obj (ρ.obj (ψ.obj c))) (f.app c) (g.app c)) : f = g :=
  NatTrans.ext (funext h)

/-- A pull-back along α out of ℤ[V.whisker (φ₁ ⋙ φ₂)] (coefficients through G) is the class
`retypeL (c.pull ℤ[v] z)` when α, read out of ℤ[φ₁ ⋙ φ₂ ⋙ V], is ℤ[v]. -/
lemma pull_eq_retypeL {C₀ : Type 1} [Category.{0,1} C₀] {F₀ : AbFunctor C₀}
    (c : Comparison F₀ (moduleCoeff (asModules (Pr.lift G hG ⋙ Pr.ι) ⋙ T))) {Yf : C₀ ⥤ Type 1}
    (α : freeAb.obj (V.whisker (φ₁ ⋙ φ₂)).toFunctor ⟶ c.φ ⋙ freeAb.obj Yf)
    (v : φ₁ ⋙ φ₂ ⋙ V.toFunctor ⟶ c.φ ⋙ Yf) (h : retypeSrc α = freeAbMap v) {n : ℕ}
    {z : H (freeAb.obj Yf) F₀ n} :
    (Comparison.of c.φ c.coeffHom : Comparison F₀ (moduleCoeff (asModules G ⋙ T))).pull α n z =
      ((retypeL V φ₁ φ₂ Pr G hG T n).toLinearMap.toAddMonoidHom.comp (c.pull (freeAbMap v) n)) z :=
  congrArg (fun β ↦ c.pull β n z) h

end Retype

/-- A map into c'.φ ⋙ c.φ ⋙ N read as a map into (c.trans c').φ ⋙ N (over variables). -/
abbrev assocNat {C C' C'' : Type 1} [Category.{0,1} C] [Category.{0,1} C'] [Category.{0,1} C'']
    {F : AbFunctor C} {F' : AbFunctor C'} {F'' : AbFunctor C''} (c : Comparison F F')
    (c' : Comparison F' F'') {N : AbFunctor C} {N'' : AbFunctor C''}
    (f : N'' ⟶ c'.φ ⋙ c.φ ⋙ N) : N'' ⟶ (c.trans c').φ ⋙ N := f

/-- `pull_trans` with the composite map read by `assocNat`, so that its statement is typed
without identifying the two bracketings of the composite functor. -/
lemma pull_trans' {C C' C'' : Type 1} [Category.{0,1} C] [Category.{0,1} C'] [Category.{0,1} C'']
    {F : AbFunctor C} {F' : AbFunctor C'} {F'' : AbFunctor C''} {c : Comparison F F'}
    {c' : Comparison F' F''} {N : AbFunctor C} {N' : AbFunctor C'} {N'' : AbFunctor C''}
    {a : N' ⟶ c.φ ⋙ N} {α' : N'' ⟶ c'.φ ⋙ N'} {n : ℕ} (x : H N F n) :
    c'.pull α' n (c.pull a n x) =
      (c.trans c').pull (assocNat c c' (α' ≫ Functor.whiskerLeft c'.φ a)) n x :=
  pull_trans x

/-- ℤ[T] → ℤ[Z] → ℤ[Y'] factors through ℤ[W] for T inside the preimage of W ⊆ Y' (over variables). -/
lemma gen_factor {C : Type 1} [Category.{0,1} C] {Z Y' : C ⥤ Type 1} (W : Subfunctor Y')
    (p : Z ⟶ Y') {T : Subfunctor Z} (h : T ≤ W.preimage p) :
    freeAb.map T.ι ≫ freeAb.map p =
      freeAb.map (Subfunctor.homOfLe h ≫ W.fromPreimage p) ≫ freeAb.map W.ι := by
  rw [← Functor.map_comp, ← Functor.map_comp]; rfl

/-- `testPoints.map f`, typed with target `(algFunctor ⋙ restrictAlg R OC) ⋙ algPointsOf R R Y`
(the reading of `V.whisker`): the identification of `testPoints.obj Y` with that functor is made
here once. -/
noncomputable def tpMap {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] {W Y : Over (Spec R)}
    (f : W ⟶ Y) :
    testPoints.obj W ⟶ (PadicTest.algFunctor ⋙ restrictAlg R OC) ⋙ algPointsOf R R Y :=
  testPoints.map f

/-- ℤ[V.whisker (algFunctor ⋙ restrictAlg R OC)] → ℤ[testPoints Y], typed with target
`testPoints.obj Y` (the identification is made here once). -/
noncomputable def tpι {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] {Y : Over (Spec R)}
    (V : Subfunctor (algPointsOf R R Y)) :
    freeAb.obj (V.whisker (PadicTest.algFunctor ⋙ restrictAlg R OC)).toFunctor ⟶
      freeAb.obj (testPoints.obj Y) :=
  freeAb.map (V.whisker _).ι

/-- `gen_factor` for test points. -/
lemma tp_factor {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] {W Y : Over (Spec R)}
    (V : Subfunctor (algPointsOf R R Y)) (f : W ⟶ Y) {T : Subfunctor (testPoints.obj W)}
    (h : T ≤ (V.whisker (PadicTest.algFunctor ⋙ restrictAlg R OC)).preimage (tpMap f)) :
    freeAb.map T.ι ≫ freeAb.map (testPoints.map f) =
      freeAb.map (Subfunctor.homOfLe h ≫ Subfunctor.fromPreimage _ (tpMap f)) ≫ tpι V :=
  gen_factor _ _ h

/-- `w_whisker` for test points, with the maps of the period map (`tpι`) and of the twist
compatibility (`freeAbMap` of `whiskerRight η`, as in `exists_period_map`). -/
lemma w_tp {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] {Y : Over (Spec R)}
    (V : Subfunctor (algPointsOf R R Y)) (ψ : PadicTest ⥤ PadicTest)
    (η : PadicTest.algFunctor ⋙ restrictAlg R OC ⟶ ψ ⋙ PadicTest.algFunctor ⋙ restrictAlg R OC) :
    tpι V ≫ freeAbMap (Y := testPoints.obj Y) (Y' := testPoints.obj Y)
        (Functor.whiskerRight η ((algPoints R R).obj Y)) =
      retypeTw2 (V := V) (φ₁ := PadicTest.algFunctor) (φ₂ := restrictAlg R OC) ψ
          (Functor.whiskerRight η (freeAb.obj V.toFunctor)) ≫
        Functor.whiskerLeft ψ (tpι V) :=
  w_whisker ψ η

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- R noetherian, mapping into the place A above p of Ω ≅ ℚ̄; W, Y proper over R, charted over Ω, Y
also over R; (γ_i, a_i) Weil pairs at A. If ∑ m_i[Frob^{a_i}u_i(x)] = 0 at field points x of W above
A, then V^n(Y) is crystalline and ∑ m_i u_i^*β_{γ_i,a_i} = 0.

Known result: Congruence relation for the crystalline Frobenius. -/
lemma ellAdicCohom.isCrystalline_and_linearFrob_rel {p} [ThePrime p] {R :
  CommRingCat} K [Field K] [Algebra R Ω] [Algebra K Ω] [Algebra R K] [IsScalarTower R K Ω] {A} [I :
  PadicPlaceEmbedding K A p] (hR : ∀ r, algebraMap R Ω r ∈ A) {W Y} [IsNoetherianRing R] [sm :
  IsCharted Y R] [IsCharted Y Ω] [IsProper Y.hom] n [IsProper W.hom] [IsCharted W Ω] {ι}
  [Fintype.{0} ι] (u : ι → (W ⟶ Y)) (a γ : ι → _) m (h : CongruenceRelation m
  {r | A.valuation (algebraMap R Ω r) < 1} p a u) (hW : ∀ i, IsWeilPair (I.toGp (γ i))
  (a i)) : let ρ := galoisAction R Ω _ Y n; IsCrystalline ρ ∧ ∑ i, m i • (((ellAdicCohom ..).map
    (u i).op).hom.restrictScalars _).baseChange _ ∘ₗ linearFrob ρ (γ i) (a i) = 0 := by
  fold_ctx
  fold_goal
  obtain ⟨_, -, -, -, _, ⟨g, rfl⟩, w⟩ := Lift.exists_kummer_chart (decompGroup Gal(Ω/K) A)
  obtain @⟨I, e, ⟨⟨⟩, hj⟩, _⟩ := I
  open_ctx
  open_goal
  intro ρ
  part c01
    let_def σ as sigDef := ((algebraMap ..).comp (e.comp _)).codRestrict 𝓞_ℂ_[p] (by simpa)
    have hσ r : (e (algebraMap R Ω r) : ℂ_[p]) = σ r := rfl
    let_def algOC as algOCDef reducible := σ.toAlgebra
    let 𝔭 := (IsLocalRing.maximalIdeal _).comap σ
    have hk r :
      r ∈ 𝔭 ↔ ‖e (algebraMap _ Ω r)‖ < 1 := by simp [𝔭, OC.dvd_iff_norm_le, isUnit_iff_dvd_one, ←hσ]
    have hp𝔭 : (p : R) ∈ 𝔭 := by simp [𝔭, out]
    have h𝔭m : 𝔭.map σ ≤ IsLocalRing.maximalIdeal _ := map_comap_le
    have h𝔭p : 𝔭.IsPrime := inferInstance
    lift_let 𝔭 as primeDef
    let k := R ⧸ 𝔭
    part c02
      have hf {s f} (w : IsWeilPair (I.toGp s) f) : ∀ z : k, z ^ _ = z := Quot.ind fun r ↦
        Ideal.Quotient.eq.2
        (by simpa [← map_inv, *, norm_sub_rev] using w.2 _ ((intQpBar p).valuation_le_one ⟨_, hR r⟩))
      have : Finite k := .of_not_infinite fun _ ↦ absurd (Polynomial.funext (R := k) (by
        simpa using @hf g⁻¹ _ (by simpa)))
        (Polynomial.monic_X_pow_sub (p := .X) (by simp [one_lt_pow₀, out])).ne_zero
      let_def fieldK as fieldDef reducible := (Finite.isField_of_domain k).toField
      have : CharP k p := .of_eq_zero out (Quotient.eq_zero_iff_mem.2 hp𝔭)
      part c03
        obtain ⟨⟨M, hM⟩, y, hy⟩ := exists_cancels_frobPow_locally m a u 𝔭 hp𝔭 (by simpa [← hk,
          val_comap_lt_one] using h), IsBezout.isPrincipal_of_FG _ (𝔭.fg_of_isNoetherianRing.map σ)
        part c04
          obtain ⟨⟨V, hV⟩, x, rfl⟩ := sm.1, IsAIC.exists_pow_eq (M + 1) y
          obtain ⟨⟨N, hN⟩, hy⟩ := OC.exists_dvd_pow (mt (.pow _) (h𝔭m (hy.ge (subset_span rfl))))
            (NeZero.ne ↑p), (mem_span_singleton.1 <| hy ▸ mem_map_of_mem σ (x := ·) ·)
          part c05
            obtain ⟨hP, _, hA, h0⟩ := exists_crysPeriodAlgebra hN
            part c05b
              obtain ⟨g, hg', G'⟩ := hP.existsUnique_witt_lift (cast_eq_zero ..) (Ideal.Quotient.lift 𝔭
                (ocToAmaxModPd.comp σ) (hy · · |>.elim (by simp +contextual [h0])))
              part c06
                let_def algInst as algWDef reducible := g.toAlgebra
                let_def v as vDef := fun a (hf : ∀ z : k, z ^ p ^ a = z) ↦ toCrysPoints V (r :=
                  .comp (constantCoeff.liftOfRightInverse (teichmuller p) .refl ⟨pdQuotientMk
                  _, by part v_mem simp [IsCompleteTorsionFree.p_mem_pdIdeal, witt_reduction_spec k]⟩) (algebraMap _ k))
                  ⟨fun B ↦ CommAlg.homOfRingHom (frobPow B.p_eq_zero_mod_pdIdeal a) fun z ↦
                  .symm (congr(pdQuotientMap _ $((hg' (teichmuller p ⟦z⟧)).trans ((congrArg _ (hf _).symm).trans
                  (map_pow ..)))).trans (map_pow ..)), by part v_nat (intros; ext; exact (map_pow ..).symm)⟩
                part c07
                  choose J Jn Js JY using (exists_period_map hσ Bcris (.refl _) · hj hP.2)
                  have A := (hasPartitions_periodAlg (S :=
                    Amax) Bcris (.refl _)).hasZariskiDescent (𝟙 _) (by simp) (·.isTest.2)
                  have U := A (hV.1.whisker (algFunctor ⋙ restrictAlg R _))
                  let_def E as EDef := fun n ↦ LinearEquiv.ofBijective (H.mapₗ _ _ (tpι V) n ∘ₗ J n Y) ((U.isCohomEquiv n).comp (JY ..))
                  let_def P as PDef := fun a hf ↦ crysComparison.pull (freeAbMap (v a hf)) n
                  let_def P' as P'Def := fun a hf ↦
                    (retypeL V _ _ _ _ _ _ n).toLinearMap.toAddMonoidHom.comp (P a hf)
                  part c08
                    choose C hC using fun z ↦ (E n).surjective (P' 0 pow_one z)
                    have key {a} γ hf z : E n (tensorAction _ ((a, toGp γ) : FrobGal) (ρ γ) (C z)) = P' a hf z := by
                      part key_eq
                        let F := toRingHom FrobGal Amax (a, toGp γ)
                        let_def τ as tauDef := Functor.whiskerRight ((baseChangeTranspose (PadicTest.twist (toGp γ) ⋙ tilt ⋙
                          wittFunctor) (tilt ⋙ wittFunctor ⋙ algBaseChange _ ⋙ @restrictAlg _ _ _ _ F.toAlgebra)).2
                          ⟨fun c ↦ CommAlg.homOfRingHom (includeRight.1.comp
                          (map (iterateFrobenius c.TiltRing p a))) fun _ ↦ .trans (congrArg (tmul _ 1) (ext fun _ ↦ by
                          exact congr($(tiltMap_comp ..)^_).trans (map_pow ..).symm)) ((includeRight.2 _).trans
                          congr($(hA ..) ⊗ₜ _).symm), by part tau_nat (intros; ext; exact congrArg (tmul _ 1) (ext fun _ ↦ (map_pow
                          (tiltMap ..) ..).symm))⟩) (restrictAlg ℤ _ ⋙ algCompletion ℤ p ⋙ forget₂ _ CommRingCat)
                        have hτ {c a w b v} (h : F a = b) (k : _ = v) : τ c (.of _ _ (a ⊗ₜ w)) = .of _ _ (b ⊗ₜ v) :=
                          (adicMap_algebraMap ..).trans (congrArg _ congr($((mul_one _).trans h) ⊗ₜ $k))
                        let_def β as betaDef := (baseChangeTranspose (_ ⋙ _ ⋙ periodAlg ..) ((_ ⋙ periodAlg ..) ⋙ algBaseChange Bcris ⋙
                          @restrictAlg _ _ _ _ (toRingHom FrobGal _ (a, _)).toAlgebra)).2 ⟨fun c ↦ CommAlg.homOfRingHom
                          (includeRight.1.comp (τ c).hom) fun _ ↦ .trans congr(1 ⊗ₜ $(hτ rfl (map_one _)))
                          ((includeRight.2 _).trans congr($(smul_algebraMap_eq_algebraMap_smul ..) ⊗ₜ _).symm),
                          by part beta_nat (intros; ext; exact congr(1 ⊗ₜ $(τ.naturality_apply ..)))⟩
                        have fix w := congr($(G' (F.comp g) fun w ↦ congr(pdQuotientMap F $(hg'
                          w)).trans ((w.1 0).inductionOn fun z ↦ (untilt_surjective_of_isAIC (σ z)).elim fun t h ↦
                          (congrArg _ (h ▸ ocToAmaxModPd_untilt t)).trans (hf ⟦z⟧ ▸ show _ = ocToAmaxModPd (σ
                          _) by erw [map_pow, ← (Subtype.ext (by simp [← hσ, hj]) : toGp γ • σ z = σ z), ← h,
                          ← untilt_frobGal_smul (a, _), ocToAmaxModPd_untilt, ← smul_teichmuller, ← hA]; rfl))) w)
                        let_def σ as sigmaDef := (⟨fun c ↦ ⟨ofHom ⟨(τ c).hom, fun _ ↦
                          hτ (fix ..) (map_one _)⟩⟩, by part sigma_nat (intros; ext; apply τ.naturality_apply)⟩ :
                          _ ⋙ crysComparison.φ ⟶ crysComparison.φ)
                        let N := freeAb V.toFunctor
                        exact .trans (congrArg (H.map _ _ n) (Js n Y _ _ (Functor.whiskerRight β (restrictAlg ℤ _ ⋙
                          moduleCoeff (asModules (𝟭 _))) :) (fun _ _ _ h ↦ congrArg up (congrArg₂ (tmul _) (mul_one _)
                          (hτ (map_one _) (ext fun i ↦ congr($(pow_iterate ..) _).symm.trans (iterate_fixed (h i) _)))))
                          _)) (.trans (map_pull_eq_pull_map
                          (b := retypeTw2 (V := V) (φ₁ := PadicTest.algFunctor) (φ₂ := restrictAlg R OC)
                            (PadicTest.twist (toGp γ))
                            (Functor.whiskerRight (toTwistAlg hσ hj γ) (freeAb.obj V.toFunctor)))
                          (w_tp V _ (toTwistAlg hσ hj γ)) ..) (.trans (congrArg _ (hC z)) (.trans
                          (pull_retypeL_comp _ _ _ _ _) (.trans (pull_trans' _) ((congrArg (pull ⟨_, ·⟩ _ n z) (by ext; exact congr(⟨$(by simp) ⊗ₜ _⟩))).trans
                          (congr($(pull_whiskerRight σ crysComparison.coeffHom _) z).trans
                          (pull_eq_retypeL crysComparison (n := n) (z := z) _ (v a hf) (by
                        refine retypeSrc_ext fun c ↦ ?_
                        extract_as key_app
                        exact ((N.map_comp ..).trans congr($(N.map_comp ..) ≫ _)).symm.trans (congrArg _ (ext_apply
                          (untilt_surjective_of_isAIC (R := c.ProdRing).forall.2 fun x ↦
                          (congrArg _ (fontaineTheta_teichmuller x)).symm.trans (congr(pdQuotientMap (τ
                          c).hom $((pow_one _).trans (testToThickening_theta ..))).trans ((congrArg _ (hτ (map_one _)
                          (map_teichmuller ..))).trans ((testToThickening_theta ..).symm.trans (.trans
                          (congrArg _ ((fontaineTheta_teichmuller _).trans (map_pow ..))) (map_pow ..))))))))))))))))
                    part c09
                      have S : Submodule.span Bcris (.range C) = ⊤ := by
                        simp [← Submodule.map_eq_top_iff (e := E n), Submodule.map_span, ← range_comp', hC]
                        exact (retypeL_span _).2 (span_range_crysComparison_pull_eq_top V _ (isoOfAppBijective _ fun _ ↦
                          (funext pow_one).symm.subst bijective_id).isIso_hom (witt_reduction_spec k k).2.1 hV
                          (irreducible p) (fun m ↦ .equiv <| equivOfCompatibleSMul _ ℚ_[p] .. ≪≫ₗ E m ≪≫ₗ
                            (retypeL V _ _ _ _ _ _ m).symm) n)
                      part c10
                        have D {F} z : C z ∈ fixedPeriods ρ _ F := .of_forall fun g ↦
                          (E n).injective (hC z ▸ key g pow_one z)
                        part c11
                          refine (iff_self_and.2 fun c ↦ LinearMap.ext_on_range S fun z ↦ ?_).1
                            (eq_top_mono (Submodule.span_mono (range_subset_iff.2 D)) S)
                          part c12
                            let_def T as TDef := ⨅ i, (V.whisker _).preimage (tpMap (u i))
                            refine (JY ..).1 (((InfClosed.iInf_mem (s := IsCohomDense _) (fun _ a _ ↦
                              a.inf) .of_top_le fun _ ↦ U.preimage _ : T ∈ _).isCohomEquiv n).1 ?_)
                            part c13
                              simp [linearFrob_apply c.isPotCrys (hW _), D, Jn, H.map_map]
                              exact .trans congr(∑ i, m i • $(congr(H.map _ $(tp_factor V (u i) (T := T) (iInf_le _ i)) n _).trans
                                ((H.map_comp ..).trans ((congrArg _ (key _ (hf (hW i)) z)).trans (map_pull_retypeL _ _ (T.homOfLe (iInf_le
                                _ i) ≫ Subfunctor.fromPreimage _ (tpMap (u i))) _ _))))) (H.sum_map_eq_zero_of_relationLocus _ _ (A fun c w ↦
                                (hM _ _ hN hy c (T.ι.1 c w) · · |>.imp fun _ ↦ .imp_right fun e B f b ↦ ((congrArg _
                                (by funext; exact ((_ ≫= Category.assoc ..).trans (Spec.map_comp_assoc ..).symm))).mpr (e _
                                (CrysTest.p_eq_zero_mod_pdIdeal _) _ (by exact b.map (testToThickening B).hom)
                                ((((testToThickening B).hom.comp f).2 _).trans (congr(pdQuotientMap _ $h0).trans (map_zero
                                _))))).mono fun _ _ e ↦ Subtype.ext (down_injective (Over.OverMorphism.ext e)))).isCohomEquiv _)

end Split

run_cmd ktime `ellAdicCohom.isCrystalline_and_linearFrob_rel
run_cmd ktimeAll `Split

example : @Split.ellAdicCohom.isCrystalline_and_linearFrob_rel =
    @ellAdicCohom.isCrystalline_and_linearFrob_rel := rfl

#print axioms ellAdicCohom.isCrystalline_and_linearFrob_rel
#print axioms Split.ellAdicCohom.isCrystalline_and_linearFrob_rel

