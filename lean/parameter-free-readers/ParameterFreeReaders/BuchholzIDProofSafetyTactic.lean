import Lean
import ParameterFreeReaders.BuchholzIDProofSafety
open Lean Meta Elab Tactic
namespace ParameterFreeReaders.Buchholz.ID

/-- A generated equality proof from a rewrite already contains the
index equality. Project it structurally through its congruence proof.
The projected result is still kernel checked; unsupported proof forms
fall back to an ordinary goal for an explicit index equality. -/
private partial def projectProofIndex (e : Expr) (fuel : Nat := 60) : MetaM Expr := do
  if fuel == 0 then throwError "projection fuel"
  let e := e.consumeMData
  let a := e.getAppArgs
  let some n := e.getAppFn.constName? | throwError "unhandled equality proof"
  if n == ``id then
    projectProofIndex a.back! (fuel-1)
  else if n == ``Eq.symm then
    mkEqSymm (← projectProofIndex a.back! (fuel-1))
  else if n == ``Eq.trans then
    let h₁ ← projectProofIndex a[a.size-2]! (fuel-1)
    let h₂ ← projectProofIndex a.back! (fuel-1)
    mkEqTrans h₁ h₂
  else if n == ``congrArg then
    let f := a[a.size-2]!
    let ft ← whnf (← inferType f)
    let .forallE _ dom _ _ := ft | throwError "not unary"
    withLocalDeclD `x dom fun x=>do
      let fx ← whnf (mkApp f x)
      unless fx.getAppFn.constName? == some ``StandardProof do throwError "not source proof family"
      let f' ← mkLambdaFVars #[x] fx.getAppArgs.back!
      mkAppM ``congrArg #[f',a.back!]
  else if n == ``Eq.refl then
    let t ← whnf a.back!
    unless t.getAppFn.constName? == some ``StandardProof do throwError "not source proof"
    mkEqRefl t.getAppArgs.back!
  else
    let ci ← getConstInfo n
    let some v := ci.value? | throwError "opaque proof"
    let .const _ ls := e.getAppFn | throwError "not const"
    projectProofIndex ((v.instantiateLevelParams ci.levelParams ls).beta a) (fuel-1)

elab "strip_proof_cast" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let goal := goal.consumeMData
    let args := goal.getAppArgs
    unless goal.getAppFn.constName? == some ``Eq do throwError "not Eq: {goal} fn={goal.getAppFn}"
    let lhs := args[1]!
    unless lhs.getAppFn.constName? == some ``StandardProof.leastAllowed do throwError "not leastAllowed"
    let p := lhs.getAppArgs.back!
    let p := p.consumeMData
    unless p.getAppFn.constName? == some ``cast || p.getAppFn.constName? == some ``Eq.mp || p.getAppFn.constName? == some ``Eq.mpr do
      throwError "not cast: {p}"
    let ds := p.getAppArgs
    let d := ds.back!
    let h := ds[ds.size-2]!
    let h ← if p.getAppFn.constName? == some ``Eq.mpr then mkEqSymm h else pure h
    let T ← whnf (← inferType d)
    let U ← whnf (← inferType p)
    let src := T.getAppArgs.back!
    let dst := U.getAppArgs.back!
    let eq ← mkEq src dst
    let m ← mkFreshExprSyntheticOpaqueMVar eq
    try
      let ep ← projectProofIndex h
      unless ← isDefEq (← inferType ep) eq do throwError "projected proof type mismatch"
      m.mvarId!.assign ep
    catch _ => pure ()
    let q ← mkAppM ``StandardProof.leastAllowed_castAny #[lhs.getAppArgs[2]!, d, h, m]
    let rhs := args.back!
    let new ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``StandardProof.leastAllowed #[lhs.getAppArgs[2]!, d]) rhs)
    let v ← mkEqTrans q new
    g.assign v
    if ← m.mvarId!.isAssigned then replaceMainGoal [new.mvarId!]
    else replaceMainGoal [m.mvarId!,new.mvarId!]
end ParameterFreeReaders.Buchholz.ID

namespace ParameterFreeReaders.Buchholz.ID
elab "apply_proof_safety" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``Eq do throwError "not Eq"
    let lhs := goal.getAppArgs[1]!
    unless lhs.getAppFn.constName? == some ``StandardProof.leastAllowed do throwError "not leastAllowed"
    let d ← withReducible (whnf lhs.getAppArgs.back!)
    let some f := d.getAppFn.constName? | throwError "not proof builder"
    let n := f.appendAfter "_safe"
    unless (← getEnv).contains n do throwError "no safety theorem"
    let lhs' ← mkAppM ``StandardProof.leastAllowed #[lhs.getAppArgs[2]!,d]
    let g ← g.change (← mkEq lhs' goal.getAppArgs.back!)
    let gs ← g.apply (← mkConstWithFreshMVarLevels n)
    replaceMainGoal gs
end ParameterFreeReaders.Buchholz.ID
namespace ParameterFreeReaders.Buchholz.ID
elab "subst_proof_index" : tactic => do
  let g ← getMainGoal
  evalTactic (← `(tactic| subst_vars))
  if (← getGoals).contains g then throwError "no local proof index substitution"
end ParameterFreeReaders.Buchholz.ID
namespace ParameterFreeReaders.Buchholz.ID
private partial def rosterEquality (mem : Expr) : MetaM Expr := do
  let t ← whnf (← inferType mem)
  unless t.getAppFn.constName? == some ``List.Mem do throwError "not list membership"
  let a := t.getAppArgs[1]!
  unless a.isFVar do throwError "roster index already substituted"
  let xs ← whnf t.getAppArgs.back!
  unless xs.getAppFn.constName? == some ``List.cons do throwError "not finite concrete roster"
  let head := xs.getAppArgs[1]!
  let tail ← whnf xs.getAppArgs.back!
  if a == head then throwError "reflexive roster index"
  if tail.getAppFn.constName? == some ``List.nil then
    let iff ← mkAppOptM ``List.mem_singleton #[some t.getAppArgs[0]!,some a,some head]
    return ← mkAppM ``Iff.mp #[iff,mem]
  let neg ← mkAppM ``Not #[← mkEq a head]
  for d in ← getLCtx do
    if ← isDefEq d.type neg then
      let disj ← mkAppM ``List.eq_or_mem_of_mem_cons #[mem]
      let rem ← mkAppM ``Or.resolve_left #[disj,d.toExpr]
      return ← rosterEquality rem
  throwError "no excluded roster head"

elab "singleton_roster_eq" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        let ep ← try
          pure (some (← rosterEquality d.toExpr))
        catch _ => pure none
        if let some eq := ep then
          let (_,g') ← g.note `rosterEq eq
          replaceMainGoal [g']
          evalTactic (← `(tactic| subst_vars))
          return
    throwError "no uniquely selected roster index"
end ParameterFreeReaders.Buchholz.ID
namespace ParameterFreeReaders.Buchholz.ID
elab "apply_support_assumption" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``Eq do throwError "not support Eq"
    let lhs := goal.getAppArgs[1]!
    unless lhs.getAppFn.constName? == some ``StandardProof.leastAllowed do throwError "not leastAllowed"
    let d ← withReducible (whnf lhs.getAppArgs.back!)
    let .fvar f := d.getAppFn | throwError "not local proof schema"
    for h in ← getLCtx do
      if h.type.containsFVar f && (← isProp h.type) then
        let saved ← saveState
        try
          let gs ← g.apply h.toExpr
          replaceMainGoal gs
          return
        catch _ => saved.restore
    throwError "no support hypothesis"
end ParameterFreeReaders.Buchholz.ID
