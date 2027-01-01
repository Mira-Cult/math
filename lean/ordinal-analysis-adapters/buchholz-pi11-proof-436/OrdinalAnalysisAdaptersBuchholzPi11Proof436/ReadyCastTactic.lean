import Lean
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralStrongInductionReady
open Lean Meta Elab Tactic
namespace ParameterFreeReaders.Buchholz.ID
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

elab "strip_ready_cast" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let goal := goal.consumeMData
    let args := goal.getAppArgs
    unless goal.getAppFn.constName? == some ``Candidates.PRAReady do throwError "not PRAReady"
    let p := (← withReducible (whnf args.back!)).consumeMData
    unless p.getAppFn.constName? == some ``cast || p.getAppFn.constName? == some ``Eq.mp || p.getAppFn.constName? == some ``Eq.mpr do
      throwError "not cast"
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
    let new ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Candidates.PRAReady #[args[0]!,args[1]!,d])
    let q ← mkAppM ``Candidates.PRAReady.castType #[m,h,d,new]
    g.assign q
    if ← m.mvarId!.isAssigned then replaceMainGoal [new.mvarId!]
    else replaceMainGoal [m.mvarId!,new.mvarId!]
end ParameterFreeReaders.Buchholz.ID
