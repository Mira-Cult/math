import Lean
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.TerminalDrawPRA
import ParameterFreeReaders.BuchholzIDProofSafetyTactic
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
def AliasWitnessProof.ready {B : Bank} {truth : Nat→List Nat→Bool} {s : RuntimeSymbols} {names : Nat→Formula} {i : Nat} {A : NamedTy}
    (C : AliasWitnessProof B truth s names i A) (history : PR 2) (op : PR 3) : Prop :=
  (∀ ρ,PRAReady history op (C.complete ρ)) ∧ ∀ ρ v W Q,PRAReady history op (C.sound ρ v W Q)
end ParameterFreeReaders.Buchholz.ID.Candidates
open Lean Meta Elab Command Term Tactic
namespace ParameterFreeReaders.Buchholz.ID

private partial def readyContract (history op val : Expr) : MetaM (Option Expr) := do
  let ty ← inferType val
  if ty.getAppFn.constName? == some ``Candidates.AliasWitnessProof then
    return some (← mkAppM ``Candidates.AliasWitnessProof.ready #[val,history,op])
  forallTelescopeReducing ty fun ys out => do
    let out ← whnf out
    if out.getAppFn.constName? != some ``StandardProof then return none
    let r ← mkAppM ``Candidates.PRAReady #[history,op,mkAppN val ys]
    let hs ← ys.filterMapM (readyContract history op)
    return some (← mkForallFVars ys (hs.foldr (fun h t=>Expr.forallE `ready h t .default) r))

elab "apply_proof_ready" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``Candidates.PRAReady do throwError "not PRAReady"
    let d := goal.getAppArgs.back!.consumeMData
    let d ← withReducible (whnf d)
    let some f := d.getAppFn.constName? | throwError "not proof builder"
    let stem := f.toString.splitOn "." |>.getLast!
    let handwritten := Name.str `ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady stem
    let candidate := f.appendAfter "_ready"
    let names := [candidate, handwritten]
    for n in names do
      if (← getEnv).contains n then
        let saved ← saveState
        try
          let gs ← g.apply (← mkConstWithFreshMVarLevels n)
          replaceMainGoal gs
          return
        catch _ => saved.restore
    throwError "no applicable readiness theorem for {f}"

elab "apply_ready_assumption" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``Candidates.PRAReady do throwError "not PRAReady"
    let d ← withReducible (whnf goal.getAppArgs.back!)
    let .fvar f := d.getAppFn | throwError "not local proof schema"
    for h in ← getLCtx do
      if h.type.containsFVar f && (← isProp h.type) then
        let saved ← saveState
        try
          let gs ← g.apply h.toExpr
          replaceMainGoal gs
          return
        catch _ => saved.restore
    throwError "no readiness hypothesis"

elab "apply_clause_library" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    unless goal.getAppFn.constName? == some ``Candidates.ClauseProof do throwError "not literal clause"
    for n in [`ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady.numeralLiteralClause,
        `ParameterFreeReaders.Buchholz.ID.Candidates.pathLengthPosPRA,
        `ParameterFreeReaders.Buchholz.ID.Candidates.pathLastLtPRA,
        `ParameterFreeReaders.Buchholz.ID.Candidates.notLTZeroClausePRA,
        `ParameterFreeReaders.Buchholz.ID.Candidates.succNotLessOnePRA,
        `ParameterFreeReaders.Buchholz.ID.Candidates.lessOneEqZeroPRA] do
      if (← getEnv).contains n then
        let saved ← saveState
        try
          let gs ← g.apply (← mkConstWithFreshMVarLevels n)
          replaceMainGoal gs
          return
        catch _ => saved.restore
    throwError "no checked matching literal clause"

elab "strip_ready_id" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``Candidates.PRAReady do throwError "not PRAReady"
    let args := goal.getAppArgs
    let d := (← withReducible (whnf args.back!)).consumeMData
    unless d.getAppFn.constName? == some ``id do throwError "not id"
    let ds := d.getAppArgs
    let p := ds[1]!.beta (ds.extract 2 ds.size)
    let new ← g.change (← mkAppM ``Candidates.PRAReady #[args[0]!,args[1]!,p])
    replaceMainGoal [new]

elab "intro_ready_aux" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    if goal.getAppFn.constName? == some ``Candidates.PRAReady then throwError "do not unfold PRAReady"
    evalTactic (← `(tactic| intro))

elab "ready_atom_trivial" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    if goal.getAppFn.constName? != some ``Candidates.PRAReady then throwError "not ready goal"
    evalTactic (← `(tactic| (intro a ha; contradiction)))

private def runReadyDerivation (f : Syntax.Ident) : CommandElabM Unit := do
  let fn ← resolveGlobalConstNoOverload f
  liftTermElabM do
    let c ← mkConstWithFreshMVarLevels fn
    let ct ← inferType c
    let target ← forallTelescopeReducing ct fun xs _ => do
      let args ← xs.mapM fun x=>do return ((← x.fvarId!.getDecl).userName,x)
      let h := args.find? (fun (n,_)=>n==`history)
      let op := args.find? (fun (n,_)=>n==`p || n==`op)
      let mkTarget := fun h op ext => do
        let some target ← readyContract h op (mkAppN c xs) | throwError "not source proof"
        let hs ← xs.filterMapM (fun x=>readyContract h op x)
        mkForallFVars (xs++ext) (hs.foldr (fun h t=>Expr.forallE `ready h t .default) target)
      match h,op with
      | some (_,h),some (_,op)=>mkTarget h op #[]
      | _,_=> 
        let pr2 ← mkAppM ``Aperture.Bridge.PR #[mkNatLit 2]
        let pr3 ← mkAppM ``Aperture.Bridge.PR #[mkNatLit 3]
        withLocalDeclD `history pr2 fun h=>
          withLocalDeclD `op pr3 fun op=>mkTarget h op #[h,op]
    let m ← mkFreshExprSyntheticOpaqueMVar target
    let s := mkIdent fn
    let tac ← `(tactic| (intros; unfold $s:ident; all_goals (repeat' first
      | assumption
      | strip_ready_id
      | strip_ready_cast
      | apply_proof_ready
      | apply_ready_assumption
      | apply_clause_library
      | ready_atom_trivial
      | intro_ready_aux
      | rfl
      | apply And.intro
      | split
      | singleton_roster_eq
      | subst_proof_index
      | simp only [StandardProof.atomicRoster,List.mem_nil_iff,List.not_mem_nil,List.mem_append,
          or_false,false_or,Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,
          List.map_map,Function.comp_def, *]
      | simp [Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,List.map_map,Function.comp_def])))
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do
      throwError "Readiness derivation incomplete: {gs}"
    let proof ← instantiateMVars m
    let name := fn.appendAfter "_ready"
    addDecl (.thmDecl {name, levelParams := [], type:=target, value:=proof})

elab "derive_ready " f:ident : command => runReadyDerivation f
end ParameterFreeReaders.Buchholz.ID
