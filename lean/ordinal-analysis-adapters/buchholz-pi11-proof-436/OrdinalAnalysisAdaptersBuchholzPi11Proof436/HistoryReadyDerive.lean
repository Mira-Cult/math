import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryPaddingPRA
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyLogic
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralStrongInductionReady
import ParameterFreeReadersCoding.HistoryVirtualClosure
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
namespace PRAReady
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem clause (ps ns : List ND.Atom) (h : ∀ env,(∀ a∈ns,a.holds truth env)→∃ a∈ps,a.holds truth env)
    (hr : ClauseProof history op (ps.map (fun a=>a.form true)++ns.map (fun a=>a.form false))) :
    PRAReady history op (ND.clause (B:=B) ps ns h) := by
  unfold ND.clause
  apply PRAReady.atomic; exact hr
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
open Lean Meta Elab Command Term Tactic
namespace ParameterFreeReaders.Buchholz.ID
elab "apply_history_clause" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    unless goal.getAppFn.constName? == some ``Candidates.ClauseProof do throwError "not clause"
    for n in [``Candidates.coneEqLowerPRA,
        ``Candidates.branchConePRA,
        ``Candidates.branchValidPRA,
        ``Candidates.endpointReachPRA,
        ``Candidates.endpointStepPRA,
        ``Candidates.splitLtPRA,
        ``Candidates.splitBranchPRA,
        ``Candidates.parentSplitPRA,
        ``Candidates.reachValidPRA,
        ``Candidates.initialReachPRA,
        ``Candidates.padPositivePRA,
        ``Candidates.padValidPRA,
        ``Candidates.padLtPRA,
        ``Candidates.rootOutsidePositivePRA,
        ``Candidates.rootOutsideValidPRA,
        ``Candidates.topPositivePRA,
        ``Candidates.rootConePRA] do
      let saved ← saveState
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels n)
        replaceMainGoal gs
        return
      catch _ => saved.restore
    throwError "no matching checked history clause"
elab "apply_history_ready_head" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``Candidates.PRAReady do throwError "not ready"
    let ds := goal.getAppArgs
    let d ← withReducible (whnf ds.back!)
    let some f := d.getAppFn.constName? | throwError "not builder"
    let stem := f.toString.splitOn "." |>.getLast!
    for n in [f.appendAfter "_ready", Name.str `ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady stem] do
      if (← getEnv).contains n then
        let saved ← saveState
        try
          let g' ← g.change (← mkAppM ``Candidates.PRAReady #[ds[0]!,ds[1]!,d])
          let gs ← g'.apply (← mkConstWithFreshMVarLevels n)
          replaceMainGoal gs
          return
        catch _ => saved.restore
    throwError "no actual builder readiness: {f}"
elab "split_history_term" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let isEq := goal.getAppFn.constName? == some ``Eq
    if !isEq then
      unless goal.getAppFn.constName? == some ``Candidates.PRAReady do throwError "not index equation or proof"
      let d ← withReducible (whnf goal.getAppArgs.back!)
      unless d.getAppFn.constName? == some ``NTerm.rec || d.getAppFn.constName? == some ``NTerm.casesOn do throwError "not numerical recursor"
    for decl in ← getLCtx do
      if !decl.isImplementationDetail && decl.type == Lean.mkConst ``NTerm && goal.containsFVar decl.fvarId then
        let gs ← g.cases decl.fvarId
        replaceMainGoal (gs.toList.map (·.mvarId))
        return
    throwError "no numerical term"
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

private def runHistoryReadyDerivation (f : Syntax.Ident) : CommandElabM Unit := do
  let fn ← resolveGlobalConstNoOverload f
  liftTermElabM do
    let c ← mkConstWithFreshMVarLevels fn
    let ct ← inferType c
    let target ← forallTelescopeReducing ct fun xs _ => do
      let args ← xs.mapM fun x=>do return ((← x.fvarId!.getDecl).userName,x)
      let some (_,p) := args.find? (fun (n,_)=>n==`p) | throwError "No comparator"
      let some (_,t) := args.find? (fun (n,_)=>n==`t) | throwError "No term"
      let h ← mkAppM ``ParameterFreeReaders.Numeric.augmentedHistoryPR #[p,t]
      let some target ← readyContract h p (mkAppN c xs) | throwError "not source proof"
      let hs ← xs.filterMapM (fun x=>readyContract h p x)
      let mut eqs := #[]
      for (n,x) in args do
        let sym := if n == `lt then some ``Candidates.ltSymbol else if n == `eq then some ``Candidates.eqSymbol else if n == `step then some ``Candidates.stepSymbol else none
        if let some name := sym then
          eqs := eqs.push (← mkEq x (mkConst name))
      mkForallFVars xs ((eqs.toList++hs.toList).foldr (fun h t=>Expr.forallE `ready h t .default) target)
    let m ← mkFreshExprSyntheticOpaqueMVar target
    let s := mkIdent fn
    let tac ← `(tactic| (intros; try subst_vars; unfold $s:ident; all_goals (repeat' first
      | assumption
      | strip_ready_id
      | strip_ready_cast
      | apply_history_ready_head
      | apply_ready_assumption
      | apply_history_clause
      | apply_clause_library
      | ready_atom_trivial
      | intro_ready_aux
      | rfl
      | apply And.intro
      | split
      | singleton_roster_eq
      | subst_proof_index
      | split_history_term
      | simp only [StandardProof.atomicRoster,List.mem_nil_iff,List.not_mem_nil,List.mem_append,
          or_false,false_or,Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,
          List.map_map,Function.comp_def, *]
)))
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do
      throwError "Readiness derivation incomplete: {gs}"
    let proof ← instantiateMVars m
    let name := fn.appendAfter "_ready"
    addDecl (.thmDecl {name, levelParams := [], type:=target, value:=proof})

elab "derive_history_ready " f:ident : command => runHistoryReadyDerivation f
end ParameterFreeReaders.Buchholz.ID
