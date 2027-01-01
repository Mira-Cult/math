import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveDischarge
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

elab "cases_witness" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if (← whnf d.type).getAppFn.constName? == some ``Candidates.WitnessData then
          evalTactic (← `(tactic| cases $(mkIdent d.userName):ident))
          return
private def runReadyCases (f : Syntax.Ident) : CommandElabM Unit := do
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
    let tac ← `(tactic| (intros; cases_witness; all_goals unfold $s:ident; all_goals (repeat' first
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
      | simp (disch := (first | assumption | rfl)) [Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,List.map_map,Function.comp_def, *])))
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do
      throwError "Readiness derivation incomplete: {gs}"
    let proof ← instantiateMVars m
    let name := fn.appendAfter "_ready"
    addDecl (.thmDecl {name, levelParams := [], type:=target, value:=proof})

elab "derive_ready_cases " f:ident : command => runReadyCases f
end ParameterFreeReaders.Buchholz.ID
