import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveRuntime
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.OracleRelativePackedPRA
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyNamedSource
open Lean Meta Elab Command Term Tactic
namespace ParameterFreeReaders.Buchholz.ID
private partial def relativeReadyContract (history op val : Expr) : MetaM (Option Expr) := do
  let ty ← inferType val
  if ty.getAppFn.constName? == some ``Candidates.AliasWitnessProof then
    return some (← mkAppM ``Candidates.AliasWitnessProof.ready #[val,history,op])
  forallTelescopeReducing ty fun ys out => do
    let out ← whnf out
    if out.getAppFn.constName? != some ``StandardProof then return none
    let r ← mkAppM ``Candidates.PRAReady #[history,op,mkAppN val ys]
    let hs ← ys.filterMapM (relativeReadyContract history op)
    return some (← mkForallFVars ys (hs.foldr (fun h t=>Expr.forallE `ready h t .default) r))

elab "apply_relative_clause_library" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    unless goal.getAppFn.constName? == some ``Candidates.ClauseProof do throwError "not literal clause"
    for n in [``Candidates.eqReflAtomicPRA, ``Candidates.eqSymPRA, ``Candidates.eqToSuccLtPRA,
      ``Candidates.impossibleZeroOnePRA, ``Candidates.eqSuccReflectPRA, `ParameterFreeReaders.Buchholz.ID.Candidates.relativeTrichotomyPRA, `ParameterFreeReaders.Buchholz.ID.Candidates.ltTransportTargetPRA, `ParameterFreeReaders.Buchholz.ID.Candidates.successorSplitClausePRA] do
      let saved ← saveState
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels n)
        replaceMainGoal gs
        return
      catch _ => saved.restore
    throwError "no relative checked clause"

elab "apply_exact_relative_ready" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    unless goal.getAppFn.constName? == some ``Candidates.PRAReady do throwError "not readiness"
    let ga := goal.getAppArgs
    let d := ga.back!.consumeMData
    let some f := d.getAppFn.constName? | throwError "not named proof"
    let candidate := f.appendAfter "_ready"
    unless (← getEnv).contains candidate do throwError "no named readiness"
    let mut args : Array (Name × Expr) := #[]
    let mut ty ← inferType d.getAppFn
    for a in d.getAppArgs do
      let ty' ← whnf ty
      match ty' with
      | .forallE n _ body _ =>
        args := args.push (n,a)
        ty := body.instantiate1 a
      | _ => throwError "source arguments not in telescope"
    let mut th ← mkConstWithFreshMVarLevels candidate
    for _ in [:256] do
      let ht ← whnf (← inferType th)
      match ht with
      | .forallE n dom _ _ =>
        let a? := if n==`history then some ga[0]! else if n==`op then some ga[1]!
          else (args.find? fun pair=>pair.1==n).map Prod.snd
        match a? with
        | none => break
        | some a =>
          unless ← isDefEq (← inferType a) dom do break
          th := mkApp th a
      | _ => break
    let gs ← g.apply th
    replaceMainGoal gs

elab "relative_formula_simp" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.getAppFn.constName? == some ``Candidates.PRAReady ||
       ty.getAppFn.constName? == some ``Candidates.ClauseProof then
      throwError "do not unfold proof or literal clause"
    evalTactic (← `(tactic| simp (disch := (first | assumption | rfl))
      [Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,List.map_map,Function.comp_def, *]))

private def runReadyRelative (f : Syntax.Ident) : CommandElabM Unit := do
  let fn ← resolveGlobalConstNoOverload f
  liftTermElabM do
    let c ← mkConstWithFreshMVarLevels fn
    let target ← withLocalDeclD `history (← mkAppM ``Aperture.Bridge.PR #[mkNatLit 2]) fun h=>do
      withLocalDeclD `op (← mkAppM ``Aperture.Bridge.PR #[mkNatLit 3]) fun op=>do
        let rt ← mkAppM ``Candidates.runtimeTruth #[h,op]
        let rec loop : Nat → Expr → Array Expr → MetaM Expr
          | 0, _, _ => throwError "source binder budget"
          | fuel+1, f, ys => do
            let ty ← whnf (← inferType f)
            match ty with
            | .forallE n dom _ bi =>
              if n==`truth then loop fuel (mkApp f rt) ys
              else if (n==`lt || (n==`r && (["natAccBaseAt", "natAccStepAt", "natAccAllAt", "leastNumberAt", "rowStableProgressAt", "rowEqualityAt", "natNoPersistentAt", "excludePersistentBadAt"].contains (fn.toString.splitOn "." |>.getLast!)))) && dom.isConstOf ``Nat then loop fuel (mkApp f (mkConst ``Candidates.ltSymbol)) ys
              else if n==`eq && dom.isConstOf ``Nat then loop fuel (mkApp f (mkConst ``Candidates.eqSymbol)) ys
              else withLocalDecl n bi dom fun x=>loop fuel (mkApp f x) (ys.push x)
            | _ =>
              let some t ← relativeReadyContract h op f | throwError "not proof builder"
              let hs ← ys.filterMapM (relativeReadyContract h op)
              mkForallFVars (#[h,op]++ys) (hs.foldr (fun h t=>Expr.forallE `ready h t .default) t)
  
        loop 99 c #[]
    let m ← mkFreshExprSyntheticOpaqueMVar target
    let s := mkIdent fn
    let tac ← `(tactic| (intros; unfold $s:ident; all_goals (repeat' first
      | assumption
      | contradiction
      | strip_ready_id
      | strip_ready_cast
      | apply_exact_relative_ready
      | apply_proof_ready
      | apply_ready_assumption
      | apply_clause_library
      | apply_relative_clause_library
      | ready_atom_trivial
      | intro_ready_aux
      | rfl
      | apply And.intro
      | split
      | singleton_roster_eq
      | subst_proof_index
      | relative_formula_simp)))
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do
      throwError "Readiness derivation incomplete: {gs}"
    let proof ← instantiateMVars m
    let name := fn.appendAfter "_ready"
    addDecl (.thmDecl {name, levelParams := [], type:=target, value:=proof})

elab "derive_ready_relative " f:ident : command => runReadyRelative f
end ParameterFreeReaders.Buchholz.ID
