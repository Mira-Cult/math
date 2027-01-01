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

private def runReadyRuntime (f : Syntax.Ident) : CommandElabM Unit := do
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
              else if n==`lt && dom.isConstOf ``Nat then loop fuel (mkApp f (mkConst ``Candidates.ltSymbol)) ys
              else if n==`eq && dom.isConstOf ``Nat then loop fuel (mkApp f (mkConst ``Candidates.eqSymbol)) ys
              else withLocalDecl n bi dom fun x=>loop fuel (mkApp f x) (ys.push x)
            | _ =>
              let some t ← readyContract h op f | throwError "not proof builder"
              let hs ← ys.filterMapM (readyContract h op)
              mkForallFVars (#[h,op]++ys) (hs.foldr (fun h t=>Expr.forallE `ready h t .default) t)
  
        loop 99 c #[]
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
      | simp (disch := (first | assumption | rfl)) [Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,List.map_map,Function.comp_def, *])))
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do
      throwError "Readiness derivation incomplete: {gs}"
    let proof ← instantiateMVars m
    let name := fn.appendAfter "_ready"
    addDecl (.thmDecl {name, levelParams := [], type:=target, value:=proof})

elab "derive_ready_runtime " f:ident : command => runReadyRuntime f
end ParameterFreeReaders.Buchholz.ID
