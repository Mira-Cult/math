import ParameterFreeReaders.BuchholzIDProofSafetyTactic
import ParameterFreeReaders.BuchholzIDProofSafety
open Lean Meta Elab Command Term Tactic
namespace ParameterFreeReaders.Buchholz.ID

private def mkSafe (allow val : Expr) : MetaM (Option Expr) := do
  let ty ← inferType val
  forallTelescopeReducing ty fun ys out => do
    let out ← whnf out
    if out.getAppFn.constName? != some ``StandardProof then return none
    let b ← mkAppM ``StandardProof.leastAllowed #[allow, mkAppN val ys]
    return some (← mkForallFVars ys (← mkEq b (mkConst ``Bool.true)))

private def runSafetyDerivation (f : Syntax.Ident) (fast : Bool) : CommandElabM Unit := do
  let fn ← resolveGlobalConstNoOverload f
  liftTermElabM do
    let c ← mkConstWithFreshMVarLevels fn
    let ct ← inferType c
    let target ← forallTelescopeReducing ct fun xs _ => do
      withLocalDeclD `allow (← mkArrow (mkConst ``Nat) (mkConst ``Bool)) fun allow => do
        let some target ← mkSafe allow (mkAppN c xs) | throwError "not a source proof {fn}"
        let hs ← xs.filterMapM (fun x=>mkSafe allow x)
        mkForallFVars (xs.push allow) (hs.foldr (fun h t=>Expr.forallE `h h t .default) target)
    let m ← mkFreshExprSyntheticOpaqueMVar target
    let s := mkIdent fn
    let tac ← if fast then
      `(tactic| (intros; unfold $s:ident; all_goals repeat' first | assumption | strip_proof_cast | apply_proof_safety | apply_support_assumption | simp only [StandardProof.leastAllowed, id, Bool.and_eq_true, Bool.true_and, Bool.and_true] | (intro) | singleton_roster_eq | subst_proof_index | apply And.intro | split | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename,List.map_map,Function.comp_def, *]))
    else
      `(tactic| (intros; simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [$s:term, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]; all_goals repeat' first | assumption | strip_proof_cast | apply_proof_safety | apply_support_assumption | (intro) | singleton_roster_eq | subst_proof_index | constructor | split | (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at *; subst_vars) | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def, StandardProof.leastAllowed, *]))
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do
      throwError "Safety derivation incomplete: {gs}"
    let proof ← instantiateMVars m
    let name := fn.appendAfter "_safe"
    addDecl (.thmDecl {name, levelParams := [], type:=target, value:=proof})
    let attr ← `(attr| simp)
    Elab.Term.applyAttributes name #[{name:=`simp, stx:=attr, kind:=.global}]
elab "derive_safety " f:ident : command => runSafetyDerivation f false
elab "derive_safety_fast " f:ident : command => runSafetyDerivation f true
end ParameterFreeReaders.Buchholz.ID
