import LeanToPRA.Proof

/-! Quote ordinary model-uniform Lean statements. The quotation is an
untrusted elaborator; the produced proof is checked using the actual
all-PRA-model completeness theorem. Unsupported syntax is rejected.
No new axiom and no promise of a numerical proof-code printer. -/
set_option autoImplicit false
namespace LeanToPRA
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge
open Lean Meta Elab Term

structure Compiled where
  formula : Fm
  derivation : Derives plain [] formula

private def mkIndex (n i : Nat) : MetaM Expr := do
  let mut pf := mkApp (mkConst ``Nat.le.refl) (mkNatLit (i+1))
  for _ in List.range (n-(i+1)) do
    pf ← mkAppM ``Nat.le.step #[pf]
  mkAppM ``Fin.mk #[mkNatLit i,pf]

private def mkVector (ts : List Expr) : MetaM Expr := do
  let nil := mkApp (mkConst ``Fin.elim0 [Level.succ Level.zero]) (mkConst ``Tm)
  ts.foldrM (fun t vs => mkAppM ``Aperture.PRA.push #[t,vs]) nil

private def variableIndex (xs : Array Expr) (e : Expr) : Option Nat :=
  (xs.toList.idxOf? e)

/-- The reifier only recognizes actual model terms. Model-independent
PR programs may be arbitrary local parameters. -/
partial def quoteTm (xs : Array Expr) (e : Expr) : MetaM Expr := do
  if let some i := variableIndex xs e then
    return mkApp (mkConst ``Tm.var) (mkNatLit i)
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``Aperture.PRA.lit && args.size=3 then
    return mkApp (mkConst ``Tm.numeral) args[2]!
  let e ← whnf e
  if let some i := variableIndex xs e then
    return mkApp (mkConst ``Tm.var) (mkNatLit i)
  let args := e.getAppArgs
  let descriptor :=
    if e.getAppFn.isConstOf ``Aperture.PRA.Ops.eval && args.size=5 then
      some (args[2]!,args[3]!,args[4]!)
    else match e.getAppFn with
      | .proj ``Aperture.PRA.Ops 0 _ =>
        if args.size=3 then some (args[0]!,args[1]!,args[2]!) else none
      | _ => none
  if let some (arity,f,v) := descriptor then
    let some n ← getNatValue? arity | throwError "PRA quotation: PR arity is not a fixed numeral in {e}"
    let ts ← (List.range n).mapM fun i => do
      quoteTm xs (← whnf (mkApp v (← mkIndex n i)))
    match ts with
    | [] =>
      if f.getAppFn.isConstOf ``Aperture.Bridge.PR.zero then pure (mkConst ``Tm.zero)
      else mkAppM ``Tm.op #[f,←mkVector ts]
    | [a] => mkAppM ``Tm.one #[f,a]
    | [a,b] => mkAppM ``Tm.two #[f,a,b]
    | [a,b,c] => mkAppM ``Tm.three #[f,a,b,c]
    | _ => mkAppM ``Tm.op #[f,←mkVector ts]
  else
    throwError "PRA quotation: unsupported model term {e}; expose a fixed PR program using eval/at1/at2/at3, or provide a checked model-uniform lemma"

partial def quoteFm (xs : Array Expr) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let as := e.getAppArgs
  if e.getAppFn.isConstOf ``Eq && as.size=3 then
    mkAppM ``Fm.eq #[←quoteTm xs as[1]!,←quoteTm xs as[2]!]
  else if e.isConstOf ``False then
    pure (mkConst ``Fm.bot)
  else if e.getAppFn.isConstOf ``And && as.size=2 then
    mkAppM ``Fm.conj #[←quoteFm xs as[0]!,←quoteFm xs as[1]!]
  else if e.getAppFn.isConstOf ``Or && as.size=2 then
    mkAppM ``Fm.disj #[←quoteFm xs as[0]!,←quoteFm xs as[1]!]
  else if e.getAppFn.isConstOf ``Not && as.size=1 then
    mkAppM ``Fm.neg #[←quoteFm xs as[0]!]
  else if let .forallE _ p q _ := e then
    if q.hasLooseBVars then
      throwError "PRA quotation: dependent quantifier is not a quantifier-free matrix"
    else
      mkAppM ``Fm.imp #[←quoteFm xs p,←quoteFm xs q]
  else
    let reduced ← whnf e
    if reduced == e then
      throwError "PRA quotation: unsupported proposition {e}; the target is the original quantifier-free calculus"
    else quoteFm xs reduced

/-- Find the initial object variables of an ordinary theorem. Implication
hypotheses remain part of the generated matrix, not free assumptions. -/
private partial def peel (M : Expr) (xs : Array Expr) (e : Expr)
    (k : Array Expr → Expr → MetaM (Expr × Nat)) : MetaM (Expr × Nat) := do
  let e ← whnf e
  match e with
  | .forallE name ty body info =>
    if ← isDefEq ty M then
      withLocalDecl name info ty fun x => peel M (xs.push x) (body.instantiate1 x) k
    else k xs e
  | _ => k xs e

/-- Elaborate a model-uniform theorem with three initial binders
(type, Ops, Model), followed by ordinary model variables. Formula
construction and theorem readback are separate; Lean checks the latter. -/
elab "pra_quote " h:term : term => do
  let proof ← elabTerm h none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← inferType proof
  let (form, count) ← forallBoundedTelescope ty (some 3) fun bs rest => do
    unless bs.size == 3 do
      throwError "PRA quotation expects ∀ (M : Type) [Ops M] [Model M], ..."
    let m := bs[0]!
    let opsTy ← mkAppM ``Aperture.PRA.Ops #[m]
    unless ← isDefEq (←inferType bs[1]!) opsTy do
      throwError "PRA quotation expects an arbitrary Ops instance"
    let modelTy ← mkAppOptM ``Aperture.PRA.Model #[some m,some bs[1]!]
    unless ← isDefEq (←inferType bs[2]!) modelTy do
      throwError "PRA quotation expects an arbitrary Model instance"
    peel m #[] rest fun xs body => do
      let f ← quoteFm xs body
      pure (f,xs.size)
  let formStx ← exprToSyntax form
  let hStx ← exprToSyntax proof
  let m:=mkIdent `modelType
  let ops:=mkIdent `modelOps
  let model:=mkIdent `modelLaws
  let v:=mkIdent `valuation
  let vals←(List.range count).toArray.mapM fun i=>`($v $(quote i))
  let result ← `((⟨$formStx, by
      apply Aperture.PRA.Object.ofModelsClosed
      intro $m $ops $model $v
      first
      | apply $hStx
      | simp only [pra_surface_eval,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ] <;>
          apply $hStx
      | let proofFn := $hStx
        have h := @proofFn $m $ops $model $vals*
        simpa only [pra_surface_eval,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ] using h⟩ : Compiled))
  elabTerm result (some (mkConst ``Compiled))

end LeanToPRA
