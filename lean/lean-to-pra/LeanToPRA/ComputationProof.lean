import LeanToPRA.PRDefinition
import LeanToPRA.NatCertificate
set_option autoImplicit false
namespace LeanToPRA.ComputationProof
open Aperture.PRA Aperture.PRA.Object
open Aperture.PRA.Object.Certificates Aperture.PRA.Object.Certificates.Compact
open Lean Meta Elab Command Term

/-- Soundness provides model readback of actual constructive data, not
completeness-based extraction of that data. -/
theorem compiledReadback (p : Compiled) {M : Type} [Ops M] [Model M]
    (ν : Nat→M) : p.formula.holds ν :=
  sound p.derivation (fun _ h=>False.elim h) ν (by intro _ h; simp at h)

/-- Compile an ordinary definitional equality whose two source terms may
reduce differently in an arbitrary PR model. The actual source proof must
be a reflexivity constructor. The target itself is certified by independent
original PR computation rules, not by assuming standard-model equality. -/
private def compileComputation (decl : Name) (requireRefl : Bool) : CommandElabM Unit := do
  let m := mkIdent `M
  let (xs,p)←liftTermElabM (NatProof.sourceShape decl)
  let form←liftTermElabM do
    let ci←getConstInfo decl
    let some body:=ci.value? (allowOpaque:=true) |
      throwError "PR computation: source proof body unavailable"
    if requireRefl then
      forallTelescope ci.type fun bs _=>do
        let proof:=(mkAppN body bs).headBeta
        unless proof.getAppFn.isConstOf ``Eq.refl || proof.getAppFn.isConstOf ``rfl do
          throwError "PR computation: source theorem is not a reflexivity proof"
    let typ ← if xs.isEmpty then
        `(∀ ($m : Type) [Ops $m] [Model $m], $p)
      else `(∀ ($m : Type) [Ops $m] [Model $m] ($xs* : $m), $p)
    let ty←elabTerm typ none
    synthesizeSyntheticMVarsNoPostponing
    forallTelescope ty fun bs body=>LeanToPRA.quoteFm (bs.extract 3 bs.size) body
  -- A semantic proof artifact and a constructive computation certificate
  -- can be requested in either order. Verify the existing artifact's
  -- exact formula against the freshly reified source before reusing it.
  let prior := LeanToCalculus.cached (←getEnv) `PRA.NatProof decl
  if let some a := prior then
    liftTermElabM do
      let existing ← mkAppM ``Compiled.formula #[mkConst a.target]
      unless ← isDefEq existing form do
        throwError "PR computation: cached proof formula differs from the exact source formula"
  if let some a := LeanToCalculus.cached (←getEnv) `PRA.NatCertificate decl then
    logInfo m!"PR computation: reusing checked certificate {a.target}"
    return
  let fname:=decl.appendAfter "_nat_formula"
  -- The actual closed quotation is installed directly, preserving its AST.
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name:=fname, levelParams:=[], type:=mkConst ``Fm, value:=form,
      hints:=.regular 0, safety:=.safe }
  let fid:=mkIdent fname
  let j←`((⟨[],$fid⟩ : Judgment))
  let fuel:=quote (NatCertificate.pra.compactFuel.get (←getOptions))
  let stream←liftTermElabM do
    let e←elabTerm (← `(encodePacked (produce (proveEquation [] $fuel $fid) $j))) none
    synthesizeSyntheticMVarsNoPostponing
    NatCertificate.emitTokens (←instantiateMVars e)
  let artifact←NatCertificate.emitCertificate decl j stream
  if prior.isSome then
    modifyEnv (LeanToCalculus.artifactCache.addEntry · ⟨decl,`PRA.NatCertificate,artifact⟩)
    return
  let art:=mkIdent artifact
  let target:=decl.appendAfter "_nat_pra"
  let name:=mkIdent ((Name.str .anonymous "_root_")++target)
  elabCommand (← `(def $name : Compiled := ⟨$fid,($art).derives⟩))
  let tid:=mkIdent target
  let model:=decl.appendAfter "_nat_model"
  let mid:=mkIdent ((Name.str .anonymous "_root_")++model)
  let mut v : TSyntax `term ← `(Aperture.PRA.Z)
  for i in (List.range xs.size).reverse do
    let x:=xs[i]!
    v←`(if k=$(quote i) then $x else $v)
  if xs.isEmpty then
    elabCommand (← `(theorem $mid ($m : Type) [Ops $m] [Model $m] : $p := by
      have h := compiledReadback (M := $m) $tid (fun k=> $v)
      unfold $tid $fid at h
      simp only [pra_surface_eval,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,lit,ite_eq_left,ite_eq_right] at h
      exact h))
  else
    elabCommand (← `(theorem $mid ($m : Type) [Ops $m] [Model $m] ($xs* : $m) : $p := by
      have h := compiledReadback (M := $m) $tid (fun k=> $v)
      unfold $tid $fid at h
      simp only [pra_surface_eval,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,lit,ite_eq_left,ite_eq_right] at h
      exact h))
  if (←get).messages.hasErrors then throwError "PR computation: exact model readback failed"
  let axioms←Lean.collectAxioms model
  unless axioms.all (fun a=>[`propext,`Classical.choice,`Quot.sound].contains a) do
    throwError "PR computation: unsupported proof axioms {axioms}"
  modifyEnv (LeanToCalculus.artifactCache.addEntry · ⟨decl,`PRA.NatProof,target⟩)
  modifyEnv (LeanToCalculus.artifactCache.addEntry · ⟨decl,`PRA.NatCertificate,artifact⟩)

elab "pra_compile_nat_computation " source:ident : command => do
  compileComputation (←resolveGlobalConstNoOverload source) true

/-- Explicit independent proof generation for a declared source equation.
Unlike the reflexivity frontend this does not claim to translate the
source proof body: the original PR checker must certify the equation. -/
elab "pra_certify_nat_computation " source:ident : command => do
  compileComputation (←resolveGlobalConstNoOverload source) false

end LeanToPRA.ComputationProof
