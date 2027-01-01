import OrdinalAnalysisAdaptersPASchematic436.GeneralTemplateSpecialization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.L2
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem templateTermAbsent (E:Nat→PR k)(v:Fin k→M)(z:M)(t:NTerm)
    (h:∀i,at2 varPR (G (eval (E i) v)) z=Z):
    at2 varPR (G (eval (templateTerm E t) v)) z=Z := by
  induction t with
  | var x=>exact h x
  | zero=>rw [templateTerm,rawZero,varZero]
  | succ t ih=>rw [templateTerm,rawSucc,varSucc,ih]
  | add t u ih jh=>rw [templateTerm,rawAdd,varBinary _ _ _ _ (Or.inl rfl),ih,jh,condZ]
  | mul t u ih jh=>rw [templateTerm,rawMul,varBinary _ _ _ _ (Or.inr rfl),ih,jh,condZ]

/-- A missing free variable in every supplied canonical term argument
remains missing from the actual normalized graph-law formula. This is
syntactic capture avoidance, not semantic irrelevance. -/
theorem templateFormAbsent (o:PR k)(E:Nat→PR k)(v:Fin k→M)(z:M)(p:PALogic.Spec.PA.Form)
    (h:∀i,at2 varPR (G (eval (E i) v)) z=Z):
    at2 freePR (G (eval (templateForm o E p) v)) z=Z := by
  induction p generalizing E with
  | eq t u=>rw [templateForm,rawEq,freeAtom _ _ _ _ (Or.inl rfl),templateTermAbsent _ _ _ _ h,templateTermAbsent _ _ _ _ h,condZ]
  | lt t u=>rw [templateForm,rawLt,freeAtom _ _ _ _ (Or.inr rfl),templateTermAbsent _ _ _ _ h,templateTermAbsent _ _ _ _ h,condZ]
  | imp p q ih jh=>rw [templateForm,rawImp,freeImp,ih _ h,jh _ h,condZ]
  | neg p ih=>rw [templateForm,rawNeg,freeNeg,ih _ h]
  | all x p ih=>
    unfold templateForm
    let y:=add o (inc (templateSizeCode p))
    let E':Nat→PR k:=fun i=>if i=x then mkVar y else E i
    rw [rawAll,freeAll]
    by_cases hzy:z=eval y v
    · rw [ite_eq_left hzy]
    · rw [ite_eq_right hzy]
      apply ih
      intro i
      split
      · rw [rawVar];change at2 varPR (pairN Z (eval y v)) z=Z;rw [varVar,ite_eq_right hzy]
      · exact h _

theorem graphTemplateAbsent {m:Nat}(p:PR m)(o:PR k)(ts:Fin m→PR k)(u:PR k)(v:Fin k→M)(z:M)
    (ht:∀i,at2 varPR (G (eval (ts i) v)) z=Z)(hu:at2 varPR (G (eval u v)) z=Z):
    at2 freePR (G (eval (graphTemplate p o ts u) v)) z=Z := by
  unfold graphTemplate
  apply templateFormAbsent
  intro i
  split
  · exact ht _
  · split
    · exact hu
    · rw [rawZero,varZero]
#print axioms graphTemplateAbsent
end PALogic.Schematic.Numeric
