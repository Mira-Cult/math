import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Induction
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

noncomputable def ownCap (t s:M):M:=
  if t=Z then SourceLeaf.envMax (MP.envM s) else if t=O then SourceLeaf.envMax (MP.envM (MP.payloadM s)) else
    if t=lit 2 then ResourceIdentity.cap s else if t=lit 3 then SourceLeaf.envMax (MP.envM (ProperPrefix.frame s)) else
    if t=lit 4 then Induction.nM s else Z

theorem capCodeRead {k:Nat}(t s d:PR k)(v:Fin k→M):
    eval (capCode t s d) v=normMax (crossBudget (eval d v))
      (normMax (resourceBound (endOf (eval t v) (eval s v))) (ownCap (eval t v) (eval s v))) :=by
  unfold capCode ownCap
  simp only [normMaxExact,crossBudgetExact,oneE,endRead,switch,eqIfE',constE,Equations.zero]
  rfl

def leafCap (p:M):M:=at1 leafCapPR p

theorem capLeaf (t s d:M):
    leafCap (leafM t s d)=normMax (crossBudget d) (normMax (resourceBound (endOf t s)) (ownCap t s)) :=by
  unfold leafCap leafCapPR at1
  rw [capCodeRead]
  change normMax (crossBudget (SourceLeaf.budgetM (leafM t s d)))
    (normMax (resourceBound (endOf (SourceLeaf.familyM (leafM t s d)) (SourceLeaf.stateM (leafM t s d))))
      (ownCap (SourceLeaf.familyM (leafM t s d)) (SourceLeaf.stateM (leafM t s d))))=_
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=fields t s d
  rw [ht,hs,hd]

theorem capBound (t s d N:M):leafCap (leafM t s d)≤ₚN↔
    crossBudget d≤ₚN∧resourceBound (endOf t s)≤ₚN∧ownCap t s≤ₚN :=by
  rw [capLeaf,normMaxLe,normMaxLe]

#print axioms capBound
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
