import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceIdentityLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem identityActualResult (s i d:M):
    let p:=UnifiedSource.leafM (lit 2) s d
    at2 rulePR p i=ResourceIdentity.finalRule s i∧
    at2 predPR p i=UnifiedSource.identityEqualChild s i d∧
    at2 receiptPR p i=ResourceIdentity.equalReceipt s i:=by
  dsimp only
  have r:=identityResult s i d
  dsimp only at r
  rw [r.1,r.2.1,r.2.2]
  let p:=UnifiedSource.leafM (lit 2) s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields (lit 2) s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit 2:=by rw [oneE,Equations.proj];exact ht
  have oth:∀ m:SourceMacro,eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠lit (FullSource.macroIndex m):=by
    rw [eqT];intro m;cases m <;> first | exact nL 2 5 (by decide) | exact nL 2 6 (by decide) | exact nL 2 7 (by decide) | exact nL 2 8 (by decide) | exact nL 2 9 (by decide)
  have nz:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z:=by rw [eqT];exact nL 2 0 (by decide)
  refine ⟨rfl,?_,?_⟩
  · unfold FullSource.predPR at2
    rw [chooseE,condNZ nz,FullSource.macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (nL 2 10 (by decide))]
    unfold UnifiedSource.predPR
    rw [UnifiedSource.switchRead,eqT]
    simp only [List.find?,nL 2 0 (by decide),nL 2 1 (by decide),decide_false,decide_true,Bool.false_eq_true]
    rw [FullSource.identityChildRead,eqS,eqD,Equations.proj];rfl
  · unfold FullSource.receiptPR at2
    rw [chooseE,condNZ nz,FullSource.macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (nL 2 10 (by decide))]
    unfold UnifiedSource.receiptPR
    rw [UnifiedSource.switchRead,eqT]
    simp [List.find?,nL 2 0 (by decide),nL 2 1 (by decide),twoE,eqS,Equations.proj]
    rfl
#print axioms identityActualResult
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
