import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceMP
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def mpSelected (s i d:M):M:=eval (UnifiedSource.mpChild (.proj 0) (.proj 1) (.proj 2)) (push s (push i (push d Fin.elim0)))
theorem mpSelectedExact (s i d:M):mpSelected s i d=
      SmallPadding.padM (SourceLeaf.wrapMPM (GroundedMP.nextM s i) d)
        (NormalizedMP.Equal.targetCoeff s) (NormalizedMP.Equal.targetTail s d)
        (NormalizedMP.coeff (GroundedMP.nextM s i))
        (triple (NormalizedMP.count (GroundedMP.nextM s i))):=by
  unfold mpSelected;rw [UnifiedSource.mpChildExact,Equations.proj,Equations.proj,Equations.proj];rfl

theorem frameMPResult (s i d:M)(tg:F (G (MP.proofM s))=Z):
    let p:=UnifiedSource.leafM Z s d
    at2 rulePR p i=NormalizedMP.ruleM (pairN Z s) i∧
    at2 predPR p i=mpSelected (pairN Z s) i d∧
    at2 receiptPR p i=NormalizedMP.Equal.equalStep (pairN Z s) d:=by
  dsimp only
  let p:=UnifiedSource.leafM Z s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields Z s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=Z:=by rw [oneE,Equations.proj];exact ht
  have old:F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=Z∨F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=O∨F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=lit 18:=by
    rw [eqS,tg];exact .inl rfl
  have ms:eval (SourceLeaf.mpState (one SourceLeaf.stateP (.proj 0))) (push p (push i Fin.elim0))=pairN Z s:=by
    unfold SourceLeaf.mpState;rw [pairE,Equations.zero,eqS]
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,eqT,condZ,frameRuleOld _ _ _ old]
    unfold UnifiedSource.frameRule
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp only [List.find?,show (Z:M)=lit 0 from rfl,decide_true]
    rw [twoE,ms,Equations.proj];rfl
  · unfold predPR at2
    rw [chooseE,eqT,condZ,framePredOld _ _ _ _ old]
    unfold UnifiedSource.framePred
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp only [List.find?,show (Z:M)=lit 0 from rfl,decide_true]
    rw [UnifiedSource.mpChildExact,ms,eqD,Equations.proj,mpSelectedExact];rfl
  · unfold receiptPR at2
    rw [chooseE,eqT,condZ,frameReceiptOld _ _ _ _ old]
    unfold UnifiedSource.frameReceipt
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp only [List.find?,show (Z:M)=lit 0 from rfl,decide_true]
    rw [twoE,ms,eqD];rfl

theorem mpResult (s i d:M):
    let p:=UnifiedSource.leafM O s d
    at2 rulePR p i=NormalizedMP.ruleM s i∧
    at2 predPR p i=mpSelected s i d∧
    at2 receiptPR p i=NormalizedMP.Equal.equalStep s d:=by
  dsimp only
  let p:=UnifiedSource.leafM O s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields O s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=O:=by rw [oneE,Equations.proj];exact ht
  have oth:∀ m:SourceMacro,eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠lit (macroIndex m):=by
    rw [eqT];intro m;cases m <;> first | exact nL 1 5 (by decide) | exact nL 1 6 (by decide) | exact nL 1 7 (by decide) | exact nL 1 8 (by decide) | exact nL 1 9 (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,condNZ (show eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z from fun e=>Equations.nz _ (eqT.symm.trans e)),macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (show (O:M)≠lit 10 from nL 1 10 (by decide))]
    unfold UnifiedSource.rulePR
    rw [UnifiedSource.switchRead,eqT]
    simp [List.find?,show (O:M)=lit 1 from rfl,nL 1 0 (by decide),twoE,eqS,Equations.proj]
    rfl
  · unfold predPR at2
    rw [chooseE,condNZ (show eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z from fun e=>Equations.nz _ (eqT.symm.trans e)),macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (show (O:M)≠lit 10 from nL 1 10 (by decide))]
    unfold UnifiedSource.predPR
    rw [UnifiedSource.switchRead,eqT]
    simp only [List.find?,show (O:M)=lit 1 from rfl,nL 1 0 (by decide),decide_false,decide_true,Bool.false_eq_true]
    rw [UnifiedSource.mpChildExact,eqS,eqD,Equations.proj,mpSelectedExact];rfl
  · unfold receiptPR at2
    rw [chooseE,condNZ (show eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z from fun e=>Equations.nz _ (eqT.symm.trans e)),macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (show (O:M)≠lit 10 from nL 1 10 (by decide))]
    unfold UnifiedSource.receiptPR
    rw [UnifiedSource.switchRead,eqT]
    simp [List.find?,show (O:M)=lit 1 from rfl,nL 1 0 (by decide),twoE,eqS,eqD]
    rfl

#print axioms frameMPResult
#print axioms mpResult
end PALogic.Spec.PA.Signed.Preproof.FullSource
