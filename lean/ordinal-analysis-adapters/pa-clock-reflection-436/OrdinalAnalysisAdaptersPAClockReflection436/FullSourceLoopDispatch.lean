import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLoop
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

open Induction in
theorem wrapLoopRead {k:Nat}(q d:PR k)(v:Fin k→M):
    eval (UnifiedSource.wrapInduction q d) v=UnifiedSource.wrappedLoop (eval q v) (eval d v):=by
  unfold UnifiedSource.wrapInduction UnifiedSource.wrappedLoop
  rw [eqIfE',constE,oneE]
  change (if modeM (eval q v)=lit 3 then _ else _)=(if modeM (eval q v)=lit 3 then _ else _)
  split
  · rw [UnifiedSource.leafNodeRead,constE,←UnifiedSource.leafRead]
    unfold NormalizedIdentity.normal NormalizedIdentity.normalM
    rw [pairE,Equations.zero,oneE];rfl
  · rw [UnifiedSource.leafNodeRead,constE,←UnifiedSource.leafRead]

open Induction in
noncomputable def loopChildM (s i d:M):M:=
  if modeM s=O∧i=Z then SmallPadding.padM (ProperLoop.resourcePred s i) Z (ProperLoop.commonTail s) Z (S (S (nM s)))
  else SmallPadding.padM (UnifiedSource.wrappedLoop (nextM s i) d) Z (ProperLoop.commonTail s) Z (triple (ResourceRank.count (nextM s i)))

open Induction in
theorem loopChildRead {k:Nat}(s i d:PR k)(v:Fin k→M):
    eval (UnifiedSource.inductionChild s i d) v=loopChildM (eval s v) (eval i v) (eval d v):=by
  unfold UnifiedSource.inductionChild loopChildM
  rw [eqIfE',constE,twoE,ProperLoop.resourceFlagExact]
  by_cases t:modeM (eval s v)=O∧eval i v=Z
  · rw [ite_eq_left t.1,ite_eq_left t.2,ite_eq_left (show (O:M)=lit 1 from rfl),ite_eq_left t,SmallPadding.padRead]
    simp only [twoE,oneE,Equations.zero,incE];rfl
  · by_cases m:modeM (eval s v)=O
    · have nz:eval i v≠Z:=fun e=>t ⟨m,e⟩
      rw [ite_eq_left m,ite_eq_right nz,ite_eq_right (show (Z:M)≠lit 1 from nL 0 1 (by decide)),ite_eq_right t,SmallPadding.padRead,wrapLoopRead]
      simp only [twoE,oneE,Equations.zero,tripleExact];rfl
    · rw [ite_eq_right m,ite_eq_right (show (Z:M)≠lit 1 from nL 0 1 (by decide)),ite_eq_right t,SmallPadding.padRead,wrapLoopRead]
      simp only [twoE,oneE,Equations.zero,tripleExact];rfl

open Induction in
theorem loopResult (s i d:M):
    let p:=UnifiedSource.leafM (lit 4) s d
    at2 rulePR p i=ProperLoop.ruleM s i∧
    at2 predPR p i=loopChildM s i d∧
    at2 receiptPR p i=ProperLoop.equalReceipt s:=by
  dsimp only
  let p:=UnifiedSource.leafM (lit 4) s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields (lit 4) s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit 4:=by rw [oneE,Equations.proj];exact ht
  have oth:∀ m:SourceMacro,eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠lit (macroIndex m):=by
    rw [eqT];intro m;cases m <;> first | exact nL 4 5 (by decide) | exact nL 4 6 (by decide) | exact nL 4 7 (by decide) | exact nL 4 8 (by decide) | exact nL 4 9 (by decide)
  have nz:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z:=by rw [eqT];exact nL 4 0 (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (nL 4 10 (by decide))]
    unfold UnifiedSource.rulePR
    rw [UnifiedSource.switchRead,eqT]
    simp [List.find?,nL 4 0 (by decide),nL 4 1 (by decide),nL 4 2 (by decide),nL 4 3 (by decide),twoE,eqS,Equations.proj]
    rfl
  · unfold predPR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (nL 4 10 (by decide))]
    unfold UnifiedSource.predPR
    rw [UnifiedSource.switchRead,eqT]
    simp only [List.find?,nL 4 0 (by decide),nL 4 1 (by decide),nL 4 2 (by decide),nL 4 3 (by decide),decide_false,decide_true,Bool.false_eq_true]
    rw [loopChildRead,eqS,eqD,Equations.proj];rfl
  · unfold receiptPR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_right (nL 4 10 (by decide))]
    unfold UnifiedSource.receiptPR
    rw [UnifiedSource.switchRead,eqT]
    simp [List.find?,nL 4 0 (by decide),nL 4 1 (by decide),nL 4 2 (by decide),nL 4 3 (by decide),oneE,eqS]
    rfl

#print axioms loopResult
end PALogic.Spec.PA.Signed.Preproof.FullSource
