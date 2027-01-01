import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceArithmeticLocal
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
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem arithmeticChoiceRead {k:Nat}(t y z:PR k)(v:Fin k→M)
    (h:∃ n:Nat,n∈arithSourceTags∧eval t v=lit n):
    eval (arithChoice t y z) v=eval y v:=by
  obtain ⟨n,hn,e⟩:=h
  unfold arithChoice;rw [UnifiedSource.switchRead,e]
  simp only [arithSourceTags,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [arithSourceTags,List.find?,nL]

theorem arithFrameResult (s i d:M)
    (tg:F (G (MP.proofM s))=lit 8∨F (G (MP.proofM s))=lit 10∨F (G (MP.proofM s))=lit 11∨F (G (MP.proofM s))=lit 12∨F (G (MP.proofM s))=lit 13∨F (G (MP.proofM s))=lit 14∨F (G (MP.proofM s))=lit 15∨F (G (MP.proofM s))=lit 16∨F (G (MP.proofM s))=lit 17):
    let p:=UnifiedSource.leafM Z s d
    at2 rulePR p i=ruleViewM (lit 7) Z Z Z∧
    at2 predPR p i=arithNodeM (Arithmetic.Proper.frameEntry s) d∧
    at2 receiptPR p i=Arithmetic.Proper.entryReceipt s:=by
  dsimp only
  let p:=UnifiedSource.leafM Z s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields Z s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=Z:=by rw [oneE,Equations.proj];exact ht
  have tag:=sourceTagRead (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))
  rw [eqS] at tag
  have yes:∃ n:Nat,n∈arithSourceTags∧eval (SourceLeaf.sourceTag (one SourceLeaf.stateP (.proj 0))) (push p (push i Fin.elim0))=lit n:=by
    rw [tag]
    rcases tg with h|h|h|h|h|h|h|h|h
    · exact ⟨8,by decide,h⟩
    · exact ⟨10,by decide,h⟩
    · exact ⟨11,by decide,h⟩
    · exact ⟨12,by decide,h⟩
    · exact ⟨13,by decide,h⟩
    · exact ⟨14,by decide,h⟩
    · exact ⟨15,by decide,h⟩
    · exact ⟨16,by decide,h⟩
    · exact ⟨17,by decide,h⟩
  have no:∀ m:SourceMacro,eval (SourceLeaf.sourceTag (one SourceLeaf.stateP (.proj 0))) (push p (push i Fin.elim0))≠lit m.sourceTag:=by
    obtain ⟨n,hn,en⟩:=yes
    rw [en]
    intro m
    apply nL
    intro e
    subst n
    cases m <;> contradiction
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2;rw [chooseE,eqT,condZ]
    unfold frameRule;rw [sourceChoiceOther _ _ _ _ no,arithmeticChoiceRead _ _ _ _ yes]
    simp only [NormalizedIdentity.view,pairE,constE,Equations.zero];rfl
  · unfold predPR at2;rw [chooseE,eqT,condZ]
    unfold framePred;rw [sourceChoiceOther _ _ _ _ no,arithmeticChoiceRead _ _ _ _ yes,arithNodeRead,←arithNodeExact,oneE,eqS,eqD];rfl
  · unfold receiptPR at2;rw [chooseE,eqT,condZ]
    unfold frameReceipt;rw [sourceChoiceOther _ _ _ _ no,arithmeticChoiceRead _ _ _ _ yes,oneE,eqS];rfl

theorem arithResult (s i d:M):
    let p:=arithNodeM s d
    at2 rulePR p i=Arithmetic.Proper.ruleM s i∧
    at2 predPR p i=arithEqualChild s i d∧
    at2 receiptPR p i=Arithmetic.Proper.receipt s i:=by
  dsimp only
  let p:=arithNodeM s d
  have f:=nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z
  rw [←arithNodeExact] at f
  have ht:SourceLeaf.familyM p=lit 10:=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP p)=_;rw [f.2.2.2.2.2.1,fstPair]
  have hs:SourceLeaf.stateM p=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP p)=_;rw [f.2.2.2.2.2.1,sndPair]
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact f.2.2.2.2.2.2.1
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit 10:=by rw [oneE,Equations.proj];exact ht
  have oth:∀ m:SourceMacro,eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠lit (macroIndex m):=by
    rw [eqT];intro m;cases m <;> first | exact nL 10 5 (by decide) | exact nL 10 6 (by decide) | exact nL 10 7 (by decide) | exact nL 10 8 (by decide) | exact nL 10 9 (by decide)
  have nz:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z:=by rw [eqT];exact nL 10 0 (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_left rfl,twoE,eqS,Equations.proj];rfl
  · unfold predPR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_left rfl,arithChildRead,eqS,eqD,Equations.proj];rfl
  · unfold receiptPR at2
    rw [chooseE,condNZ nz,macroChoiceOther _ _ _ _ oth,eqIfE',constE,eqT,ite_eq_left rfl,twoE,eqS,Equations.proj];rfl

#print axioms arithFrameResult
#print axioms arithResult
end PALogic.Spec.PA.Signed.Preproof.FullSource
