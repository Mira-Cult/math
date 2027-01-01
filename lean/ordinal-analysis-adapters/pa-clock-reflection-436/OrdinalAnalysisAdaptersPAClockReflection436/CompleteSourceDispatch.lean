import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceCongruence
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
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

theorem oldResult (p i:M)(hs:SourceLeaf.familyM p≠lit 11)
    (hp:SourceLeaf.familyM p≠lit 12)
    (hm:∀ m:SourceMacro,SourceLeaf.familyM p≠lit (FullSource.macroIndex m))
    (hi:SourceLeaf.familyM p≠lit 2)
    (hf:SourceLeaf.familyM p=Z→ F (G (MP.proofM (SourceLeaf.stateM p)))≠lit 7 ∧ F (G (MP.proofM (SourceLeaf.stateM p)))≠lit 9):
    at2 rulePR p i=at2 FullSource.rulePR p i ∧
    at2 predPR p i=at2 FullSource.predPR p i ∧ at2 receiptPR p i=at2 FullSource.receiptPR p i:=by
  have ht:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=SourceLeaf.familyM p:=by rw [oneE,Equations.proj];rfl
  have other:∀ m:SourceMacro,eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠lit (FullSource.macroIndex m):=by rw [ht];exact hm
  have state:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=SourceLeaf.stateM p:=by rw [oneE,Equations.proj];rfl
  by_cases z:SourceLeaf.familyM p=Z
  · have h:=hf z
    refine ⟨?_,?_,?_⟩
    · unfold rulePR at2
      rw [chooseE,ht,z,condZ];unfold pairedFrameChoice
      rw [eqIfE',constE,FullSource.sourceTagRead,state,ite_eq_right h.1,eqIfE',constE,FullSource.sourceTagRead,state,ite_eq_right h.2]
    · unfold predPR at2
      rw [chooseE,ht,z,condZ];unfold pairedFrameChoice
      rw [eqIfE',constE,FullSource.sourceTagRead,state,ite_eq_right h.1,eqIfE',constE,FullSource.sourceTagRead,state,ite_eq_right h.2]
    · unfold receiptPR at2
      rw [chooseE,ht,z,condZ];unfold pairedFrameChoice
      rw [eqIfE',constE,FullSource.sourceTagRead,state,ite_eq_right h.1,eqIfE',constE,FullSource.sourceTagRead,state,ite_eq_right h.2]
  · refine ⟨?_,?_,?_⟩
    · unfold rulePR at2
      rw [chooseE,condNZ (ht.symm ▸ z),eqIfE',constE,ht,ite_eq_right hp,eqIfE',constE,ht,ite_eq_right hs,eqIfE',constE,ht,ite_eq_right hi,FullSource.macroChoiceOther _ _ _ _ other]
    · unfold predPR at2
      rw [chooseE,condNZ (ht.symm ▸ z),eqIfE',constE,ht,ite_eq_right hp,eqIfE',constE,ht,ite_eq_right hs,FullSource.macroChoiceOther _ _ _ _ other]
    · unfold receiptPR at2
      rw [chooseE,condNZ (ht.symm ▸ z),eqIfE',constE,ht,ite_eq_right hp,eqIfE',constE,ht,ite_eq_right hs,FullSource.macroChoiceOther _ _ _ _ other]

theorem identityResult (s i d:M):
    let p:=UnifiedSource.leafM (lit 2) s d
    at2 rulePR p i=ResourceIdentity.finalRule s i∧
    at2 predPR p i=at2 FullSource.predPR p i∧at2 receiptPR p i=at2 FullSource.receiptPR p i:=by
  dsimp only
  let p:=UnifiedSource.leafM (lit 2) s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields (lit 2) s d
  have t:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit 2:=by rw [oneE,Equations.proj];exact ht
  have state:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have other:∀ m:SourceMacro,eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠lit (FullSource.macroIndex m):=by
    rw [t];intro m;cases m <;> first | exact nL 2 5 (by decide) | exact nL 2 6 (by decide) | exact nL 2 7 (by decide) | exact nL 2 8 (by decide) | exact nL 2 9 (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,condNZ (t.symm ▸ nL 2 0 (by decide)),eqIfE',constE,t,ite_eq_right (nL 2 12 (by decide)),eqIfE',constE,t,ite_eq_right (nL 2 11 (by decide)),eqIfE',constE,t,ite_eq_left rfl,twoE,state,Equations.proj];rfl
  · unfold predPR at2;rw [chooseE,condNZ (t.symm ▸ nL 2 0 (by decide)),eqIfE',constE,t,ite_eq_right (nL 2 12 (by decide)),eqIfE',constE,t,ite_eq_right (nL 2 11 (by decide)),FullSource.macroChoiceOther _ _ _ _ other]
  · unfold receiptPR at2;rw [chooseE,condNZ (t.symm ▸ nL 2 0 (by decide)),eqIfE',constE,t,ite_eq_right (nL 2 12 (by decide)),eqIfE',constE,t,ite_eq_right (nL 2 11 (by decide)),FullSource.macroChoiceOther _ _ _ _ other]

theorem macroResult (m:SourceMacro)(s i d:M):
    let p:=FullSource.macroNodeM (FullSource.macroIndex m) m s d
    let j:=NormalizedMacro.canonicalReply m.rawFamily s i
    at2 rulePR p i=at2 FullSource.rulePR p j∧
    at2 predPR p i=at2 FullSource.predPR p j∧at2 receiptPR p i=at2 FullSource.receiptPR p j:=by
  dsimp only
  let p:=FullSource.macroNodeM (FullSource.macroIndex m) m s d
  let j:=NormalizedMacro.canonicalReply m.rawFamily s i
  have f:=nodeFields (lit 7:M) (NormalizedMacro.endM m.rawFamily s) (NormalizedMacro.rankM m.rawFamily s) Z Z (pairN (lit (FullSource.macroIndex m)) s) d Z Z
  rw [←FullSource.macroNodeExact] at f
  have ht:SourceLeaf.familyM p=lit (FullSource.macroIndex m):=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP p)=_;rw [f.2.2.2.2.2.1,fstPair]
  have hs:SourceLeaf.stateM p=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP p)=_;rw [f.2.2.2.2.2.1,sndPair]
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact f.2.2.2.2.2.2.1
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit (FullSource.macroIndex m):=by rw [oneE,Equations.proj];exact ht
  have eqJ:eval (two (NormalizedMacro.canonicalReplyPR m.rawFamily) (one SourceLeaf.stateP (.proj 0)) (.proj 1)) (push p (push i Fin.elim0))=j:=by rw [twoE,eqS,Equations.proj];rfl
  have n11:(lit (FullSource.macroIndex m):M)≠lit 11:=by cases m <;> first | exact nL 5 11 (by decide) | exact nL 6 11 (by decide) | exact nL 7 11 (by decide) | exact nL 8 11 (by decide) | exact nL 9 11 (by decide)
  have n12:(lit (FullSource.macroIndex m):M)≠lit 12:=by cases m <;> first | exact nL 5 12 (by decide) | exact nL 6 12 (by decide) | exact nL 7 12 (by decide) | exact nL 8 12 (by decide) | exact nL 9 12 (by decide)
  have nz:(lit (FullSource.macroIndex m):M)≠Z:=by cases m <;> first | exact nL 5 0 (by decide) | exact nL 6 0 (by decide) | exact nL 7 0 (by decide) | exact nL 8 0 (by decide) | exact nL 9 0 (by decide)
  have n2:(lit (FullSource.macroIndex m):M)≠lit 2:=by cases m <;> first | exact nL 5 2 (by decide) | exact nL 6 2 (by decide) | exact nL 7 2 (by decide) | exact nL 8 2 (by decide) | exact nL 9 2 (by decide)
  have old:=FullSource.macroResult m s j d
  dsimp only at old
  rw [old.1,old.2.1,old.2.2]
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2;rw [chooseE,condNZ (eqT.symm ▸ nz),eqIfE',constE,eqT,ite_eq_right n12,eqIfE',constE,eqT,ite_eq_right n11,eqIfE',constE,eqT,ite_eq_right n2,FullSource.macroChoiceRead m _ _ _ _ eqT,twoE,eqS,eqJ];rfl
  · unfold predPR at2;rw [chooseE,condNZ (eqT.symm ▸ nz),eqIfE',constE,eqT,ite_eq_right n12,eqIfE',constE,eqT,ite_eq_right n11,FullSource.macroChoiceRead m _ _ _ _ eqT,FullSource.macroChildExact,eqS,eqD,eqJ]
  · unfold receiptPR at2;rw [chooseE,condNZ (eqT.symm ▸ nz),eqIfE',constE,eqT,ite_eq_right n12,eqIfE',constE,eqT,ite_eq_right n11,FullSource.macroChoiceRead m _ _ _ _ eqT,twoE,eqS,eqJ];rfl

#print axioms oldResult
#print axioms identityResult
#print axioms macroResult
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
