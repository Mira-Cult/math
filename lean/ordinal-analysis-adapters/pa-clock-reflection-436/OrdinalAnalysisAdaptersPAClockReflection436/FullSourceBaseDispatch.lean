import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLeafRead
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

theorem sourceChoiceOther {k:Nat}(t:PR k)(f:Nat→SourceMacro→PR k)(z:PR k)(v:Fin k→M)
    (h:∀ m:SourceMacro,eval t v≠lit m.sourceTag):
    eval (sourceChoice t f z) v=eval z v:=by
  unfold sourceChoice
  rw [UnifiedSource.switchRead]
  simp [macros,List.find?,h .k1,h .k2,
    h .k3,h .allDist,h .allVacuous]

theorem arithChoiceOther {k:Nat}(t y z:PR k)(v:Fin k→M)
    (h:∀ n:Nat,n∈arithSourceTags→eval t v≠lit n):
    eval (arithChoice t y z) v=eval z v:=by
  unfold arithChoice
  rw [UnifiedSource.switchRead]
  simp [arithSourceTags,List.find?,show eval t v≠lit 8 from h 8 (by decide),
    show eval t v≠lit 10 from h 10 (by decide),show eval t v≠lit 11 from h 11 (by decide),
    show eval t v≠lit 12 from h 12 (by decide),show eval t v≠lit 13 from h 13 (by decide),
    show eval t v≠lit 14 from h 14 (by decide),show eval t v≠lit 15 from h 15 (by decide),
    show eval t v≠lit 16 from h 16 (by decide),show eval t v≠lit 17 from h 17 (by decide)]

theorem oldSourceTag (x:M)(h:x=Z∨x=O∨x=lit 18):
    (∀ m:SourceMacro,x≠lit m.sourceTag)∧(∀ n:Nat,n∈arithSourceTags→x≠lit n):=by
  rcases h with e|e|e
  · subst x
    refine ⟨?_,?_⟩
    · intro m;cases m <;> first | exact nL 0 2 (by decide) | exact nL 0 3 (by decide) | exact nL 0 4 (by decide) | exact nL 0 5 (by decide) | exact nL 0 6 (by decide)
    · intro n hn;exact nL 0 n (by intro z; subst n; contradiction)
  · subst x
    refine ⟨?_,?_⟩
    · intro m;cases m <;> first | exact nL 1 2 (by decide) | exact nL 1 3 (by decide) | exact nL 1 4 (by decide) | exact nL 1 5 (by decide) | exact nL 1 6 (by decide)
    · intro n hn;exact nL 1 n (by intro z; subst n; contradiction)
  · subst x
    refine ⟨?_,?_⟩
    · intro m;cases m <;> first | exact nL 18 2 (by decide) | exact nL 18 3 (by decide) | exact nL 18 4 (by decide) | exact nL 18 5 (by decide) | exact nL 18 6 (by decide)
    · intro n hn;exact nL 18 n (by intro z; subst n; contradiction)

theorem sourceTagRead {k:Nat}(s:PR k)(v:Fin k→M):eval (SourceLeaf.sourceTag s) v=F (G (MP.proofM (eval s v))):=by
  unfold SourceLeaf.sourceTag
  simp only [oneE,fE,gE];rfl

theorem frameRuleOld {k:Nat}(s i:PR k)(v:Fin k→M)(h:F (G (MP.proofM (eval s v)))=Z∨F (G (MP.proofM (eval s v)))=O∨F (G (MP.proofM (eval s v)))=lit 18):
    eval (frameRule s i) v=eval (UnifiedSource.frameRule s i) v:=by
  have t:=oldSourceTag _ h
  unfold frameRule
  rw [sourceChoiceOther,arithChoiceOther]
  · rw [sourceTagRead];exact t.2
  · rw [sourceTagRead];exact t.1

theorem framePredOld {k:Nat}(s i d:PR k)(v:Fin k→M)(h:F (G (MP.proofM (eval s v)))=Z∨F (G (MP.proofM (eval s v)))=O∨F (G (MP.proofM (eval s v)))=lit 18):
    eval (framePred s i d) v=eval (UnifiedSource.framePred s i d) v:=by
  have t:=oldSourceTag _ h
  unfold framePred
  rw [sourceChoiceOther,arithChoiceOther]
  · rw [sourceTagRead];exact t.2
  · rw [sourceTagRead];exact t.1

theorem frameReceiptOld {k:Nat}(s i d:PR k)(v:Fin k→M)(h:F (G (MP.proofM (eval s v)))=Z∨F (G (MP.proofM (eval s v)))=O∨F (G (MP.proofM (eval s v)))=lit 18):
    eval (frameReceipt s i d) v=eval (UnifiedSource.frameReceipt s i d) v:=by
  have t:=oldSourceTag _ h
  unfold frameReceipt
  rw [sourceChoiceOther,arithChoiceOther]
  · rw [sourceTagRead];exact t.2
  · rw [sourceTagRead];exact t.1

theorem frameGenResult (s i d:M)(tg:F (G (MP.proofM s))=lit 1):
    let p:=UnifiedSource.leafM Z s d
    at2 rulePR p i=NormalizedGen.ruleM s i∧
    at2 predPR p i=UnifiedSource.leafM Z (NormalizedGen.nextM s i) d∧
    at2 receiptPR p i=NormalizedGen.receiptM s i:=by
  dsimp only
  let p:=UnifiedSource.leafM Z s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields Z s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=Z:=by rw [oneE,Equations.proj];exact ht
  have old:F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=Z∨F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=O∨F (G (MP.proofM (eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0)))))=lit 18:=by
    rw [eqS,tg];exact .inr (.inl rfl)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,eqT,condZ,frameRuleOld _ _ _ old]
    unfold UnifiedSource.frameRule
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp [List.find?,nL 1 0 (by decide),twoE,eqS,Equations.proj]
    rfl
  · unfold predPR at2
    rw [chooseE,eqT,condZ,framePredOld _ _ _ _ old]
    unfold UnifiedSource.framePred
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp only [List.find?,nL 1 0 (by decide),decide_false,decide_true,Bool.false_eq_true,ite_false,ite_eq_left rfl]
    rw [UnifiedSource.leafNodeRead,twoE,eqS,eqD,Equations.zero,Equations.proj,←UnifiedSource.leafRead]
    rfl
  · unfold receiptPR at2
    rw [chooseE,eqT,condZ,frameReceiptOld _ _ _ _ old]
    unfold UnifiedSource.frameReceipt
    rw [UnifiedSource.switchRead,sourceTagRead,eqS,tg]
    simp [List.find?,nL 1 0 (by decide),twoE,eqS,Equations.proj]
    rfl

#print axioms frameGenResult
end PALogic.Spec.PA.Signed.Preproof.FullSource
