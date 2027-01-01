import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairedCapRead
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
open Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

noncomputable def pairedRaw (s i d:M):M:=if PairedProper.nextKind s i=O then PairedProper.nextPayload s i else pairedNodeM (PairedProper.nextPayload s i) d

theorem pairedChildRead {k:Nat}(s i d:PR k)(v:Fin k→M):
    eval (pairedChild s i d) v=SmallPadding.padM (pairedRaw (eval s v) (eval i v) (eval d v)) Z
      (PairedProper.targetTail (eval s v) (eval i v)) Z (PairedProper.childTail (eval s v) (eval i v)):=by
  unfold pairedChild pairedRaw
  rw [SmallPadding.padRead,eqIfE',constE,twoE,twoE,twoE,Equations.zero]
  change SmallPadding.padM (if PairedProper.nextKind (eval s v) (eval i v)=lit 1 then _ else _) Z _ Z _=_
  by_cases t:PairedProper.nextKind (eval s v) (eval i v)=O
  · rw [ite_eq_left (show PairedProper.nextKind (eval s v) (eval i v)=lit 1 from t),ite_eq_left t,twoE];rfl
  · rw [ite_eq_right (show PairedProper.nextKind (eval s v) (eval i v)≠lit 1 from t),ite_eq_right t,pairedNodeRead,twoE,←pairedNodeExact]
    rw [twoE];rfl

theorem pairedResult (s i d:M):
    let p:=pairedNodeM s d
    at2 rulePR p i=PairedProper.ruleM s i∧
    at2 predPR p i=SmallPadding.padM (pairedRaw s i d) Z (PairedProper.targetTail s i) Z (PairedProper.childTail s i)∧
    at2 receiptPR p i=PairedProper.receiptM s i:=by
  dsimp only
  let p:=pairedNodeM s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=pairedFields s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit 11:=by rw [oneE,Equations.proj];exact ht
  have nz:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z:=by rw [eqT];exact nL 11 0 (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2;rw [chooseE,condNZ nz,eqIfE',constE,eqT,ite_eq_right (nL 11 12 (by decide)),eqIfE',constE,eqT,ite_eq_left rfl,twoE,eqS,Equations.proj];rfl
  · unfold predPR at2;rw [chooseE,condNZ nz,eqIfE',constE,eqT,ite_eq_right (nL 11 12 (by decide)),eqIfE',constE,eqT,ite_eq_left rfl,pairedChildRead,eqS,eqD,Equations.proj];rfl
  · unfold receiptPR at2;rw [chooseE,condNZ nz,eqIfE',constE,eqT,ite_eq_right (nL 11 12 (by decide)),eqIfE',constE,eqT,ite_eq_left rfl,twoE,eqS,Equations.proj];rfl

noncomputable def prefixRaw (s i d:M):M:=
  if PairedPrefix.nextKind s i=Z then prefixNodeM (PairedPrefix.nextPayload s i) d
  else if PairedPrefix.nextKind s i=O then pairedNodeM (PairedPrefix.nextPayload s i) d else PairedPrefix.nextPayload s i

theorem prefixChildRead {k:Nat}(s i d:PR k)(v:Fin k→M):
    eval (prefixChild s i d) v=SmallPadding.padM (prefixRaw (eval s v) (eval i v) (eval d v)) Z
      (PairedPrefix.targetTail (eval s v) (eval i v)) Z (PairedPrefix.childTail (eval s v) (eval i v)):=by
  unfold prefixChild prefixRaw
  rw [SmallPadding.padRead,chooseE,twoE,twoE,twoE,Equations.zero]
  change SmallPadding.padM (cond (PairedPrefix.nextKind (eval s v) (eval i v)) _ _) Z _ Z _=_
  by_cases t:PairedPrefix.nextKind (eval s v) (eval i v)=Z
  · rw [t,condZ,ite_eq_left rfl,prefixNodeRead,twoE,←prefixNodeExact];rfl
  · rw [condNZ t,ite_eq_right t,eqIfE',constE,twoE]
    change SmallPadding.padM (if PairedPrefix.nextKind (eval s v) (eval i v)=lit 1 then _ else _) Z _ Z _=_
    by_cases u:PairedPrefix.nextKind (eval s v) (eval i v)=O
    · rw [ite_eq_left (show PairedPrefix.nextKind (eval s v) (eval i v)=lit 1 from u),ite_eq_left u,pairedNodeRead,twoE,←pairedNodeExact];rfl
    · rw [ite_eq_right (show PairedPrefix.nextKind (eval s v) (eval i v)≠lit 1 from u),ite_eq_right u,twoE];rfl

theorem prefixResult (s i d:M):
    let p:=prefixNodeM s d
    at2 rulePR p i=PairedPrefix.ruleM s i∧
    at2 predPR p i=SmallPadding.padM (prefixRaw s i d) Z (PairedPrefix.targetTail s i) Z (PairedPrefix.childTail s i)∧
    at2 receiptPR p i=PairedPrefix.receiptM s i:=by
  dsimp only
  let p:=prefixNodeM s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=prefixFields s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit 12:=by rw [oneE,Equations.proj];exact ht
  have nz:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))≠Z:=by rw [eqT];exact nL 12 0 (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2;rw [chooseE,condNZ nz,eqIfE',constE,eqT,ite_eq_left rfl,twoE,eqS,Equations.proj];rfl
  · unfold predPR at2;rw [chooseE,condNZ nz,eqIfE',constE,eqT,ite_eq_left rfl,prefixChildRead,eqS,eqD,Equations.proj];rfl
  · unfold receiptPR at2;rw [chooseE,condNZ nz,eqIfE',constE,eqT,ite_eq_left rfl,twoE,eqS,Equations.proj];rfl

theorem framePairResult (s i d:M)(t:F (G (MP.proofM s))=lit 7∨F (G (MP.proofM s))=lit 9):
    let p:=UnifiedSource.leafM Z s d
    at2 rulePR p i=NormalizedIdentity.viewM (lit 7) Z Z Z∧
    at2 predPR p i=prefixNodeM (PairedPrefix.mkM Z s) d∧
    at2 receiptPR p i=SmallRank.receipt (S (MP.twice (F (MP.proofM s)))) Z Z (PairedPrefix.tail (PairedPrefix.mkM Z s)):=by
  dsimp only
  let p:=UnifiedSource.leafM Z s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields Z s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=Z:=by rw [oneE,Equations.proj];exact ht
  have choice {k:Nat}(a y z:PR k)(v:Fin k→M)(h:eval a v=lit 7∨eval a v=lit 9):
      eval (pairedFrameChoice a y z) v=eval y v:=by
    unfold pairedFrameChoice;rw [eqIfE',constE]
    rcases h with e|e
    · rw [ite_eq_left e]
    · rw [e,ite_eq_right (nL 9 7 (by decide)),eqIfE',constE,e,ite_eq_left rfl]
  have yes:eval (SourceLeaf.sourceTag (one SourceLeaf.stateP (.proj 0))) (push p (push i Fin.elim0))=lit 7∨
      eval (SourceLeaf.sourceTag (one SourceLeaf.stateP (.proj 0))) (push p (push i Fin.elim0))=lit 9:=by rw [FullSource.sourceTagRead,eqS];exact t
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2;rw [chooseE,eqT,condZ,choice _ _ _ _ yes];simp only [NormalizedIdentity.view,pairE,constE,Equations.zero];rfl
  · unfold predPR at2;rw [chooseE,eqT,condZ,choice _ _ _ _ yes,prefixNodeRead,←prefixNodeExact,eqD]
    unfold prefixEntry PairedPrefix.mk PairedPrefix.mkM
    rw [pairE,Equations.zero,eqS]
  · unfold receiptPR at2;rw [chooseE,eqT,condZ,choice _ _ _ _ yes]
    unfold prefixEntryReceipt
    rw [NormalizedIdentity.at4ExprExact,incE,oneE,eqS,Equations.zero,oneE]
    unfold prefixEntry PairedPrefix.mk PairedPrefix.mkM
    rw [pairE,Equations.zero,eqS]
    unfold MP.twiceHeightPR MP.twice at1
    simp only [addE,oneE,fE];rfl
#print axioms pairedResult
#print axioms prefixResult
#print axioms framePairResult
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
