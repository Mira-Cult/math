import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceGenLocal
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- The genuine source generalization rule with the actual arbitrary
reply and consequent actual numerical grounding. The child-retained
cap grows only by the queried numeral, not by a hypothetical proof. -/
theorem genPoint (grow:PR 1)(s i d:M)(h:UnifiedSource.Guard0 s d)(tg:F (G (MP.proofM s))=lit 1):
    let p:=UnifiedSource.leafM Z s d
    localPoint leafCheckPR leafCapPR grow p i
      (resultM (at2 rulePR p i) (at2 predPR p i) (at2 receiptPR p i))
      (resultM (at2 rulePR p Z) (at2 predPR p Z) (at2 receiptPR p Z)):=by
  dsimp only
  have read:=frameGenResult s i d tg
  have read0:=frameGenResult s Z d tg
  dsimp only at read read0
  rw [read.1,read.2.1,read.2.2,read0.1,read0.2.1,read0.2.2]
  let p:=UnifiedSource.leafM Z s d
  let q:=UnifiedSource.leafM Z (NormalizedGen.nextM s i) d
  let r:=NormalizedGen.ruleM s i
  have loc:=NormalizedGen.localRule s i h.1 tg
  have tag:rtag r=lit 3:=by unfold r;rw [loc.1];exact (ruleViewFields (lit 3) _ _ _).1
  change localPoint leafCheckPR leafCapPR grow p i (resultM r q (NormalizedGen.receiptM s i))
    (resultM (NormalizedGen.ruleM s Z) (UnifiedSource.leafM Z (NormalizedGen.nextM s Z) d) (NormalizedGen.receiptM s Z))
  unfold localPoint
  simp only [getRule,getNext,getReceipt,resultM,fstPair,sndPair]
  refine ⟨genShape s i d h tg,genStable s i Z d h tg,?_,?_⟩
  · unfold resourceRule;rw [tag];simp [nL 3 4 (by decide),nL 3 6 (by decide)]
  · intro _
    unfold nonterminal
    simp only [getRule,getNext,getReceipt,resultM,fstPair,sndPair]
    have child:=UnifiedSource.genChild s i d (receiptBoundAt leafCapPR grow p i r) h tg
    dsimp only at child
    refine ⟨oldCore _ child.1,child.2.2.1 ▸ leR _,child.2.2.2 ▸ leR _,?_,?_,?_,?_⟩
    · unfold withExtras ruleExtras
      rw [tag,ite_eq_right (nL 3 7 (by decide)),ite_eq_left rfl]
      rw [UnifiedSource.frameEnd,UnifiedSource.frameEnd,loc.2.2]
      unfold r;rw [loc.1]
      simp only [NormalizedIdentity.viewM,rwitness,rbranch,fstPair,sndPair,absLit]
      intro v hv
      rw [memberCons,memberCons] at hv
      apply (memberAppend _ _ _).mpr
      rcases hv with a|a|a
      · left;exact memberTail _ _ _ (a ▸ memberHead _ _)
      · left;exact a ▸ memberHead _ _
      · exact .inr a
    · unfold debt
      rw [tag,ite_eq_right (nL 3 4 (by decide))]
      exact child.2.1
    · unfold capAfter;rw [tag,ite_eq_left rfl];unfold capMax
      exact genFullCap s i d _ h tg ((normMaxLe _ _ _).mp (leR _)).1 ((normMaxLe _ _ _).mp (leR _)).2
    · rw [tag];exact fun e=>False.elim (e rfl)

#print axioms genPoint
end PALogic.Spec.PA.Signed.Preproof.FullSource
