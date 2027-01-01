import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairedDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceGenLocal
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixBudget
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixTransitions
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixCap
import OrdinalAnalysisAdaptersPAClockReflection436.QuadraticSourceGrow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.FalsePlan
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

private theorem addRightFloor (a b:M):a≤ₚa⊕ₚb:=by
  have e:=leAddLeft a (leZ b);rwa [addZ] at e

private theorem crossFloor (d:M):d≤ₚcrossBudget d:=by
  have u:d≤ₚsyntaxBudget d:=by
    unfold syntaxBudget
    exact leTrans (leStep _) (leTrans (addRightFloor _ _) (leTrans (addRightFloor _ _) (leTrans (leStep _) (leStep _))))
  unfold crossBudget triple
  exact leTrans u (leTrans (addRightFloor _ _) (leTrans (addRightFloor _ _) (leStep _)))

theorem pairEntryValid (s d:M)(h:UnifiedSource.Guard0 s d)(t:F (G (MP.proofM s))=lit 7∨F (G (MP.proofM s))=lit 9):
    PairedPrefix.Valid (PairedPrefix.mkM Z s) d:=by
  unfold PairedPrefix.Valid
  rw [(PairedPrefix.mkFields _ _).1,(PairedPrefix.mkFields _ _).2]
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  rcases t with t|t
  · exact .inl ⟨t,leSucc (leZ _)⟩
  · exact .inr ⟨t,.inl (leSucc (leZ _))⟩

theorem pairEntryEnd (s:M):PairedPrefix.endM (PairedPrefix.mkM Z s)=GroundedMP.frameEnd s:=by
  change PairedPrefix.endM (PairedPrefix.mkM (lit 0) s)=_
  exact PairedPrefix.endAtStage s 0 (by decide)

private theorem frameCompleteCap (s d C:M)(h:UnifiedSource.Guard0 s d):
    coreCap leafCapPR (UnifiedSource.leafM Z s d)≤ₚC↔
      MacroPrefix.crossBudget d≤ₚC∧crossBudget d≤ₚC∧resourceBound (GroundedMP.frameEnd s)≤ₚC∧SourceLeaf.envMax (MP.envM s)≤ₚC:=by
  have hp:=FullSource.oldCore _ (UnifiedSource.leafProper Z s d (.inl ⟨rfl,h⟩))
  rw [←coreCapCongrOnProper FullSource.leafCheckPR FullSource.leafCapPR leafCapPR oldCapEqual _ hp]
  exact FullSource.frame0CapBound s d C

private theorem pairTailBudget (s d:M)(h:UnifiedSource.Guard0 s d)(t:PairedPrefix.tag s=lit 7∨PairedPrefix.tag s=lit 9):
    PairedPrefix.pairTailM s≤ₚcrossBudget d:=by
  rcases t with t|t
  · rw [PairedPrefix.pairTailM,ite_eq_left t]
    exact PairedPrefix.pair7TailBudget s d h.1 t h.2.1
  · rw [PairedPrefix.pairTailM,ite_eq_right (show PairedPrefix.tag s≠lit 7 from by rw [t];exact nL 9 7 (by decide))]
    by_cases e:F (PairedPrefix.eq9M s)=Z
    · rw [ite_eq_left e]
      unfold crossBudget
      have two:O≤ₚsyntaxBudget d:=by unfold syntaxBudget;exact leSucc (leZ _)
      exact leSucc (leTrans two (leTrans (addRightFloor _ _) (addRightFloor _ _)))
    · rw [ite_eq_right e]
      exact PairedPrefix.eq9TailBudget s d h.1 t h.2.1 e

private theorem pairEntryBudget (s d C:M)(h:UnifiedSource.Guard0 s d)(t:PairedPrefix.tag s=lit 7∨PairedPrefix.tag s=lit 9)
    (hc:coreCap leafCapPR (UnifiedSource.leafM Z s d)≤ₚC):
    PairedPrefix.tail (PairedPrefix.mkM Z s)≤ₚat1 quadraticGrowPR C ∧
    coreCap leafCapPR (prefixNodeM (PairedPrefix.mkM Z s) d)≤ₚat1 quadraticGrowPR C:=by
  have b:=(frameCompleteCap s d C h).mp hc
  have G:GrowLaw (M:=M) quadraticGrowPR:=quadraticGrowLaw
  have cg:C≤ₚat1 quadraticGrowPR C:=G.1 C
  have w:PairedPrefix.pairTailM s≤ₚC:=leTrans (pairTailBudget s d h t) b.2.1
  have dc:d≤ₚC:=leTrans (crossFloor d) b.2.1
  let U:=PairedPrefix.commonM s
  have margin:U⊕ₚlit 4≤ₚat1 quadraticGrowPR C:=by
    have p:=quadraticGrowCapMargin C (PairedPrefix.pairTailM s) w
    have small:PairedPrefix.pairTailM s⊕ₚlit 4≤ₚat1 quadraticGrowPR C:=leTrans (leAddLeft _ (leStep (lit 4))) (leTrans (leAddLeft _ (leStep (lit 5))) p)
    rcases t with t|t
    · unfold U PairedPrefix.commonM;rw [ite_eq_left t]
      have n:=PairedPrefix.witnessLogBudget s C h.1 t (leTrans h.2.1 dc) b.2.2.2
      have np:=quadraticGrowTermMargin C (PairedPrefix.witness s) n
      have ee:S (S (PairedPrefix.witness s))⊕ₚlit 4=PairedPrefix.witness s⊕ₚlit 6:=by
        -- model addition by fixed numeral, only successor equations
        simp only [show (lit 4:M)=S (S (S (S Z))) from rfl,show (lit 6:M)=S (S (S (S (S (S Z))))) from rfl,addS,addZ]
      rcases leOrLt (PairedPrefix.pairTailM s) (S (S (PairedPrefix.witness s))) with lt|lt
      · rw [maxRight _ _ lt,ee];exact np
      · rw [maxLeft _ _ (leTrans (leStep _) lt)];exact small
    · unfold U PairedPrefix.commonM;rw [ite_eq_right (show PairedPrefix.tag s≠lit 7 from by rw [t];exact nL 9 7 (by decide))]
      exact small
  refine ⟨?_,?_⟩
  · rw [PairedPrefix.tailExact,(PairedPrefix.mkFields _ _).1,(PairedPrefix.mkFields _ _).2,show (Z:M)=lit 0 from rfl,MacroPrefix.litSub]
    exact margin
  · apply (prefixCoreCapBound _ _ _).mpr
    refine ⟨leTrans b.1 cg,leTrans b.2.1 cg,(PairedPrefix.capBounds _ _).mpr ?_⟩
    rw [pairEntryEnd,(PairedPrefix.mkFields _ _).2]
    refine ⟨leTrans b.2.2.1 cg,leTrans b.2.2.2 cg,?_⟩
    rcases t with t|t
    · rw [ite_eq_left t]
      have n:=PairedPrefix.witnessLogBudget s C h.1 t (leTrans h.2.1 dc) b.2.2.2
      exact leTrans (addRightFloor _ _) (quadraticGrowTermMargin C _ n)
    · rw [ite_eq_right (show PairedPrefix.tag s≠lit 7 from by rw [t];exact nL 9 7 (by decide))];exact leZ _

theorem framePairPoint (s i d:M)(h:UnifiedSource.Guard0 s d)(tg:F (G (MP.proofM s))=lit 7∨F (G (MP.proofM s))=lit 9):
    let p:=UnifiedSource.leafM Z s d
    localPoint leafCheckPR leafCapPR quadraticGrowPR p i
      (resultM (at2 rulePR p i) (at2 predPR p i) (at2 receiptPR p i))
      (resultM (at2 rulePR p Z) (at2 predPR p Z) (at2 receiptPR p Z)):=by
  dsimp only
  have ri:=framePairResult s i d tg
  have rz:=framePairResult s Z d tg
  dsimp only at ri rz
  rw [ri.1,ri.2.1,ri.2.2,rz.1,rz.2.1,rz.2.2]
  let p:=UnifiedSource.leafM Z s d
  let q:=prefixNodeM (PairedPrefix.mkM Z s) d
  let r:M:=NormalizedIdentity.viewM (lit 7) Z Z Z
  let C:=capMax leafCapPR p i
  have bg:=pairEntryBudget s d C h tg (capMaxLeft _ _ _)
  have f:=UnifiedSource.fields Z s d
  have g:=prefixFields (PairedPrefix.mkM Z s) d
  have tag:rtag r=lit 7:=by unfold r;exact (ruleViewFields (lit 7) Z Z Z).1
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · unfold ruleShape;dsimp only;rw [tag,ite_eq_right (show (lit 7:M)≠Z from nL 7 0 (by decide)),ite_eq_left rfl];exact True.intro
  · exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  · unfold resourceRule;rw [tag];exact ⟨fun e=>False.elim (nL 7 4 (by decide) e),fun e=>False.elim (nL 7 6 (by decide) e)⟩
  · intro _
    refine ⟨prefixProper _ _ (pairEntryValid s d h tg),?_,?_,?_,?_,?_,fun _=>rfl⟩
    · rw [g.2.2.2.1];exact leZ _
    · rw [g.2.2.2.2.1];exact leZ _
    · apply (extrasAccess _ _ _ tag).mpr
      rw [g.2.1,pairEntryEnd,UnifiedSource.frameEnd]
      exact fun _ ha=>ha
    · unfold debt
      rw [tag,ite_eq_right (nL 7 4 (by decide)),g.2.2.1,PairedPrefix.rankExact,rankFiniteSucc]
      rw [UnifiedSource.frameOrdinal,NormalizedGen.rankExact,NormalizedGen.coeffExact,scaledRankExact]
      have ez:triple (Z:M)=Z:=by unfold triple;rw [addZ,addZ]
      rw [ez]
      apply SmallRank.receiptInfo (S (MP.twice (F (MP.proofM s)))) Z Z _ _ (.inl (leSucc (leZ _)))
      intro _
      have right:=receiptBoundAtRight leafCapPR quadraticGrowPR p i r
      unfold capAfter at right
      rw [tag,ite_eq_right (nL 7 3 (by decide))] at right
      exact leTrans bg.1 right
    · unfold capAfter;rw [tag,ite_eq_right (nL 7 3 (by decide))];exact bg.2

#print axioms framePairPoint
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
