import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceAdmission
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceCapRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem prefixOrdinal (p d:M):ordM (leafM (lit 3) p d)=ProperPrefix.rankM p:=by
  rw [(fields (lit 3) p d).2.2.1];unfold ordOf
  rw [ite_eq_right (show (lit 3:M)≠Z from Equations.nz _),ite_eq_right (show (lit 3:M)≠O from nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_left rfl]
private theorem loopOrdinal (p d:M):ordM (leafM (lit 4) p d)=ResourceRank.rankM p:=by
  rw [(fields (lit 4) p d).2.2.1];unfold ordOf
  rw [ite_eq_right (show (lit 4:M)≠Z from Equations.nz _),ite_eq_right (show (lit 4:M)≠O from nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl]

theorem prefixInitialGuard (s d:M)(h:Guard0 s d)(tag:F (G (MP.proofM s))=lit 18):
    Guard3 (ProperPrefix.mkM O s) d:=by
  unfold Guard3
  rw [ProperPrefix.frameRead,ProperPrefix.stageRead]
  rw [show (O:M)=lit 1 from rfl,ProperPrefix.endAt1]
  refine ⟨h.1,h.2.1,tag,leR _,?_,?_,?_⟩
  · exact leSucc (leSucc (leZ (lit 3:M)))
  · unfold ProperPrefix.end1M;exact memberTail _ _ _ h.2.2.1
  · unfold ProperPrefix.end1M;exact memberTail _ _ _ h.2.2.2

theorem prefixInitialChild (s d c:M)(h:Guard0 s d)(tag:F (G (MP.proofM s))=lit 18)(pay:triple (lit 4:M)≤ₚc):
    properCore leafCheckPR (leafM (lit 3) (ProperPrefix.mkM O s) d) ∧
    ReceiptInfo (ProperPrefix.rootReceipt s) (ordM (leafM Z s d))
      (appendM (ordM (leafM (lit 3) (ProperPrefix.mkM O s) d)) oneOrd) c:=by
  refine ⟨leafProper (lit 3) _ _ (.inr (.inr (.inr (.inl ⟨rfl,prefixInitialGuard s d h tag⟩)))),?_⟩
  rw [prefixOrdinal,(fields Z s d).2.2.1]
  unfold ordOf;rw [ite_eq_left rfl];exact ProperPrefix.rootPaid s c h.1 pay

theorem loopInitialGuard (p i d:M)(h:Guard3 p d)(final:ProperPrefix.stage p=lit 4):
    ProperLoop.SourceGuard (ProperPrefix.nextLoop p i) d:=by
  have recP:ProperPrefix.mkM (ProperPrefix.stage p) (ProperPrefix.frame p)=p:=decodePair _
  refine ⟨⟨ProperPrefix.loopValid p i h.1 h.2.2.1,?_,?_⟩,?_,?_⟩
  · rw [ProperPrefix.nextLoopExact,(Induction.nodeFields (Z:M) (ProperPrefix.x (ProperPrefix.frame p)) (ProperPrefix.a (ProperPrefix.frame p)) i (consN (pairN (lit 3) i) (ProperPrefix.end4M (ProperPrefix.frame p)))).1];exact leSucc (leZ (lit 2:M))
  · rw [ProperPrefix.nextLoopExact,(Induction.nodeFields (Z:M) (ProperPrefix.x (ProperPrefix.frame p)) (ProperPrefix.a (ProperPrefix.frame p)) i (consN (pairN (lit 3) i) (ProperPrefix.end4M (ProperPrefix.frame p)))).2.2.2.2]
    apply memberTail
    have old:=h.2.2.2.2.2.2
    rw [←recP,final,ProperPrefix.endAt4] at old
    exact old
  · rw [ProperPrefix.nextLoopExact,(Induction.nodeFields (Z:M) (ProperPrefix.x (ProperPrefix.frame p)) (ProperPrefix.a (ProperPrefix.frame p)) i (consN (pairN (lit 3) i) (ProperPrefix.end4M (ProperPrefix.frame p)))).2.2.2.1,(Induction.nodeFields (Z:M) (ProperPrefix.x (ProperPrefix.frame p)) (ProperPrefix.a (ProperPrefix.frame p)) i (consN (pairN (lit 3) i) (ProperPrefix.end4M (ProperPrefix.frame p)))).2.2.2.2]
    exact resourceMemberBound _ _ (memberHead _ _)
  · rw [ProperPrefix.nextLoopExact,(Induction.nodeFields (Z:M) (ProperPrefix.x (ProperPrefix.frame p)) (ProperPrefix.a (ProperPrefix.frame p)) i (consN (pairN (lit 3) i) (ProperPrefix.end4M (ProperPrefix.frame p)))).2.2.1]
    exact ProperPrefix.bodyBudget _ d h.1 h.2.2.1 h.2.1

theorem loopInitialChild (p i d c:M)(h:Guard3 p d)(final:ProperPrefix.stage p=lit 4)(pay:triple (ResourceRank.count (ProperPrefix.nextLoop p i))≤ₚc):
    properCore leafCheckPR (leafM (lit 4) (ProperPrefix.nextLoop p i) d) ∧
    ReceiptInfo (ProperPrefix.universalReceipt p i) (ordM (leafM (lit 3) p d))
      (appendM (ordM (leafM (lit 4) (ProperPrefix.nextLoop p i) d)) oneOrd) c:=by
  refine ⟨leafProper (lit 4) _ _ (.inr (.inr (.inr (.inr ⟨rfl,loopInitialGuard p i d h final⟩)))),?_⟩
  rw [prefixOrdinal,loopOrdinal]
  exact ProperPrefix.universalPaid p i c pay

#print axioms prefixInitialChild
#print axioms loopInitialChild
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
