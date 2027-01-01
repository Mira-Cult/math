import OrdinalAnalysisAdaptersPAClockReflection436.SelectedReplyBudget
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
theorem selectedMarkerArgBound (L:CoreLeafOps)(leafCap:PR 1)(q p w k c:M)
    (resource:resourceRule leafCap p (selectedRule L q p w k))
    (hcap:coreCap leafCap p≤ₚk)(hk:k≤ₚc)(hc:lit 4≤ₚc)(hj:selectedReply L q p w k≤ₚc):
    markerArg L q p w k≤ₚc:=by
  rw [markerArgExact]
  by_cases h2:rtag (selectedRule L q p w k)=lit 2
  · rw [ite_eq_left h2,rInversionIndexExact,ite_eq_left h2]
    split
    · exact leZ _
    · exact leTrans (show (O:M)≤ₚlit 4 from leSucc (leZ _)) hc
  · rw [ite_eq_right h2]
    by_cases h4:rtag (selectedRule L q p w k)=lit 4
    · rw [ite_eq_left h4]
      exact leTrans (resource.1 h4) (leTrans hcap hk)
    · rw [ite_eq_right h4];exact hj
theorem selectedCapAfterBound (L:CoreLeafOps)(leafCap grow:PR 1)(f n p w k c:M)
    (gg:GrowLaw (M:=M) grow)
    (cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (shape0:ruleShape p Z (sourceView0 L p))
    (stable:stableRule (selectedRule L (pairN f n) p w k) (sourceView0 L p))
    (cap:coreCap leafCap p≤ₚk)(k4:lit 4≤ₚk)(hk:k≤ₚc)
    (jBound:selectedReply L (pairN f n) p w k≤ₚc)
    (growBound:at1 grow k≤ₚc):
    capAfter leafCap grow p (selectedReply L (pairN f n) p w k) (selectedRule L (pairN f n) p w k)≤ₚc:=by
  unfold capAfter
  by_cases h3:rtag (selectedRule L (pairN f n) p w k)=lit 3
  · rw [ite_eq_left h3]
    exact (normMaxLe _ _ _).mpr ⟨leTrans cap hk,jBound⟩
  · rw [ite_eq_right h3]
    have h0:rtag (sourceView0 L p)≠lit 3:=fun h=>h3 (stable.1.trans h)
    have small:=selectedFiniteReplyLe L f n p w k cover shape0 h0 k4
    exact leTrans (gg.monotone _ _ ((normMaxLe _ _ _).mpr ⟨cap,small⟩)) growBound
theorem selectedReceiptBound (leafCap:PR 1)(p j k B c:M)(cap:coreCap leafCap p≤ₚk)
    (hB:lit 4≤ₚB)(ready:markerReserve B k≤ₚc)
    (paid:power3 (S j)≤ₚc):receiptBound leafCap p j≤ₚc:=by
  have old:power3 (S k)≤ₚc:=(resourceChoiceReady k k B c (leR _) hB ready).2.1
  unfold receiptBound capMax normMax
  split
  · exact paid
  · exact leTrans (PALogic.Spec.PA.Signed.Preproof.power3Mono _ _ (leSucc cap)) old
theorem capNextFields (k j i c actual:M)(hk:k≤ₚc)(hj:j≤ₚc)(hi:i≤ₚc)(hactual:actual≤ₚc):
    let l:=normMax (normMax (normMax k j) i) actual
    k≤ₚl∧i≤ₚl∧actual≤ₚl∧l≤ₚc:=by
  dsimp only
  let l:=normMax (normMax (normMax k j) i) actual
  have h:=(normMaxLe _ _ l).mp (leR l)
  have h2:=(normMaxLe _ _ l).mp h.1
  have h3:=(normMaxLe _ _ l).mp h2.1
  exact ⟨h3.1,h2.2,h.2,(normMaxLe _ _ _).mpr ⟨(normMaxLe _ _ _).mpr ⟨(normMaxLe _ _ _).mpr ⟨hk,hj⟩,hi⟩,hactual⟩⟩
#print axioms selectedCapAfterBound
#print axioms selectedReceiptBound
end PALogic.Spec.PA.Signed.FalsePlan
