import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptShapeValidity
import OrdinalAnalysisAdaptersPAClockReflection436.SourceFreeSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

theorem atomRawBounds (l s:Bool)(t u:M):t≤ₚatomRawM l s t u ∧ u≤ₚatomRawM l s t u:=by
  have l':t≤ₚpairN (lit (if l then 1 else 0)) (pairN t u):=leTrans (fstSmall _ _) (sndSmall _ _)
  have r':u≤ₚpairN (lit (if l then 1 else 0)) (pairN t u):=leTrans (sndSmall _ _) (sndSmall _ _)
  cases s
  · exact ⟨l',r'⟩
  · exact ⟨leTrans l' (sndSmall _ _),leTrans r' (sndSmall _ _)⟩

theorem binaryRawBounds (d:Bool)(a b:M):a≤ₚbinRawM d a b ∧ b≤ₚbinRawM d a b:=by
  cases d
  · change a≤ₚpairN (lit 4) (pairN (lit 3) (pairN a (pairN (lit 4) b))) ∧ _
    constructor
    · exact leTrans (fstSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _))
    · exact leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _)))
  · change a≤ₚpairN (lit 3) (pairN (pairN (lit 4) a) b) ∧ _
    exact ⟨leTrans (sndSmall _ _) (leTrans (fstSmall _ _) (sndSmall _ _)),leTrans (sndSmall _ _) (sndSmall _ _)⟩

theorem exRawBounds (x q:M):x≤ₚexRawM x q ∧ q≤ₚexRawM x q:=by
  unfold exRawM
  exact ⟨leTrans (fstSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _)),
    leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _)))⟩

theorem allRawBounds (x b q:M):x≤ₚallRawM x b q ∧ b≤ₚallRawM x b q ∧ q≤ₚallRawM x b q:=by
  unfold allRawM
  exact ⟨leTrans (fstSmall _ _) (sndSmall _ _),
    leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (fstSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _))))),
    leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _)))⟩

#print axioms allRawBounds
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
