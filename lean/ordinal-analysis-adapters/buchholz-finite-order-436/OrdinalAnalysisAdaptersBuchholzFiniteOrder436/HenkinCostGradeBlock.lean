import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostHigherFundamental
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostLiteralBlock
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open Aperture.PRA (Z O at3)
noncomputable section
variable {B : Base}

theorem literalCostBlockOfGood (e : Nat)
    (hc : CostGood (B:=B) (rootCostM (Aperture.PRA.lit e)))
    {R : Q B→Q B→Prop} (rv : BinaryVisible B R) (wf : NoBad B R)
    (lin : RelativeCompare.LinearBase R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) :
    NoBad B (fun y x=>at3 (costBlockPR e r) p y x=O) := by
  obtain ⟨M⟩:=membershipExists (B:=B)
  obtain ⟨C⟩:=lexExists false rv
  obtain ⟨D⟩:=lexExists true (markBeforeVisible C)
  let P : Q B→Prop := fun _=>True
  have wf' : NoBad B (Restrict P R) := NoBad.mono wf (fun _ _ h=>h.2.2)
  have h := decoratedTrieWF M (markAlphabetVisible M (trueVisible B)) D
    (markAlphabetWF M C (trueVisible B) wf') _ hc
  apply NoBad.mono h
  intro y x hxy
  obtain ⟨hy,hx,hl⟩:=(costBlockExact e r p y x).mp hxy
  exact ⟨⟨fun _ _=>.inr (fun _ _=>trivial),rootValidNonzero e y hy⟩,
    ⟨fun _ _=>.inr (fun _ _=>trivial),rootValidNonzero e x hx⟩,
    (costHistoryExact C D r p hb lin y x).mpr hl⟩

theorem gradeLiteralBlock (g : Nat) (bound : g+2≤B.level)
    (cert : FiniteTrace.OperatorCertificate.Cert) {a : Aperture.Tier.Ty}
    (hc : FiniteTrace.OperatorCertificate.infer g [] cert=some a)
    {R : Q B→Q B→Prop} (rv : BinaryVisible B R) (wf : NoBad B R)
    (lin : RelativeCompare.LinearBase R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) :
    NoBad B (fun y x=>at3 (costBlockPR
      (exprCode (FiniteTrace.StructuralMajorant.emit (FiniteTrace.OperatorCertificate.source cert))) r) p y x=O) :=
  literalCostBlockOfGood _ (closedGradeCertificateGood B g bound cert hc) rv wf lin r p hb

#print axioms gradeLiteralBlock
end
end FiniteOrderAnalysis.HenkinCostAccessibility
