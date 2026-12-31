import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostTrie
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostAlphabet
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
open FiniteTrace.LazyNumeric
noncomputable section
variable {B : Base}

/-- Every fixed accepted grade-zero cost operator has internally
well-founded actual decorated receipt paths over any internally
well-founded support alphabet. -/
theorem gradeZeroConcreteTrie (M : Membership B) {P : Q B→Prop} {r : Q B→Q B→Prop}
    (pv : UnaryVisible B P) (wf : NoBad B (Restrict P r))
    (C : Lex false r) (D : Lex true (MarkBefore C))
    (p : FiniteTrace.OperatorCertificate.Cert) {a : Aperture.Tier.Ty}
    (hp : FiniteTrace.OperatorCertificate.infer 0 [] p=some a) :
    NoBad B (Restrict (DecorValid M (markAlphabet M P)
      (rootCostM (Aperture.PRA.lit (exprCode (FiniteTrace.StructuralMajorant.emit
        (FiniteTrace.OperatorCertificate.source p)))))) D.lt) :=
  decoratedTrieWF M (markAlphabetVisible M pv) D (markAlphabetWF M C pv wf) _
    (closedCertificateGood B p hp)

#print axioms gradeZeroConcreteTrie
end
end FiniteOrderAnalysis.HenkinCostAccessibility
