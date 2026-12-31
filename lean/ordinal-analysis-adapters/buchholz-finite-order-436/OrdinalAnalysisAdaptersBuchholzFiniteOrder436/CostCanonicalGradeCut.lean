import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCanonicalCutEmbedding
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostGradeSum
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.Batch
open OrdinalAnalysis
open StructuralMajorant FiniteTrace.OperatorCertificate
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteOrderAnalysis.HenkinCostAccessibility (certSourceCode Accepted0)
open FiniteTrace.LazyNumeric
noncomputable section

variable {r : PR 3} {par : Nat} {lin : HostLinear r par}

def fixedCutEmbedAt (g N : Nat) (a : CanonicalFull (hostOrder r par lin) g) : Nat :=
  match a with
  | .inl n=>encode 0 n
  | .inr p=>encode 1 (embedRoster (operator p.label) (labelPayload p) (sortedRosterAt g N))

theorem fixedCutStrictAt (g N : Nat) (a b : CanonicalFull (hostOrder r par lin) g)
    (ha : canonicalCut N a) (hb : canonicalCut N b) (h : canonicalFullLT a b) :
    host3 (costCutPR r ((sortedRosterAt g N).map certSourceCode)) par (fixedCutEmbedAt g N a) (fixedCutEmbedAt g N b)=1 := by
  cases a with
  | inl a=>
    cases b with
    | inl b=>
      simp only [fixedCutEmbedAt,costCutPR,sumHost]
      exact naturalHost _ _ _ h
    | inr b=>simp [fixedCutEmbedAt,costCutPR,sumHost]
  | inr a=>
    cases b with
    | inl b=>contradiction
    | inr b=>
      have ca := sortedRosterCompleteAt g N ha (acceptedLabel a)
      have cb := sortedRosterCompleteAt g N hb (acceptedLabel b)
      simp only [fixedCutEmbedAt,costCutPR,sumHost]
      rcases labelOperatorCases a b h with h|e
      · exact rosterEmbedStrict r par _ _ _ _ _ (sortedRosterPairwiseAt g N) ca cb h
      · have hh := labelSameOperatorStrict a b e h
        rw [←e]
        exact rosterEmbedSame r par _ _ _ _ ca hh


#print axioms fixedCutStrictAt
end
end FiniteTrace.LazyFlat
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyFlat
open Aperture.PRA (O at3)
noncomputable section
variable {B : Base}

/-- The explicit finite roster comparator used in fixedCutStrict is
internally well-founded in every eligible source model whenever its
incoming PR support order is internally linear and well-founded. -/
theorem exactGradeCutSource (g N : Nat) (bound : g+2≤B.level) {R : Q B→Q B→Prop}
    (rv : BinaryVisible B R) (wf : NoBad B R) (lin : RelativeCompare.LinearBase R)
    (r : PR 3) (p : Q B) (hb : ∀ a b,R a b↔at3 r p a b=O) :
    NoBad B (fun y x=>at3 (costCutPR r ((sortedRosterAt g N).map certSourceCode)) p y x=O) :=
  costCutWFAt g bound rv wf lin r p hb (sortedRosterAt g N) (fun _c h=>(sortedRosterSoundAt g N h).2)

#print axioms exactGradeCutSource
end
end FiniteOrderAnalysis.HenkinCostAccessibility
