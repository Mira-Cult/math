import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualOccurrenceRoster
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TransportTableRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NodeContainsRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CopyCoordinateRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPrependSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.OrderSemantic.OrbitPosition
open Abstract

namespace Abstract
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
variable (wf : WellFounded (@beforeTag I)) {g : Nat} (R : Nat→Nat→Nat)
variable (agree : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j)
local notation "sys" => actualOccurrences C q g R e S hq

include agree
theorem actualContainsRep (o : (sys).Occ) (b : Tags I) (hb : (sys).contains o b) (k : Term) (hk : NumRep b.val k) :
    NumRep 1 (.app (fieldAt (.arr CN CN) 10 o.m) k) := by
  have h : TagLe I b.val o.d.tag := by
    rcases hb with h|h
    · exact .inl (congrArg Subtype.val h.symm)
    · exact .inr h
  have r:=o.actual.1.containsRep b.val k hk
  have hc : containsValue (validNumeral I) R o.d.tag b.val=1 := containsNumeralAt R agree b.property o.coherent.valid h
  rw [hc] at r
  exact r

theorem actualIndexRead (o : (sys).Occ) (b : Tags I) (hb : (sys).contains o b) (k : Term) (hk : NumRep b.val k) :
    ∃ d,DecoratedCoherent C q b.val d ∧ JRep g d (.app (fieldAt (.arr CN J) 9 o.m) k) := by
  have h : TagLe I b.val o.d.tag := by
    rcases hb with h|h
    · exact .inl (congrArg Subtype.val h.symm)
    · exact .inr h
  obtain ⟨d,hd,path⟩ := o.coherent.lookupPathWith e S hq R agree b.val b.property h
  refine ⟨d,hd,?_⟩
  have r := o.actual.2.1.read o.coherent.validLabels b.val d path k hk
  exact JRep.after (rawChildIndexRead o.m k o.witness.value) r

/-- Exact selected global packing at one class, from the already
established extraction/vector laws at this class, and the local
transport basis (fold at this class, lower extract/vector laws).
The ordinary decorated index used is the actual source record field. -/
theorem actualPackAt (b : Tags I)
    (extract : ∀ o,(sys).contains o b→∀ t p k,NumRep b.val k→SLocal wf sys b o t p→
      STree wf sys b t (.app (.app (fieldAt (arrows [CN,PL] L) 1 o.m) k) p))
    (vec : ∀ o,(sys).contains o b→VectorCoordinateAt wf sys b o)
    (basis : ∀ source target,(sys).contains source b→(sys).contains target b→TransportBasis wf sys b source target) :
    PackCoordinateAt wf sys b := by
  intro source hs t p k hk hr
  rw [sglobalEq wf sys]
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro target ht
  refine slocalPrefix wf sys b target t (rawPackCoordinateApply source.m p k target.m target.witness.value) ?_
  unfold rawPackBody
  refine slocalPrefix wf sys b target t (rawChooseLazyRun PL _ _ _ (actualContainsRep C e S q hq R agree target b ht k hk)) ?_
  simp only [Nat.one_ne_zero,ite_false]
  apply vec target ht t
  obtain ⟨d,hd,hrep⟩:=actualIndexRead C e S q hq R agree source b hs k hk
  let maps:=rawTransportTable PL L PL L (.app (fieldAt (.arr CN J) 9 source.m) k) source.m target.m
  have rep:=transportTableSelected C e S q hq wf sys (basis source target hs ht) d _ hrep
  have rr := transportResultRead C q wf sys rep b hd (.inl rfl) b (.inl rfl) k hk
  exact rr.1 t _ (extract source hs t p k hk hr)

#print axioms actualPackAt
end Abstract
end NativeLongAsk.IterativeCollapseTerms
