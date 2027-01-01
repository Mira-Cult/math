import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualOccurrenceRoster
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics
variable {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (g : Nat) (R : Nat→Nat→Nat) (e : Encoding I) (S : ImmediateSuccessors C)
variable (hq : HasTagCover C q) (wf : WellFounded (@beforeTag I))
local notation "sys" => actualOccurrences C q g R e S hq

theorem actualNodeValue (o : (sys).Occ) : Value ((sys).package o) := o.witness.value

theorem actualNodeZero (b : Tags I) (o : (sys).Occ) :
    STree wf sys b (ClassTree.zero wf b) (fieldAt L 8 ((sys).package o)) := nodeWitnessZero wf sys o.witness b

theorem actualNodeSucc (b : Tags I) (o : (sys).Occ) (t : ClassTree wf b) (x : Term) (r : STree wf sys b t x) :
    STree wf sys b (ClassTree.succ wf t) (.app (fieldAt (.arr L L) 7 ((sys).package o)) x) := nodeWitnessSucc wf sys o.witness b t x r

theorem actualNodeNum (b : Tags I) (o : (sys).Occ) (t : Nat→ClassTree wf b) (f : Term) (hf : Value f)
    (r : ∀ n k,NumRep n k→STree wf sys b (t n) (.app f k)) :
    STree wf sys b (ClassTree.num wf t) (.app (fieldAt (.arr (.arr CN L) L) 6 ((sys).package o)) f) := nodeWitnessNum wf sys o.witness b t f hf r

theorem actualNodeAdd (b : Tags I) (o : (sys).Occ) (t u : ClassTree wf b) (x y : Term)
    (hx : STree wf sys b t x) (hy : STree wf sys b u y) :
    STree wf sys b (ClassTree.add wf t u) (.app (.app (fieldAt (arrows [L,L] L) 5 ((sys).package o)) x) y) :=
  nodeWitnessAdd wf sys o.witness b t u x y hx hy

theorem actualNodeHigh (a b : Tags I) (o : (sys).Occ) (hba : beforeTag b a) (ha : (sys).contains o a)
    (t : ClassTree wf b→ClassTree wf a) (k f : Term) (hk : NumRep b.val k) (hf : Value f)
    (hr : ∀ u p,SLocal wf sys b o u p→STree wf sys a (t u) (.app f p)) :
    STree wf sys a (ClassTree.high wf hba t) (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 ((sys).package o)) k) f) := by
  have hbo : beforeTag b o.tag := by
    rcases ha with h|h
    · change o.tag=a at h; rw [h]; exact hba
    · exact tagTrans e b.property a.property o.tag.property hba h
  exact nodeWitnessHigh wf sys o.witness hba o hbo t k f hk hf hr

#print axioms actualNodeValue
#print axioms actualNodeZero
#print axioms actualNodeSucc
#print axioms actualNodeNum
#print axioms actualNodeAdd
#print axioms actualNodeHigh
end NativeLongAsk.IterativeCollapseTerms.Abstract
