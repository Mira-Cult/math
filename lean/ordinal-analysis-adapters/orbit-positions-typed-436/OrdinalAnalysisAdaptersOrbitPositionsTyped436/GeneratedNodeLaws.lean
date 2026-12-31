import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeWitness
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedRawHighField
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFields
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- The image of the literal node constructor supplies four unconditional
selected constructor laws. The abstract occurrence roster is used only
to interpret high callbacks occurring in arbitrary input trees. -/
theorem nodeWitnessZero {m : Term} (h : NodeWitness g m) (b : I) :
    STree wf sys b (ClassTree.zero wf b) (fieldAt L 8 m) := by
  cases h with
  | intro v c a r s f σ hv=>exact streePrefix wf sys b _ (nodeZeroField v c a r s f σ hv) (srepZero wf sys b)

theorem nodeWitnessSucc {m : Term} (h : NodeWitness g m) (b : I) (t : ClassTree wf b) (x : Term) (r : STree wf sys b t x) :
    STree wf sys b (ClassTree.succ wf t) (.app (fieldAt (.arr L L) 7 m) x) := by
  cases h with
  | intro v c a root s f σ hv=>exact streePrefix wf sys b _ (silentAppL (nodeSuccField v c a root s f σ hv) x) (rawSuccFnRep wf sys b t x r)

theorem nodeWitnessNum {m : Term} (h : NodeWitness g m) (b : I) (t : Nat→ClassTree wf b) (f : Term) (hf : Value f)
    (r : ∀ n k,NumRep n k→STree wf sys b (t n) (.app f k)) :
    STree wf sys b (ClassTree.num wf t) (.app (fieldAt (.arr (.arr CN L) L) 6 m) f) := by
  cases h with
  | intro v c a root s child σ hv=>exact streePrefix wf sys b _ (silentAppL (nodeNumField v c a root s child σ hv) f) (rawNumFnRep wf sys b t f hf r)

theorem nodeWitnessAdd {m : Term} (h : NodeWitness g m) (b : I) (t u : ClassTree wf b) (x y : Term)
    (hx : STree wf sys b t x) (hy : STree wf sys b u y) :
    STree wf sys b (ClassTree.add wf t u) (.app (.app (fieldAt (arrows [L,L] L) 5 m) x) y) := by
  cases h with
  | intro v c a root s child σ hv=>exact streePrefix wf sys b _ (silentAppL (silentAppL (nodeAddField v c a root s child σ hv) x) y) (rawAddFnRep wf sys b t u x y hx hy)

theorem nodeWitnessHigh {m : Term} (hm : NodeWitness g m) {a b : I} (hba : lt b a) (o : sys.Occ)
    (hbo : lt b (sys.tag o)) (t : ClassTree wf b→ClassTree wf a) (k f : Term)
    (hk : NumRep (sys.label b) k) (hf : Value f)
    (hr : ∀ u p,SLocal wf sys b o u p→STree wf sys a (t u) (.app f p)) :
    STree wf sys a (ClassTree.high wf hba t) (.app (.app (fieldAt (arrows [CN,.arr PL L] L) 3 m) k) f) := by
  cases hm with
  | intro v c a root s child σ hv=>
    exact streePrefix wf sys _ _ (silentAppL (silentAppL (nodeHighField v c a root s child σ hv) k) f)
      (rawNodeHighRep wf sys hba o hbo t k f hk hf hr)

#print axioms nodeWitnessHigh

#print axioms nodeWitnessZero
#print axioms nodeWitnessSucc
#print axioms nodeWitnessNum
#print axioms nodeWitnessAdd
end Abstract
end NativeLongAsk.IterativeCollapseTerms
