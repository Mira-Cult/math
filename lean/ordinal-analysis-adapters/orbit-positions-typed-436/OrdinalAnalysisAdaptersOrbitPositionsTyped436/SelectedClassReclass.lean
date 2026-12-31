import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLazyReceipt
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- Restrict a selected answer at the larger class to the smaller
class. The actual high callback tests the same lower-class global
representations. No change of the program or its evaluation is needed. -/
def restrictAnswer {a b : I} (inc : ∀ c,lt c a→lt c b) {R : Ty}
    (h : LAnswer wf sys b (fun c _=>SGlobal wf sys c) R) : LAnswer wf sys a (fun c _=>SGlobal wf sys c) R where
  kind := h.kind
  zero := h.zero
  succ := h.succ
  num := h.num
  high := h.high
  zeroV := h.zeroV
  succV := h.succV
  numV := h.numV
  highV := h.highV
  zeroEval := h.zeroEval
  succEval := h.succEval
  numEval := h.numEval
  highEval := h.highEval
  zeroValue := h.zeroValue
  succValue := h.succValue
  numValue := h.numValue
  highValue := h.highValue
  rep t x := h.rep (t.reclass wf inc) x
  closePrefix e r := h.closePrefix e r
  zeroLaw := h.zeroLaw
  succLaw _t x r := h.succLaw _ x r
  numLaw _f x hv r := h.numLaw _ x hv r
  highLaw c _f k x hk hv r := h.highLaw ⟨c.val,inc _ c.property⟩ _ k x hk hv r

/-- The cumulative class embedding preserves the actual selected L
representation; in particular no silent execution depends on the
larger class chosen to interpret a finite raw subterm. -/
theorem selectedReclass {a b : I} (inc : ∀ c,lt c a→lt c b)
    (t : ClassTree wf a) (x : Term) (r : STree wf sys a t x) :
    STree wf sys b (ClassTree.reclass wf inc t) x := by
  rw [streeEq wf sys] at r ⊢
  obtain ⟨v,e,hv,r⟩:=r
  refine ⟨v,e,hv,?_⟩
  intro R h
  have h' := r R (restrictAnswer wf sys inc h)
  rw [ClassTree.reclass,ClassTree.unrollRoll]
  exact h'

#print axioms selectedReclass
end NativeLongAsk.IterativeCollapseTerms.Abstract
