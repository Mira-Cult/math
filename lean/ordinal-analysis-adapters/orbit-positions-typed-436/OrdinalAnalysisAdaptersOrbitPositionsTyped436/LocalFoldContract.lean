import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFields
set_option autoImplicit false
set_option warningAsError true
universe u
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

/-- Actual lexical fold at a local package. The high handler consumes
represented local coordinates of that exact occurrence, rather than
assuming a type cast from the global callback. -/
def LocalFoldRep : Prop := ∀ j o,sys.contains o j→∀ (t : ClassTree wf j) x,
  STree wf sys j t x→∀ R (h : LAnswer wf sys j (fun c _=>SLocal wf sys c o) R),
  h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package o)) R) (h.handlers wf sys ++ [x]))

#print axioms LocalFoldRep
end NativeLongAsk.IterativeCollapseTerms.Abstract
