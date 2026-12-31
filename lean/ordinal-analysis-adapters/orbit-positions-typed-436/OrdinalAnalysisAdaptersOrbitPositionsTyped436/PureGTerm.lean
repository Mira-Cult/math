import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PureCollapseIndex
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependIndexTerms
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- The actual fixed pure proper-type G function on the normalized index
representation (bottom label 1, top label 0), used by every finite
iterate from the omega seed. The arbitrary-model ordinal bound is proved
separately and does not depend on this term. -/
def pureG : Tm g Δ Γ (.arr IndexTy IndexTy) := by
  let x : Tm g Δ (IndexTy::Γ) IndexTy:=Tm.var 0 rfl (indexTyG _ _)
  exact Tm.lam (indexTyG _ _) (collapseIndexTerm (IndexView.unpack (prependOneTerm x)))

def pureGClosed : Tm 0 [] [] (.arr IndexTy IndexTy) := pureG

theorem pureGClosedFormation : GTyped 0 [] [] pureGClosed.term (.arr IndexTy IndexTy) := pureGClosed.typed
theorem pureGClosedPure : Pure pureGClosed.term := pureGClosed.pure

#print axioms pureGClosedFormation
#print axioms pureGClosedPure
end NativeLongAsk.IterativeCollapseTerms
