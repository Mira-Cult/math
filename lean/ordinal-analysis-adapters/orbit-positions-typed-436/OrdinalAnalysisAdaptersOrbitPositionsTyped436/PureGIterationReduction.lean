import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PureGSubstitution
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TypedIterationAssembly
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics

/-- The very same closed pure G function is iterated on the actual
closed seed; no rebuilding from the host ordinal construction is
required. -/
def rawGIterate : Nat→Term
  | 0 => omegaTypedSeed.term
  | n+1 => .app pureGCourseClosed.term (rawGIterate n)

theorem rawGIterateSelected (n : Nat) : Silent (rawGIterate n) (typedOrbitTerm n).term := by
  induction n with
  | zero=>exact .refl _
  | succ n ih=>
    exact silentTrans (silentAppR ih (.lam _ _)) (pureGCourseBeta _ (typedOrbitValue n))

#print axioms rawGIterateSelected
end NativeLongAsk.IterativeCollapseTerms
