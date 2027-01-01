import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TypedHostOrbit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open NativeLongAsk.ParametricPR.Typed
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open Ordinal

/-- Actual closed typed stage terms, obtained by iterating the fixed
syntactic constructor. These are compactly represented Church records,
not a proof-search procedure. -/
def typedOrbitTerm : Nat→Tm 0 [] [] IndexTy
  | 0 => omegaTypedSeed
  | n+1 => pureTCourse (prependOneTerm (typedOrbitTerm n))

theorem typedOrbitValue (n : Nat) : Value (typedOrbitTerm n).term := by
  cases n with
  | zero => exact .gen _ _
  | succ n => exact .gen _ _

/-- Only the uniform pure-stage semantic preservation theorem is required
to assemble the actual finite orbit. No calibration or order isomorphism
is assumed here. -/
theorem typedOrbitRepOfStep
    (step : ∀ n (x : Tm 0 [] [] IndexTy),
      IndexViewRep (priorHost n).tags (priorHost n).presentation (prependCover (orbitCover n)) (IndexView.unpack x) →
      IndexViewRep (hostIteration (n+1)).tags (hostIteration (n+1)).presentation (orbitCover (n+1))
        (IndexView.unpack (pureTCourse x))) :
    ∀ n,IndexViewRep (hostIteration n).tags (hostIteration n).presentation (orbitCover n)
      (IndexView.unpack (typedOrbitTerm n)) := by
  intro n
  induction n with
  | zero=>exact omegaTypedSeedRep
  | succ n ih=>
    apply step n
    exact indexUnpackPackRep _ _ _ _ (prependOneViewRep (hostIteration n).tags
      (hostIteration n).encoding (hostIteration n).presentation
      (by rw [(hostIteration n).bottomEq,iterationBottom]) (hostIteration n).topEq
      (orbitCover n) (IndexView.unpack (typedOrbitTerm n)) ih (orbitBits n).mask)

#print axioms typedOrbitValue
#print axioms typedOrbitRepOfStep
end NativeLongAsk.IterativeCollapseTerms
