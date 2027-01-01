import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualGCourseRuntime
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TypedIterationAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open NativeLongAsk.ParametricPR.Typed
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open Ordinal Aperture.Code Aperture.Bridge

/-- Actual typed finite orbit, calibrated against the literal independent
recursive comparator and mask programs at each stage. -/
theorem actualTypedOrbitRep (n : Nat) :
    IndexViewRep (hostIteration n).tags (hostIteration n).presentation (orbitCover n)
      (IndexView.unpack (typedOrbitTerm n)) := by
  apply typedOrbitRepOfStep
  intro k x r
  let H:=priorHost k
  have hb : (hostIteration k).index.bottom=1:=by rw [(hostIteration k).bottomEq,iterationBottom]
  exact actualPureTCourseRep H.tags H.encoding H.greatest H.immediate (priorBeforeWF k)
    (prependCover (orbitCover k)) (prependCoverStrict (hostIteration k).tags (hostIteration k).encoding hb _ (orbitCoverStrict k))
    H.presentation (prependIndexBits (hostIteration k).encoding _ (orbitBits k)) (priorCountableWF k) x r

theorem actualTypedOrbitNumeric (n : Nat) :
    MaskRep (unary (iteratePrograms n).mask) (IndexView.unpack (typedOrbitTerm n)).mask.term ∧
    CmpRep (test (iteratePrograms n).padded) (IndexView.unpack (typedOrbitTerm n)).cmp.term := by
  have r:=actualTypedOrbitRep n
  rw [←(hostIteration n).maskEq,←(hostIteration n).cmpEq]
  exact ⟨r.2.2.1,r.2.2.2.1⟩

#print axioms actualTypedOrbitRep
#print axioms actualTypedOrbitNumeric
end NativeLongAsk.IterativeCollapseTerms
