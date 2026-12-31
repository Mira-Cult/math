import OrdinalAnalysisAdaptersOrbitPositionsTyped436.OmegaTypedSeedLookup
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DynamicCollapseSemantics
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code
open OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem omegaMaskProgram : specialize General.omegaValid (.zero : PR 1) (.zero : PR 2)=ClassicalBuchholz.GeneralNumeric.omegaValid := by
  simp [General.omegaValid,ClassicalBuchholz.GeneralNumeric.omegaValid,specialize]
theorem omegaRawCmpProgram : specialize General.omegaRawCmp (.zero : PR 1) (.zero : PR 2)=ClassicalBuchholz.GeneralNumeric.omegaRawCmp := by
  simp [General.omegaRawCmp,ClassicalBuchholz.GeneralNumeric.omegaRawCmp,specialize]
theorem omegaCmpProgram : specialize General.omegaCmp (.zero : PR 1) (.zero : PR 2)=ClassicalBuchholz.GeneralNumeric.omegaCmp := by
  rw [General.omegaCmp,General.specPad,omegaMaskProgram,omegaRawCmpProgram]
  rfl

theorem omegaTypedViewRep : IndexViewRep omegaTags omegaPresentation omegaQ
    (omegaTypedView (g:=g) (Δ:=Δ) (Γ:=Γ)) := by
  refine ⟨canonicalNumRep 1,canonicalNumRep 0,?_,?_,omegaSeedLookupRep⟩
  · have h:=maskFnSpecialize General.omegaValid (dummyMask (g:=g) (Δ:=Δ) (Γ:=Γ)) (dummyCmp (g:=g) (Δ:=Δ) (Γ:=Γ)) (.zero : PR 1) (.zero : PR 2) dummyMaskRep dummyCmpRep
    rw [omegaMaskProgram] at h
    exact h
  · have h:=cmpFnSpecialize General.omegaCmp (dummyMask (g:=g) (Δ:=Δ) (Γ:=Γ)) (dummyCmp (g:=g) (Δ:=Δ) (Γ:=Γ)) (.zero : PR 1) (.zero : PR 2) dummyMaskRep dummyCmpRep
    rw [omegaCmpProgram] at h
    exact h

theorem omegaTypedSeedRep : IndexViewRep omegaTags omegaPresentation omegaQ (IndexView.unpack omegaTypedSeed) :=
  indexUnpackPackRep _ _ _ _ omegaTypedViewRep

#print axioms omegaQStrict
#print axioms omegaSeedLookupRep
#print axioms omegaTypedSeedRep
end NativeLongAsk.IterativeCollapseTerms
