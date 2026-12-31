import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralIterationStock
import OrdinalAnalysisAdaptersOrbitPositionsBuchholzFiniteOrder436.GeneralIndexCalibration
import OrdinalAnalysisAdaptersOrbitPositionsBuchholzFiniteOrder436.GeneralIterationBit
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.IteratedNumericHost
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code Aperture.Levels
open ClassicalBuchholz.GeneralNumeric ClassicalBuchholz.GeneralObject
open NativeConcreteOrdinal NativeCalibration NativeLongAsk.HistoricalQuietGraph
noncomputable section

/-- The literal numerical source proof and the independently generated host
order identify the same raw comparator/mask at every external stage. -/
def iteratedPresent (n : Nat) : Present 2 := by
  let x := iteratePrograms n
  let h := hostIteration n
  let stock := Z2iterateStock n
  let i : Aperture.Tier.Source.Target.Input 2 :=
    ⟨x.padded,Classical.choose stock,Classical.choose_spec stock⟩
  have ve (a : Nat) : unary x.mask a=1 ↔ h.index.valid a=true := by
    rw [←h.maskEq]
    exact h.presentation.validExact a
  have ce (a b : Nat) (ha : h.index.valid a=true) (hb : h.index.valid b=true) :
      test x.raw a b=1 ↔ h.index.before a b=true := by
    have e := h.presentation.compareExact a b ha hb
    rw [h.cmpEq] at e
    change test (pad x.raw x.mask) a b=1 ↔ h.index.before a b=true at e
    rw [padEval,ite_eq_left ((ve a).mpr ha),ite_eq_left ((ve b).mpr hb)] at e
    exact e
  exact paddedPresent h.encoding x.raw x.mask ve ce i rfl (fun a b _ _=>iterateRawBit n a b)

theorem iteratedPresentCode (n : Nat) : (iteratedPresent n).code=(iteratePrograms n).padded := rfl

/-- Every independently generated finite G-iterate lies strictly below
the calibrated Z₂ ordinal; the source proof uses Z₂ itself, not a higher
sort or an assumed ordinal bound. -/
theorem iteratedHeight_lt_Z2 (n : Nat) : (hostIteration n).height < gradeNorm 2 := by
  let a := hostIteration n
  let : IsWellOrder (TagCarrier a.index) (@tagLT a.index) := a.wo
  exact rawCollapseRank_lt_Z2 (iteratedPresent n) a.presentation
    ((iteratedPresentCode n).trans a.cmpEq.symm) a.greatest

/-- The height is the one of the original independently defined G-iteration,
not merely a recoded order of unrelated ordinal type. -/
theorem omegaGIterate_lt_Z2 (n : Nat) : (omegaOrdinalSeed.G_iterate n).height < gradeNorm 2 := by
  rw [←hostIterationHeightEq n]
  exact iteratedHeight_lt_Z2 n

theorem omegaGIterateStrict (n : Nat) :
    (omegaOrdinalSeed.G_iterate n).height < (omegaOrdinalSeed.G_iterate (n+1)).height := by
  rw [←hostIterationHeightEq n,←hostIterationHeightEq (n+1)]
  exact hostIteration_strict n

#print axioms iteratedPresent
#print axioms iteratedPresentCode
#print axioms iteratedHeight_lt_Z2
#print axioms omegaGIterate_lt_Z2
#print axioms omegaGIterateStrict
end
end NativeLongAsk.OrderSemantic.OrbitPosition
