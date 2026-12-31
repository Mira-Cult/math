import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralCalibration
import OrdinalAnalysisAdaptersOrbitPositionsBuchholzFiniteOrder436.PaddedIndexOrder
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Levels NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal NativeCalibration
open ClassicalBuchholz.GeneralObject
noncomputable section
/-- A literal admitted raw index embedded into an accepted numerical Stock
presentation has top height strictly below the calibrated Z₂ ordinal. -/
theorem rawCollapseRank_lt_Z2 {I : Index} (i : Present 2)
    (P : PRIndexPresentation I) (hi : i.code=P.cmp)
    (G : GreatestTag I) [IsWellOrder (TagCarrier I) (@tagLT I)] :
    tagHeight G < gradeNorm 2 :=
  lt_of_le_of_lt (rawCollapseRank_le i P hi G) (acceptedType_lt_Z2 i)

#print axioms rawCollapseRank_lt_Z2
end
end NativeLongAsk.OrderSemantic.OrbitPosition
