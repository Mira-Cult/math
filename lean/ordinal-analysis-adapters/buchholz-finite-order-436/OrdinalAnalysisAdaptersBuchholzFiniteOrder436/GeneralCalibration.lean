import NativeExactReaderRank
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralObject
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.Names
open Z3Source
open Aperture.Levels
open NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal NativeCalibration
noncomputable section
/-- The exact native-reader calibration bounds the ordinal type of every
accepted PR presentation, independently of its source construction. -/
theorem acceptedType_lt_Z2 (i : Present 2) :
    Ordinal.type (presentRelation i) < gradeNorm 2 := by
  obtain ⟨q,hq,he⟩ := exactProofReaderWitness i
  rw [←he]
  exact lt_of_le_of_lt (sourceLeRoot source q) (gradeRootNormStrict (by decide) q hq)

#print axioms acceptedType_lt_Z2
end
end ClassicalBuchholz.GeneralObject
