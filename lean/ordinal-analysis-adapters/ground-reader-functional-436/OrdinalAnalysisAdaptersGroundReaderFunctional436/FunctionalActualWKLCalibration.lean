import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalActualWKL
set_option autoImplicit false
namespace Ground.Elementary.Functional
open Aperture.Bridge OrdinalAnalysis Ordinal
open scoped Ordinal

theorem actualWKLFreshCalibration :
    Capability.Calibration.SupremumCalibration (·≤·)
      (Installed.fresh (wkl:=true) (extract:=actualWKLExtract)) (ω^ω) :=
  installedFreshCalibration actualWKLExtract_sound (tupleCovered actualWKLExtract_covers actualWKLExtract_sound)

theorem actualWKLPaidCalibration (startup : Installed true actualWKLExtract→Nat) :
    Capability.Calibration.SupremumCalibration (·≤·)
      (fun i : Installed true actualWKLExtract=>Ground.Scheduled.Ranks.counted i.board (startup i))
      (ω^ω) :=
  installedPaidCalibration actualWKLExtract_sound (tupleCovered actualWKLExtract_covers actualWKLExtract_sound) startup

#print axioms actualWKLFreshCalibration
#print axioms actualWKLPaidCalibration
end Ground.Elementary.Functional
