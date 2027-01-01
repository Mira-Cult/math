import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalActualRCA
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open Aperture.Bridge OrdinalAnalysis Ordinal
open scoped Ordinal
theorem actualRCAFreshCalibration :
    Capability.Calibration.SupremumCalibration (·≤·)
      (Installed.fresh (wkl:=false) (extract:=actualRCAExtract)) (ω^ω) :=
  installedFreshCalibration actualRCAExtract_sound (tupleCovered actualRCAExtract_covers actualRCAExtract_sound)
theorem actualRCAPaidCalibration (startup : Installed false actualRCAExtract→Nat) :
    Capability.Calibration.SupremumCalibration (·≤·)
      (fun i : Installed false actualRCAExtract=>Ground.Scheduled.Ranks.counted i.board (startup i))
      (ω^ω) :=
  installedPaidCalibration actualRCAExtract_sound (tupleCovered actualRCAExtract_covers actualRCAExtract_sound) startup

theorem actualRCARegression : ∃ c : L2Logic.ACA0.Certificate,
    Ground.Source.check false (Ground.Tuple.identityTest,c)=true ∧
    ∃ t : Term [] .nat,
      actualRCAExtract (Ground.Tuple.identityTest,c)=some t ∧
      Witness Ground.Tuple.identityTest t ∧
      ∀ f startup,Ground.Scheduled.Executes Ground.Tuple.identityTest (install Ground.Tuple.identityTest t).2 f startup := by
  obtain ⟨c,h⟩:=Ground.Tuple.identityReader
  let ok := (h false).1
  let t := actualRCATerm (Ground.Tuple.identityTest,c) ok
  have wit := actualRCATerm_sound (Ground.Tuple.identityTest,c) ok
  refine ⟨c,ok,t,?_,wit,?_⟩
  · unfold actualRCAExtract
    rw [dite_eq_left ok]
  · intro f startup
    exact Ground.Scheduled.executes _ _ f startup (installTotal wit f)

#print axioms actualRCAFreshCalibration
#print axioms actualRCAPaidCalibration
#print axioms actualRCARegression
end Ground.Elementary.Functional
