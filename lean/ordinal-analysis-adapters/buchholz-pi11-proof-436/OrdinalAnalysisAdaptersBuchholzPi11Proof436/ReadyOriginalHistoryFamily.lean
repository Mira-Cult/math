import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOriginalHistoryCapability
import OrdinalAnalysis.Calibration
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB OrdinalAnalysis
open L2Logic.ACA0 (Certificate)
/-- The family is indexed by actual closed original typing derivations. -/
structure OriginalReaderInput where
  program : PR 3
  term : ParameterFreeReaders.Term
  type : Ty
  admitted : Typed [] term type
/-- Existence of a checked original Hilbert certificate for every
member of this typed family. This is not numeric proof-code synthesis. -/
theorem originalTypedHistoryProofFamily :
    ProofFamily (fun c f=>Certificate.check L2Logic.Pi11CA0.extraCheck c f=true)
      (fun i : OriginalReaderInput=>originalHistoryWOFormula i.program i.term) :=
  ⟨fun i=>originalTypedHistoryCertificate i.program i.admitted⟩
#print axioms originalTypedHistoryProofFamily
end ParameterFreeReaders.Buchholz.ID.Candidates
