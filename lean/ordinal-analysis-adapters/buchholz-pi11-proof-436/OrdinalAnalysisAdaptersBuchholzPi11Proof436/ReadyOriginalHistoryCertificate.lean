import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOriginalTypedHistory
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Numeric
open L2Logic.ACA0 (Certificate)
/-- Existence of an accepted original Hilbert certificate, with no
residual arithmetic/source proof premise. -/
theorem originalTypedHistoryCertificate (p : PR 3) {t : ParameterFreeReaders.Term} {A : Ty}
    (h : Typed [] t A) :
    ∃ c : Certificate, Certificate.check L2Logic.Pi11CA0.extraCheck c (originalHistoryWOFormula p t)=true := by
  obtain ⟨c,hc⟩ := Certificate.acceptsComplete L2Logic.Pi11CA0.extraExact (originalTypedHistoryWO p h)
  exact ⟨c,(Certificate.checkExact L2Logic.Pi11CA0.extraExact _ _).mpr hc⟩
#print axioms originalTypedHistoryCertificate
end ParameterFreeReaders.Buchholz.ID.Candidates
