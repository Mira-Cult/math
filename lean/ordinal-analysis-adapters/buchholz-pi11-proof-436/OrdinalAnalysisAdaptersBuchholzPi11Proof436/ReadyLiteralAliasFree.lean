import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyLiteralNamedHistory
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
theorem literalAliasFreeHistoryWO (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic []) (h : PositiveTyped [] [] t A) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) := by
  apply readyNamedHistoryWO p bank h
  intro n C hEq
  simp at hEq
#print axioms literalAliasFreeHistoryWO
end ParameterFreeReaders.Buchholz.ID.Candidates
