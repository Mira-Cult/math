import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOriginalHistoryFamily
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Numeric OrdinalAnalysis
open ParameterFreeReaders.ObjectID.Named (pi11Base fullTruth)
open L2Logic.ACA0 (Certificate)

/-- Acyclic explicit declaration lists, not just the image of the
original-type naming compiler, admit the literal chronological WO proof. -/
theorem originalNamedHistoryWO (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) :=
  readyNamedHistoryWOOfRelative p bank h
    (_root_.ParameterFreeReaders.Buchholz.ID.ND.completeRelativeReady (augmentedHistoryPR p t) p)

theorem originalNamedHistoryCertificate (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    ∃ c : Certificate, Certificate.check L2Logic.Pi11CA0.extraCheck c (originalHistoryWOFormula p t)=true := by
  obtain ⟨c,hc⟩ := Certificate.acceptsComplete L2Logic.Pi11CA0.extraExact (originalNamedHistoryWO p bank h)
  exact ⟨c,(Certificate.checkExact L2Logic.Pi11CA0.extraExact _ _).mpr hc⟩

noncomputable def originalNamedHistoryObjectWF (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    Capability.Justification.ObjectWF pi11Base (originalHistoryOrder p t) fullTruth
      (originalHistoryWOFormula p t) where
  meaning := originalHistoryMeaning p t
  derivation :=
    let hc:=originalNamedHistoryCertificate p bank h
    ⟨Classical.choose hc,Classical.choose_spec hc⟩

/-- The proof family ranges over every actual closed positive named
typing derivation and its acyclic declaration list. -/
structure NamedReaderInput where
  program : PR 3
  declarations : List NamedTy
  acyclic : Acyclic declarations
  term : ParameterFreeReaders.Term
  type : NamedTy
  admitted : PositiveTyped declarations [] term type

theorem originalNamedHistoryProofFamily :
    ProofFamily (fun c f=>Certificate.check L2Logic.Pi11CA0.extraCheck c f=true)
      (fun i : NamedReaderInput=>originalHistoryWOFormula i.program i.term) :=
  ⟨fun i=>originalNamedHistoryCertificate i.program i.acyclic i.admitted⟩

#print axioms originalNamedHistoryWO
#print axioms originalNamedHistoryCertificate
#print axioms originalNamedHistoryObjectWF
#print axioms originalNamedHistoryProofFamily
end ParameterFreeReaders.Buchholz.ID.Candidates
