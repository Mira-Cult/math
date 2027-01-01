import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOriginalHistoryCertificate
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralHistoryMeaning
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.FixedCutCapability
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric OrdinalAnalysis
open ParameterFreeReaders.ObjectID.Named (pi11Base fullTruth)
/-- All natural codes are included in the original padded history order. -/
def originalHistoryOrder (p : PR 3) (t : ParameterFreeReaders.Term) : Order Nat where
  legal := fun _ => True
  before := fun y x => compare (dispatch p) t y x = true
theorem originalHistoryMeaning (p : PR 3) (t : ParameterFreeReaders.Term) :
    Capability.Justification.FormulaMeaning fullTruth (originalHistoryWOFormula p t)
      (WellFoundedSpec (originalHistoryOrder p t)) := by
  constructor
  constructor
  · intro h
    have wf := (originalHistoryCompareFullMeaning p t (fun _=>0) (fun _ _=>False)).mp
      (h _ _)
    exact ⟨InvImage.wf Subtype.val wf⟩
  · intro h a s
    apply (originalHistoryCompareFullMeaning p t a s).mpr
    exact InvImage.wf (fun n : Nat=> (⟨n,True.intro⟩ : (originalHistoryOrder p t).Carrier)) h.wf
/-- The proof is reified as an accepted original Pi11-CA0 Hilbert certificate.
Selection uses the proved certificate-existence theorem; no proof search
or presentation change appears in the order itself. -/
noncomputable def originalTypedHistoryObjectWF (p : PR 3) {t : ParameterFreeReaders.Term} {A : Ty}
    (h : Typed [] t A) :
    Capability.Justification.ObjectWF pi11Base (originalHistoryOrder p t) fullTruth
      (originalHistoryWOFormula p t) where
  meaning := originalHistoryMeaning p t
  derivation :=
    let hc:=originalTypedHistoryCertificate p h
    ⟨Classical.choose hc,Classical.choose_spec hc⟩
#print axioms originalHistoryMeaning
#print axioms originalTypedHistoryObjectWF
end ParameterFreeReaders.Buchholz.ID.Candidates
