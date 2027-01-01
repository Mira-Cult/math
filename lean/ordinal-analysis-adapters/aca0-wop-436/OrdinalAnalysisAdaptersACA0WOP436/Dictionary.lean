import OrdinalAnalysisAdaptersACA0WOP436.OperatorMeaning
import OrdinalAnalysisAdaptersACA0WOP436.OmegaPreservation
import OrdinalAnalysisAdaptersACA0436.SuccessorWF

/-! Materialized original Hilbert certificate and exact formula meaning
for the independently defined ordinary exponent-word order functor. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysisAdaptersACA0WOP436
open OrdinalAnalysis L2Logic L2Logic.ACA0 L2Logic.OmegaExponent
open OrdinalAnalysisAdaptersACA0436.Certificates
open OrdinalAnalysisAdaptersACA0436.SuccessorWF (base)

noncomputable def preservationProof :
    Capability.Justification.BaseProof base preservationFormula := by
  let e:=Certificate.complete noExtraExact (preservationDerives noExtra)
  let c:=Classical.choose e
  refine ⟨c,?_⟩
  apply (Certificate.checkExact noExtraExact c _).mpr
  obtain ⟨h,eq⟩:=Classical.choose_spec e
  exact ⟨(Certificate.validbExact noExtraExact c).mp h,eq⟩

noncomputable def preservationDictionary :
    Capability.Justification.ObjectOperatorPreservation base OrderFunctor.exponentWords inputOrder
      (fun _=>True) truth preservationFormula where
  meaning:=⟨by
    rw [preservationExact]
    simp only [true_implies]⟩
  derivation:=preservationProof

#print axioms preservationProof
#print axioms preservationDictionary
end OrdinalAnalysisAdaptersACA0WOP436
