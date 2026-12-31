import GradedClockACAProof.ArrowFloorProgressive
import OrdinalAnalysisAdaptersACA0436.Certificates
import OrdinalAnalysis.Justification

/-! Exact named-base dictionary for each fixed-width, all-legal
arrow-only clock's original PR comparison. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysisAdaptersArrowFloorACA436
open OrdinalAnalysis
open OrdinalAnalysisAdaptersACA0436.Certificates
open L2Logic L2Logic.L2 L2Logic.ACA0 L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor

def base : NamedBase where
  name := "ACA0 (original Hilbert certificate calculus)"
  presentation :=
    { Formula := L2.Form
      Proof := Certificate
      checks := Certificate.check noExtraCheck
      proves := Certificate.Accepts noExtra
      checkExact := fun p f=>Certificate.checkExact noExtraExact p f }
  implies := L2.Form.imp

def truth (f:L2.Form):Prop :=
  f.holdsIndexed standardMember (fun _=>0) (fun _ _=>False)

def historyOrder (d:Nat):OrdinalAnalysis.Order Nat where
  legal _:=True
  before y x:=test (program d) y x=1

theorem fixedWidthMeaning (d:Nat):
    Capability.Justification.FormulaMeaning truth (wfF (program d))
      (WellFoundedSpec (historyOrder d)):=by
  constructor
  rw [truth,wfFStandardExact]
  exact ⟨fun h=>⟨InvImage.wf Subtype.val h⟩,
    fun h=>InvImage.wf (fun n : Nat=>(⟨n,trivial⟩ : (historyOrder d).Carrier)) h.wf⟩

theorem fixedWidthDerives (d:Nat):
    L2Logic.ACA0.Derives noExtra (wfF (program d)):=
  L2Logic.ACA0.ArithmeticHenkin.arrowFloorWF d

noncomputable def fixedWidthBaseProof (d:Nat):
    Capability.Justification.BaseProof base (wfF (program d)):=by
  let e:=Certificate.complete noExtraExact (fixedWidthDerives d)
  let c:=Classical.choose e
  refine ⟨c,?_⟩
  apply (Certificate.checkExact noExtraExact c _).mpr
  obtain ⟨h,e⟩:=Classical.choose_spec e
  exact ⟨(Certificate.validbExact noExtraExact c).mp h,e⟩

noncomputable def fixedWidthObjectWF (d:Nat):
    Capability.Justification.ObjectWF base (historyOrder d) truth (wfF (program d)) where
  meaning:=fixedWidthMeaning d
  derivation:=fixedWidthBaseProof d

#print axioms fixedWidthMeaning
#print axioms fixedWidthDerives
#print axioms fixedWidthBaseProof
#print axioms fixedWidthObjectWF
end OrdinalAnalysisAdaptersArrowFloorACA436
