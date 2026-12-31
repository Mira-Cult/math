import OrdinalAnalysisAdaptersACA0436.Certificates
import PRAL2Bridge.OrderSuccessorProof
import OrdinalAnalysis.Justification
import OrdinalAnalysis.Derivations

/-! Exact relative WF dictionary for ACA0's greatest-point extension.
The object implication is materialized in the original certificate
checker. Its premise is a separate literal formula, not a theorem
assumed by the checker. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysisAdaptersACA0436.SuccessorWF
open OrdinalAnalysis OrdinalAnalysis.Operational
open OrdinalAnalysisAdaptersACA0436.Certificates
open L2Logic L2Logic.L2 L2Logic.ACA0 L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code

def base : NamedBase where
  name := "ACA0 (original Hilbert certificate calculus)"
  presentation :=
    { Formula := L2.Form
      Proof := Certificate
      checks := Certificate.check noExtraCheck
      proves := Certificate.Accepts noExtra
      checkExact := fun p f=>Certificate.checkExact noExtraExact p f }
  implies := L2.Form.imp

def order (p : PR 2) : OrdinalAnalysis.Order Nat where
  legal _ := True
  before y x := test p y x=1

def truth (f : L2.Form) : Prop :=
  f.holdsIndexed standardMember (fun _=>0) (fun _ _=>False)

theorem exactMeaning (p : PR 2) :
    Capability.Justification.FormulaMeaning truth (wfF p) (WellFoundedSpec (order p)) := by
  constructor
  rw [truth,wfFStandardExact]
  exact ⟨fun h=>⟨InvImage.wf Subtype.val h⟩,
    fun h=>InvImage.wf (fun n : Nat=>(⟨n,trivial⟩ : (order p).Carrier)) h.wf⟩

noncomputable def implication (p : PR 2) :
    Capability.Justification.BaseImplication base (wfF p) (wfF (adjoinTop p)) := by
  let e := Certificate.complete noExtraExact (addTopPreservesWF (T:=noExtra) p)
  let c := Classical.choose e
  refine ⟨c,?_⟩
  apply (Certificate.checkExact noExtraExact c _).mpr
  obtain ⟨h,e⟩:=Classical.choose_spec e
  exact ⟨(Certificate.validbExact noExtraExact c).mp h,e⟩

noncomputable def relative (p : PR 2) :
    Capability.Justification.ObjectRelativeWF base (order (adjoinTop p))
      (WellFoundedSpec (order p)) truth (wfF p) (wfF (adjoinTop p)) where
  premiseMeaning := exactMeaning p
  conclusionMeaning := exactMeaning (adjoinTop p)
  derivation := implication p

theorem implicationSemantics :
    Capability.Justification.ImplicationSemantics base truth :=
  fun _ _=>Iff.rfl

theorem implicitRelative (p : PR 2) :
    Capability.Justification.ImplicitRelativeWF presentation (order (adjoinTop p))
      (WellFoundedSpec (order p)) truth (.imp (wfF p) (wfF (adjoinTop p))) := by
  constructor
  · constructor
    rw [show truth (.imp (wfF p) (wfF (adjoinTop p))) =
      (truth (wfF p) → truth (wfF (adjoinTop p))) from rfl]
    rw [(exactMeaning p).exact,(exactMeaning (adjoinTop p)).exact]
  · exact addTopPreservesWF p

theorem hostAdjoinTopWF (p : PR 2) (h : WellFounded (fun y x=>test p y x=1)) :
    WellFounded (fun y x=>test (adjoinTop p) y x=1) := by
  have pos : ∀ n,Acc (fun y x=>test (adjoinTop p) y x=1) (n+1) := by
    intro n
    induction n using h.induction with
    | h n ih=>
      constructor
      intro y e
      cases y with
      | zero => simp [adjoinTopExact] at e
      | succ y =>
        apply ih y
        simpa [adjoinTopExact] using e
  constructor
  intro x
  cases x with
  | zero =>
    constructor
    intro y e
    cases y with
    | zero=>simp [adjoinTopExact] at e
    | succ y=>exact pos y
  | succ x=>exact pos x

theorem hostRelative (p : PR 2) :
    Capability.Justification.RelativeWellFoundedness (order (adjoinTop p))
      (WellFoundedSpec (order p)) := by
  constructor
  intro h
  have a := InvImage.wf (fun n : Nat=>(⟨n,trivial⟩ : (order p).Carrier)) h.wf
  exact ⟨InvImage.wf Subtype.val (hostAdjoinTopWF p a)⟩

#print axioms exactMeaning
#print axioms implication
#print axioms relative
#print axioms implicitRelative
#print axioms implicationSemantics
#print axioms hostRelative
end OrdinalAnalysisAdaptersACA0436.SuccessorWF
