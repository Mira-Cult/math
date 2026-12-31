import OrdinalAnalysisAdaptersBuchholzPi11Proof436.UObjectMeaning
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysis.Adapters

/-! Canonical object-theory capability for the actual PR U_N image.
The source formula, legal test and numerical comparison are all fixed
independently of the derivation. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2
open PALogic.Spec.PA (Env)
open Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
open OrdinalAnalysis

def uNotation (N : Nat) : OrdinalNotation := OrdinalNotation.ofOrder
  ⟨fun t=>test imagePR N t=1,fun u v=>test comparePR u v=1⟩

theorem uLegalMeaning (N t : Nat) : (uNotation N).order.legal t ↔ ImageDomain N (uncode t) := by
  unfold uNotation OrdinalNotation.ofOrder
  change test imagePR N t=1 ↔ ImageDomain N (uncode t)
  rw [imageDomainExact,code_uncode]

theorem uBeforeMeaning (N u v : Nat) : (uNotation N).order.before u v ↔ LT (uncode u) (uncode v) :=
  OrdinalAnalysisAdaptersParameterFree436.cutBefore u v

theorem uFullMeaning (N : Nat) (a : Env) (s : IndexEnv (Nat→Prop)) :
    (generatedUFormula N).holdsIndexed (fun S : Nat→Prop=>S) a s ↔
      WellFoundedSpec (uNotation N).order := by
  rw [generatedUSemantics]
  let O:=(uNotation N).order
  constructor
  · rintro ⟨_,h⟩
    constructor
    constructor
    intro t
    let P : Nat→Prop:=fun v=>∀ hv:O.legal v,Acc O.lt ⟨v,hv⟩
    have step : ∀ v,ImageDomain N v →
        (∀ u,LT u v→ImageDomain N u→P (code u))→P (code v) := by
      intro v hv ih hv'
      constructor
      intro u hu
      have hlt:LT (uncode u.val) v:=by
        have h := (uBeforeMeaning N u.val (code v)).mp hu
        rwa [uncode_code] at h
      have hu':= (uLegalMeaning N u.val).mp u.property
      have acc:=ih (uncode u.val) hlt hu'
      have eq : code (uncode u.val)=u.val:=code_uncode _
      exact (eq ▸ acc : P u.val) u.property
    have h' := h P step (uncode t.val) ((uLegalMeaning N t.val).mp t.property)
    have eq : code (uncode t.val)=t.val:=code_uncode _
    exact (eq ▸ h' : P t.val) t.property
  · intro hw
    refine ⟨⟨fun t=>test imagePR N t=1,fun _=>Iff.rfl⟩,?_⟩
    intro P hp t ht
    let f:O.Carrier→Prop:=fun x=>P x.val
    have step : ∀ x:O.Carrier, (∀ y,O.lt y x→f y)→f x := by
      intro x ih
      have hx := (uLegalMeaning N x.val).mp x.property
      have h := hp (uncode x.val) hx (by
        intro u hu hu'
        have hlegal : O.legal (code u) := (uLegalMeaning N _).mpr (by rwa [uncode_code])
        have hh := ih ⟨code u,hlegal⟩ (by
          apply (uBeforeMeaning N _ _).mpr
          rw [uncode_code]
          exact hu)
        exact hh)
      have eq : code (uncode x.val)=x.val:=code_uncode _
      exact (eq ▸ h : P x.val)
    exact hw.wf.induction (⟨code t,(uLegalMeaning N _).mpr (by rwa [uncode_code])⟩ : O.Carrier) step

theorem generatedUActualMeaning (N : Nat) :
    Capability.Justification.FormulaMeaning fullTruth (generatedUFormula N)
      (WellFoundedSpec (uNotation N).order) := by
  constructor
  constructor
  · intro h
    exact (uFullMeaning N (fun _=>0) (fun _ _=>False)).mp (h _ _)
  · intro h a s; exact (uFullMeaning N a s).mpr h

theorem generatedUPi11Certificate (N : Nat) :
    ∃ c : L2Logic.ACA0.Certificate, L2Logic.Pi11CA0.check c (generatedUFormula N)=true := by
  obtain ⟨c,h⟩:=L2Logic.ACA0.Certificate.acceptsComplete L2Logic.Pi11CA0.extraExact (generatedUPi11Derives N)
  exact ⟨c,(L2Logic.ACA0.Certificate.checkExact L2Logic.Pi11CA0.extraExact _ _).mpr h⟩

noncomputable def generatedUPi11ObjectWF (N : Nat) :
    Capability.Justification.ObjectWF pi11Base (uNotation N).order fullTruth (generatedUFormula N) :=
  ⟨generatedUActualMeaning N,⟨Classical.choose (generatedUPi11Certificate N),Classical.choose_spec (generatedUPi11Certificate N)⟩⟩

#print axioms generatedUActualMeaning
#print axioms generatedUPi11ObjectWF
end ParameterFreeReaders.ObjectID.Named
