import GradedClockACAProof.GeneralUpper
import OrdinalAnalysis.Justification
import OrdinalAnalysis.Adapters

/-! Named-base object well-foundedness of the actual all-play order.
The numerical order includes the invalid-code padding as in the
literal comparator. The external level and width are fixed before
the object derivation is requested. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersClosedOpeningPi11436
open OrdinalAnalysis
open L2Logic L2Logic.ACA0 L2Logic.ACA0.PRWellFoundedness
open PALogic.Spec.PA
open Aperture.Bridge Aperture.Code
open Aperture.Graded.Port.Numerical

def pi11Base : NamedBase where
  name := "Pi11-CA0"
  presentation := {
    Formula := L2.Form
    Proof := Certificate
    checks := Pi11CA0.check
    proves := Pi11CA0.Accepts
    checkExact := Pi11CA0.checkExact
  }
  implies := .imp

def fullTruth (p : L2.Form) : Prop :=
  ∀ (a : Env) (s : L2.IndexEnv (Nat → Prop)), p.holdsIndexed standardMember a s

/-- The precise board order, not the order of a proof or a chosen
strategy. All numerical codes have the literal padding semantics. -/
def historyOrder (n d : Nat) : Order Nat where
  legal _ := True
  before := (K n d).lt

theorem historyBefore (n d y x : Nat) :
    (historyOrder n d).before y x ↔ test (orderPR n d) y x = 1 := by
  exact (congrFun (congrFun (ObjectOrder.sameOrder n d) y) x).symm.to_iff

theorem fixedCutMeaning (n d : Nat) :
    Capability.Justification.FormulaMeaning fullTruth (ObjectOrder.sentence n d)
      (WellFoundedSpec (historyOrder n d)) := by
  constructor
  constructor
  · intro h
    have w := (wfFStandardExact (orderPR n d) (fun _=>0) (fun _ _=>False)).mp (h _ _)
    rw [ObjectOrder.sameOrder] at w
    exact ⟨InvImage.wf Subtype.val w⟩
  · intro h a s
    apply (wfFStandardExact (orderPR n d) a s).mpr
    rw [ObjectOrder.sameOrder]
    exact InvImage.wf (fun x : Nat => (⟨x,trivial⟩ : (historyOrder n d).Carrier)) h.wf

theorem fixedCutDerives (n d : Nat) :
    Pi11CA0.Derives (ObjectOrder.sentence n d) := GeneralUpper.derives n d

noncomputable def fixedCutBaseProof (n d : Nat) :
    Capability.Justification.BaseProof pi11Base (ObjectOrder.sentence n d) :=
  ⟨Classical.choose (GeneralUpper.checked n d), Classical.choose_spec (GeneralUpper.checked n d)⟩

noncomputable def fixedCutObjectWF (n d : Nat) :
    Capability.Justification.ObjectWF pi11Base (historyOrder n d) fullTruth (ObjectOrder.sentence n d) :=
  ⟨fixedCutMeaning n d, fixedCutBaseProof n d⟩

/-- No global instance keyed only by a theory name: each exact
external level and width defines a distinct target profile. -/
def key (n d : Nat) : Adapters.AdapterKey where
  theory := "Pi11-CA0"
  analysis := s!"Closed-opening board (level {n}, width {d})"
  base := some "Pi11-CA0"

def profile (n d : Nat) : Adapters.Profile (key n d) (Order Nat) :=
  ⟨historyOrder n d⟩

abbrev contract (n d : Nat) (O : Order Nat) :=
  Capability.Justification.ObjectWF pi11Base O fullTruth (ObjectOrder.sentence n d)

noncomputable section

scoped instance fixedCutProvides (n d : Nat) :
    Adapters.Provides (profile n d) (contract n d) :=
  Adapters.provide _ _ (fixedCutObjectWF n d)

example (n d : Nat) : contract n d (profile n d).target :=
  Adapters.evidence (profile n d) (contract n d)

#print axioms historyBefore
#print axioms fixedCutMeaning
#print axioms fixedCutDerives
#print axioms fixedCutObjectWF
#print axioms fixedCutProvides
end
end OrdinalAnalysisAdaptersClosedOpeningPi11436
