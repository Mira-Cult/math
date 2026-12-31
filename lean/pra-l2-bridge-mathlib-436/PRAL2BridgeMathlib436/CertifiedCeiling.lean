import PRAL2Bridge.OrderSuccessorProof
import ArithmeticCodingMathlib.CertifiedCeiling

/-! Literal ACA0-extension instance of the proof-theoretic ceiling
obstruction. The sole theory parameter is an arbitrary extra-axiom
predicate in the original L2 Hilbert calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code ArithmeticCodingMathlib.CertifiedCeiling Ordinal
noncomputable section

/-- An accepted presentation is a provably well-founded literal
PR comparator which is linearly ordered. Under the manuscript's
Π¹₁ soundness premise it is an actual well-order. Using actual
well-orders below is also a valid theorem without that premise. -/
def Certified (T : L2Logic.L2.Form→Prop) (p : PR 2) : Prop :=
  L2Logic.ACA0.Derives T (wfF p) ∧ IsWellOrder Nat (relation p)

theorem certified_iff_of_sound {T : L2Logic.L2.Form→Prop}
    (sound : ∀ p,L2Logic.ACA0.Derives T (wfF p)→WellFounded (relation p))
    (p : PR 2) :
    Certified T p ↔ L2Logic.ACA0.Derives T (wfF p) ∧ Std.Trichotomous (relation p) := by
  constructor
  · rintro ⟨h,w⟩
    exact ⟨h,w.toTrichotomous⟩
  · rintro ⟨h,l⟩
    exact ⟨h,{toTrichotomous:=l,wf:=sound p h}⟩

def orderType (T : L2Logic.L2.Form→Prop) (i : {p // Certified T p}) : Ordinal.{0} :=
  certifiedType (Certified T) (fun _ h=>h.2) i

def proofTheoreticCeiling (T : L2Logic.L2.Form→Prop) : Ordinal.{0} :=
  ⨆ i,orderType T i

theorem certifiedSuccessor (T : L2Logic.L2.Form→Prop) (p : PR 2)
    (h : Certified T p) : Certified T (adjoinTop p) := by
  let _ := h.2
  exact ⟨L2Logic.ACA0.Derives.mp (addTopPreservesWF p) h.1,successorWellOrder p⟩

/-- Article 1, Proposition 9.1: no certified well-order in a theory
extending ACA0 has type equal to that theory's exact ceiling. The
successor-closure premise is not an additional hypothesis: it is
discharged by the original ACA0 source proof. -/
theorem acaExtensionCeilingStrict (T : L2Logic.L2.Form→Prop) (i : {p // Certified T p}) :
    orderType T i < proofTheoreticCeiling T :=
  certificateCeilingStrict (Certified T) (fun _ h=>h.2) (certifiedSuccessor T) i

#print axioms certified_iff_of_sound
#print axioms certifiedSuccessor
#print axioms acaExtensionCeilingStrict
end
end L2Logic.ACA0.PRWellFoundedness
