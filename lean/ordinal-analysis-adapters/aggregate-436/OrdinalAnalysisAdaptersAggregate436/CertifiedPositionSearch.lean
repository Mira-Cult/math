import OrdinalAnalysisAdaptersAggregate436.NumericReceiptNotation
import ArithmeticCoding.CertifiedSearch
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open Aperture.Bridge Aperture.Code
open Aperture.Batch (encode decode decoded)
open ReceiptSyntax

/-- Numerical task for admission of the nominated structural address
in the nominated actual erased value. -/
def admissionTaskCode (value addr : Nat) : Nat := tagged 0 (encode value addr)

theorem admissionCandidateExists {v : Value} {a : Nat} (h : NumericAdmits v a) :
    ∃ r,test admissionPairPR r (admissionTaskCode (valueCode (eraseVal v)) a)=1 := by
  obtain ⟨x,hx,hvalid⟩ := h
  have e := Address.decodeSound hx
  obtain ⟨r,hr⟩ := (numericAdmissionExact v x).mp hvalid
  change unary admissionReceiptPR r=1 ∧ receiptTask r=tagged 0 (encode (valueCode (eraseVal v)) x.code) at hr
  rw [e] at hr
  exact ⟨r,(admissionPairExact _ _).mpr hr⟩

theorem admissionSyntaxValid {v : Value} {a : Nat} (h : NumericAdmits v a) :
    unary addressSyntaxValidPR a=1 := by
  obtain ⟨x,hx,_⟩ := h
  exact (addressSyntaxOne _).mpr ⟨x,Address.decodeSound hx⟩

/-- The executable position selection is a numerical μ-search, not
a classical choice of a host order embedding. Its only dynamic
input is the value and address code, and existence is proof-erased. -/
def certifiedPositionSearch (value addr : Nat)
    (h : ∃ r,test admissionPairPR r (admissionTaskCode value addr)=1) : Nat :=
  encode addr (leastReceiptSearch admissionPairPR (admissionTaskCode value addr) h)

theorem certifiedPositionValid (value addr : Nat)
    (h : ∃ r,test admissionPairPR r (admissionTaskCode value addr)=1)
    (ha : unary addressSyntaxValidPR addr=1) :
    unary (positionValidPR value) (certifiedPositionSearch value addr h)=1 := by
  rw [positionValidExact]
  simp only [certifiedPositionSearch,decoded,ha,true_and]
  exact leastReceiptSearchExact _ _ _

theorem certifiedPositionDecode (value addr : Nat)
    (h : ∃ r,test admissionPairPR r (admissionTaskCode value addr)=1) :
    (decode (certifiedPositionSearch value addr h)).1=addr := by
  simp [certifiedPositionSearch,decoded]

/-- Root numerical evaluation receipt by the same executable search.
The premise is only that an actual evaluator run exists. -/
def certifiedEvalSearch (t : NativeLongAsk.Term)
    (h : ∃ v,Eval t primitiveEnv v) : Nat :=
  leastReceiptSearch evalPairPR (stageTaskCode t) (by
    obtain ⟨v,hv⟩ := h
    obtain ⟨r,hr⟩ := stageLeastReceipt hv
    exact ⟨r,((leastAcceptExact _ _ _).mp hr).1⟩)

theorem certifiedEvalAccepted (t : NativeLongAsk.Term)
    (h : ∃ v,Eval t primitiveEnv v) :
    test (leastAccept evalPairPR) (certifiedEvalSearch t h) (stageTaskCode t)=1 :=
  leastReceiptSearchExact _ _ _

theorem certifiedEvalValue {t : NativeLongAsk.Term} {v : Value}
    (h : ∃ w,Eval t primitiveEnv w) (hv : Eval t primitiveEnv v) :
    receiptValue (certifiedEvalSearch t h)=valueCode (eraseVal v) :=
  stageReceiptOutput hv (certifiedEvalAccepted t h)

#print axioms certifiedPositionValid
#print axioms certifiedEvalValue
end NativeLongAsk.OrderSemantic