import OrdinalAnalysis.RawCertificates
import OrdinalAnalysis.CertificateCompilation

/-! Search terms · literal proof serialization | syntactic reflection | malformed certificates

The raw calculus uses codes of closed judgments as formulas. Its two
inputs are *all* natural numbers. A positive raw check recovers both
typed objects and fixes their codes, including the particular proof.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.RawCertificates
open Capability.Derivation
variable {C : Calculus} (R : RawCertificates C)

def coded : Calculus where
  name := C.name ++ " (serialized)"
  Proof := Nat
  Formula := Nat
  Judgment := Nat
  closed := id
  checks := R.check
  accepts := C.RawAccepted R.proof R.judgment

theorem codedExact : CheckerExact R.coded :=
  ⟨fun p j => (R.exactCheck p j).mp, fun p j => (R.exactCheck p j).mpr⟩

theorem check_iff (p j : Nat) :
    R.check p j = true ↔ ∃ q a, R.proof.encode q = p ∧ R.judgment.encode a = j ∧ C.accepts q a := by
  rw [R.exactCheck]
  constructor
  · rintro ⟨q,a,h,k,s⟩
    exact ⟨q,a,R.proof.canonical _ _ h,R.judgment.canonical _ _ k,s⟩
  · rintro ⟨q,a,rfl,rfl,s⟩
    exact ⟨q,a,R.proof.decodeEncode q,R.judgment.decodeEncode a,s⟩

theorem check_encoded (p : C.Proof) (j : C.Judgment) :
    R.check (R.proof.encode p) (R.judgment.encode j) = true ↔ C.accepts p j := by
  rw [R.exactCheck]
  simp [Calculus.RawAccepted, R.proof.decodeEncode, R.judgment.decodeEncode]

def encodeProof : SyntacticProofTranslation C R.coded R.judgment.encode where
  transform p _ := R.proof.encode p
  sound p j h := (R.codedExact.sound _ _) ((R.check_encoded p j).mpr h)

theorem reflectProof : SyntacticReflection C R.coded R.judgment.encode := by
  rintro j ⟨p,h⟩
  exact ⟨_,R.reifier.accepted j ⟨p,R.codedExact.complete p _ h⟩⟩

/-- Inverse on the exact acceptance domain. Every natural proof and
judgment code is allowed as input, including malformed pairs. -/
def decodeProof :
    CheckedCompiler (Nat × Nat) (fun _ => C.Proof × C.Judgment)
      (fun n => R.coded.accepts n.1 n.2)
      (fun n z => R.proof.encode z.1 = n.1 ∧ R.judgment.encode z.2 = n.2 ∧ C.accepts z.1 z.2) where
  compile n := if R.check n.1 n.2 then
    (R.proof.decode n.1).bind fun p => (R.judgment.decode n.2).map fun j => (p,j)
    else none
  exact n := by
    constructor
    · split
      · exact fun _ => R.codedExact.sound _ _ ‹_›
      · simp
    · intro h
      rw [ite_eq_left ((R.exactCheck _ _).mpr h)]
      obtain ⟨q,a,hp,hj,_⟩ := h
      rw [hp,hj]
      rfl
  sound n z h := by
    split at h
    · obtain ⟨q,a,hp,hj,hs⟩ := (R.exactCheck _ _).mp ‹_›
      rw [hp,hj] at h
      cases h
      exact ⟨R.proof.canonical _ _ hp,R.judgment.canonical _ _ hj,hs⟩
    · contradiction

end OrdinalAnalysis.RawCertificates
