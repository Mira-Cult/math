import ParameterFreeReadersCoding.ProofSafetyFoundations
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.PRSource
open Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
attribute [local simp] graphAt Formula.neg graphContext List.ofFn_succ recTemplateAt recTemplateSucc
theorem bindGraphFns_safe {n : Nat} (m : Nat) (ps : Fin m → PR n)
    (xs : List NTerm) (hxs : xs.length=n) (Γ : Sequent)
    (totals : ∀ i,∀ z : List NTerm,z.length=n → StandardProof B truth [total (ps i) z])
    (k : StandardProof B truth (graphContext (List.ofFn ps) xs Γ))
    (allow : Nat→Bool) (ht : ∀ i z h,(totals i z h).leastAllowed allow=true)
    (hk : k.leastAllowed allow=true) :
    (bindGraphFns m ps xs hxs Γ totals k).leastAllowed allow=true := by
  induction m generalizing xs Γ with
  | zero=>simp [bindGraphFns, *]
  | succ m ih=>
    simp [bindGraphFns, *]
    all_goals repeat' first | assumption | strip_proof_cast | apply_proof_safety | constructor | apply ih | simp [*]
attribute [simp] bindGraphFns_safe

derive_safety compTotal
attribute [simp] compTotal_safe

theorem prGraphTotal_safe (parity : GraphParity truth) {n : Nat} (p : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (allow : Nat→Bool) :
    (prGraphTotal (B:=B) parity p xs hxs).leastAllowed allow=true := by
  induction p generalizing xs with
  | zero=>simp only [prGraphTotal]; apply zeroTotal_safe
  | succ=>simp only [prGraphTotal]; apply succTotal_safe
  | proj=>simp only [prGraphTotal]; apply projTotal_safe
  | comp f args ihf iha=>simp only [prGraphTotal]; apply compTotal_safe <;> assumption
  | recN b s ihb ihs=>simp only [prGraphTotal]; apply recTotal_safe <;> assumption
attribute [simp] prGraphTotal_safe
#print axioms prGraphTotal_safe
end ParameterFreeReaders.Buchholz.ID.PRSource
