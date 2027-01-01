import OrdinalAnalysis.RawCertificates
import OrdinalAnalysis.ReflectionGrowth

/-! Search terms · proof-code bit length | minimum witness cost | feasible spectra

An actual Boolean test for each width does not decide emptiness across
all widths. The minimum below is a host definition using choice. -/
set_option autoImplicit false
namespace OrdinalAnalysis.CertificateCost

variable {S A : Type} (valid : S → A → Prop) (charge : S → A → Nat)

private theorem attained (s : S) (h : ∃ a, valid s a) :
    ∃ m, (∃ a, valid s a ∧ charge s a = m) ∧ ∀ b, valid s b → m ≤ charge s b := by
  classical
  obtain ⟨a, ha⟩ := h
  generalize hn : charge s a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases smaller : ∃ b, valid s b ∧ charge s b < n
    · obtain ⟨b,hb,hb'⟩ := smaller
      exact ih _ hb' b hb rfl
    · exact ⟨n, ⟨a,ha,hn⟩, fun b hb => Nat.le_of_not_gt fun lt => smaller ⟨b,hb,lt⟩⟩

noncomputable def minimum (s : S) : Option Nat := by
  classical
  exact if h : ∃ a, valid s a then some (attained valid charge s h).choose else none

theorem least : Capability.Resource.LeastWitnessCost valid charge (minimum valid charge) where
  someExact s m := by
    unfold minimum
    split
    · rename_i h
      obtain ⟨⟨a,ha,ea⟩,lower⟩ := (attained valid charge s h).choose_spec
      constructor
      · intro e
        cases e
        exact ⟨⟨a,ha,ea⟩,lower⟩
      · rintro ⟨⟨b,hb,rfl⟩,low⟩
        exact congrArg some (Nat.le_antisymm (lower b hb) (ea ▸ low a ha))
    · rename_i h
      exact ⟨fun bad => (nomatch bad), fun ⟨⟨a,ha,_⟩,_⟩ => (h ⟨a,ha⟩).elim⟩
  noneExact s := by
    unfold minimum
    split <;> simp_all

/-- Ordinary binary width, with a one-bit representation of zero. -/
def bits (n : Nat) := n.log2 + 1

variable {C : Calculus} (R : RawCertificates C)

def accepted (j : C.Judgment) (p : C.Proof) : Prop := C.accepts p j
def typedCost (_ : C.Judgment) (p : C.Proof) := bits (R.proof.encode p)
def rawValid (j : C.Judgment) (n : Nat) := R.check n (R.judgment.encode j) = true

theorem spectrum : Capability.Resource.FeasibleCostEquivalence (accepted (C := C))
    (typedCost R) (rawValid R) (fun _ => bits) where
  exact j m := by
    constructor
    · rintro ⟨p,hp,eq⟩
      exact ⟨R.proof.encode p, (R.serialize (j := j) p hp).accepted, eq⟩
    · rintro ⟨n,hn,eq⟩
      let d : R.Input j := ⟨n,hn⟩
      exact ⟨_, R.reifier.accepted j d, (congrArg bits (R.encode_reify j d)).trans eq⟩

/-- Bounded exhaustive search over all codes of *exactly* m bits.
The concrete raw checker must reject malformed inputs. -/
def feasible (j : C.Judgment) (m : Nat) : Bool :=
  (List.range (2^m)).any fun n => bits n == m && R.check n (R.judgment.encode j)

theorem feasible_exact (j : C.Judgment) (m : Nat) :
    feasible R j m = true ↔ ∃ p, C.accepts p j ∧ typedCost R j p = m := by
  change _ ↔ ∃ p, accepted (C := C) j p ∧ typedCost R j p = m
  rw [(spectrum R).exact j m]
  simp only [feasible, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨n,_,e,h⟩
    exact ⟨n,h,e⟩
  · rintro ⟨n,h,rfl⟩
    exact ⟨n,Nat.lt_log2_self,rfl,h⟩

theorem agrees :
    minimum (accepted (C := C)) (typedCost R) = minimum (rawValid R) (fun _ => bits) :=
  (spectrum R).minimum_eq (least _ _) (least _ _)

end OrdinalAnalysis.CertificateCost

namespace OrdinalAnalysis.RawCertificates

/-- Run an exact typed checker behind canonical proof and judgment decoders. -/
def ofCodecs {C : Calculus} (E : Capability.Derivation.CheckerExact C)
    (P : Capability.Realization.ProofCodec C) (J : Capability.Realization.JudgmentCodec C) :
    RawCertificates C where
  proof := P
  judgment := J
  check n i :=
    match P.decode n, J.decode i with
    | some p, some j => C.checks p j
    | _, _ => false
  exactCheck n i := by
    cases hp : P.decode n <;> cases hj : J.decode i <;>
      simp [Calculus.RawAccepted, hp, hj]
    exact ⟨E.sound _ _, E.complete _ _⟩
  recognizes := E.complete

end OrdinalAnalysis.RawCertificates
