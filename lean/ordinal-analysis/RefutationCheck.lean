import OrdinalAnalysis
import OrdinalAnalysis.ScopedRefutation

set_option autoImplicit false
open OrdinalAnalysis OrdinalAnalysis.Adapters OrdinalAnalysis.Scoped

namespace RefutationCheck
/-- A single contract on two profiles: the positive-natural ranks omit zero,
whereas the unrestricted natural ranks do not. This is a unit test, not a
new theory-analysis profile or a matrix checkmark. -/
def key : AdapterKey := ⟨"test", "exact natural rank selection", none⟩
def selection (positive : Bool) : Type :=
  Capability.Calibration.ExactRankSelector (fun _ : Nat → Nat => True)
    id (fun p => if positive then p+1 else p) Eq

def site (positive : Bool) : Scope Bool Type Unmeasured :=
  ⟨.benchmark, positive, Nat, .unmeasured, .host, none⟩
abbrev contract (s : Scope Bool Type Unmeasured) := selection s.presentation

local instance yes : At (site false) key (Fixed (site false) contract) :=
  install _ _ _ ⟨id, trivial, fun _ => rfl⟩

local instance no : RefutedAt (site true) key contract :=
  installRefutation _ _ _ (Capability.Calibration.noExactRankSelectorOfMissingName
    (Realizes := fun _ : Nat → Nat => True)
    (nameRank := id) (programRank := fun p => if true then p+1 else p)
    (equivalent := Eq) 0 (by intro p h; simp at h))

example : (contract (site false)) := read (site false) key contract
example : contract (site true) → False := readRefutation (site true) key contract
example : ¬ Nonempty (At (site true) key (Fixed (site true) contract)) :=
  refuted_iff.mp (inferInstance : RefutedAt (site true) key contract)
example : ∀ n : Nat, ∃ p : Nat, n ≤ p+1 := fun n => ⟨n, Nat.le_succ n⟩

#print axioms OrdinalAnalysis.Adapters.Refutes.iff_not_provided
#print axioms OrdinalAnalysis.Adapters.Refutes.pullback
#print axioms OrdinalAnalysis.Scoped.refuted_iff
#print axioms OrdinalAnalysis.Capability.Calibration.noExactRankSelectorOfMissingName
#print axioms OrdinalAnalysis.Capability.Resource.noTraceCostUpperOfUnbounded
#print axioms OrdinalAnalysis.Capability.Resource.noSharpTraceCostOfUnbounded
#print axioms OrdinalAnalysis.Capability.Resource.noTraceCostAttainedOfMissingValue
#print axioms no
end RefutationCheck
