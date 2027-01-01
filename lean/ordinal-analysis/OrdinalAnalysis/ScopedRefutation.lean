import OrdinalAnalysis.Refutation
import OrdinalAnalysis.Scoped

/-! # Negative evidence at a fixed mathematical scope

The negative request carries precisely the same `Fixed s C` as the positive
request. The scoped API cannot confuse an unavailable instance with an
impossible one. Changing a base, measurement, presentation or admitted family
requires a new scope and a new proof.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.Scoped
open Adapters
universe u v w x
variable {P : Type u} {F : Type v} {M : Type w}

abbrev RefutedAt (s : Scope P F M) (key : AdapterKey) (C : Scope P F M → Sort x) :=
  Refutes (s.profile key) (Fixed s C)

/-- Install the independently proved refutation of the stipulated contract. -/
theorem installRefutation (s : Scope P F M) (key : AdapterKey)
    (C : Scope P F M → Sort x) (h : C s → False) : RefutedAt s key C :=
  Adapters.refute (s.profile key) (Fixed s C) (fun witness => h witness.value)

/-- Inference returns the mathematical refutation, not failure to find a
positive dictionary. -/
theorem readRefutation (s : Scope P F M) (key : AdapterKey)
    (C : Scope P F M → Sort x) [D : RefutedAt s key C] : C s → False :=
  fun witness => D.impossible ⟨rfl, witness⟩

theorem incompatible {s : Scope P F M} {key : AdapterKey}
    {C : Scope P F M → Sort x} (pos : At s key (Fixed s C))
    (neg : RefutedAt s key C) : False := neg.impossible pos.witness

/-- For a fixed scope, absence of all possible positive dictionaries is
equivalent to negative evidence. An instance search failure is not such a
proof of absence. -/
theorem refuted_iff {s : Scope P F M} {key : AdapterKey}
    {C : Scope P F M → Sort x} :
    RefutedAt s key C ↔ ¬ Nonempty (At s key (Fixed s C)) :=
  Adapters.Refutes.iff_not_provided (s.profile key) (Fixed s C)

end OrdinalAnalysis.Scoped
