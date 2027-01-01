import OrdinalAnalysis.Adapters

/-! # Refuting a capability at a fixed profile

Negative evidence is as parameter-specific as positive evidence. A refusal, an
absent instance and a failed proof search are not refutations. The `Refutes`
dictionary contains a theorem excluding every inhabitant of the requested
contract, including contracts whose inhabitants carry executable data.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.Adapters
universe u v

/-- An explicit proof that no dictionary for this exact profile and contract
can exist. In particular, this is not negation-as-failure. -/
class Refutes {key : AdapterKey} {Target : Type u}
    (profile : Profile key Target) (Contract : Target → Sort v) : Prop where
  impossible : Contract profile.target → False

/-- Construct negative evidence without instance search. -/
theorem refute {key : AdapterKey} {Target : Type u}
    (profile : Profile key Target) (Contract : Target → Sort v)
    (h : Contract profile.target → False) : Refutes profile Contract := ⟨h⟩

/-- Explicit access to the proof; no alternate scope is consulted. -/
theorem refutation {key : AdapterKey} {Target : Type u}
    (profile : Profile key Target) (Contract : Target → Sort v)
    [D : Refutes profile Contract] : Contract profile.target → False := D.impossible

/-- A negative witness and a positive witness cannot coexist at the same
typed profile. The converse holds constructively, even for data contracts. -/
theorem Refutes.not_provided {key : AdapterKey} {Target : Type u}
    {profile : Profile key Target} {Contract : Target → Sort v}
    (D : Refutes profile Contract) : ¬ Nonempty (Provides profile Contract) :=
  fun ⟨P⟩ => D.impossible P.witness

theorem Refutes.of_not_provided {key : AdapterKey} {Target : Type u}
    {profile : Profile key Target} {Contract : Target → Sort v}
    (h : ¬ Nonempty (Provides profile Contract)) : Refutes profile Contract :=
  refute profile Contract (fun witness => h ⟨provide profile Contract witness⟩)

theorem Refutes.iff_not_provided {key : AdapterKey} {Target : Type u}
    (profile : Profile key Target) (Contract : Target → Sort v) :
    Refutes profile Contract ↔ ¬ Nonempty (Provides profile Contract) :=
  ⟨Refutes.not_provided, Refutes.of_not_provided⟩

/-- Reusable transfer of negative evidence along an independently proved
implication between two contracts at their specified profiles. No implication
is inferred merely from either profile's theory name. -/
theorem Refutes.pullback {key key' : AdapterKey} {Target : Type u} {Target' : Type v}
    {profile : Profile key Target} {profile' : Profile key' Target'}
    {Contract : Target → Sort _} {Contract' : Target' → Sort _}
    (D : Refutes profile' Contract')
    (map : Contract profile.target → Contract' profile'.target) : Refutes profile Contract :=
  refute profile Contract (fun witness => D.impossible (map witness))

end OrdinalAnalysis.Adapters
