import OrdinalAnalysis.Spec

set_option autoImplicit false

namespace OrdinalAnalysis.Registry

universe u

/-- Metadata only: a key names the claimed scope. The concrete dependent
entry retains its *actual* witness type, rather than a Boolean assertion. -/
structure Key where
  theory : String
  analysis : String

structure Entry (key : Key) (Witness : Type u) where
  evidence : Witness

def entry (key : Key) {Witness : Type u} (w : Witness) : Entry key Witness := ⟨w⟩

end OrdinalAnalysis.Registry
