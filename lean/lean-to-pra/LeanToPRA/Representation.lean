import LeanToCalculus.Representation
import LeanToPRA.Backend

/-! Numeric specialization of the generic coherent representation class.
The guard is an actual PR syntax tree with its exact acceptance law.
Host operation correspondence and object theorem evidence are distinct. -/
set_option autoImplicit false
namespace LeanToPRA
open Aperture.Bridge Aperture.Code

class PRARepresentation (Key : Type) (Source : Type) extends
    LeanToCalculus.Representation Key Source Nat where
  guardPR : PR 1
  guardExact : ∀ c,unary guardPR c=1 ↔ toRepresentation.valid c

def toPRA {Key Source : Type} [r : PRARepresentation Key Source] :
    Source → Nat := r.toRepresentation.encode

def fromPRA {Key Source : Type} [r : PRARepresentation Key Source] :
    Nat → Option Source := r.toRepresentation.decode

/-- A concrete operation on two represented arguments, producing a
numerical result with an exact standard graph law. For arbitrary-model
proof-code transport use a separate Compiled theorem. -/
structure BinaryPRAOperation {K L : Type} {A B : Type}
    (ra : PRARepresentation K A) (rb : PRARepresentation L B)
    (f : A → B → Nat) where
  code : PR 2
  exact : ∀ a b, test code (ra.toRepresentation.encode a)
    (rb.toRepresentation.encode b)=f a b

inductive NaturalKey
instance naturalRepresentation : PRARepresentation NaturalKey Nat where
  encode := id
  decode := some
  valid := fun _=>True
  encodeValid := fun _=>True.intro
  roundtrip := fun _=>rfl
  decodeSound := fun _ _ h=>⟨True.intro,(Option.some.inj h).symm⟩
  decodeComplete := fun c _=>⟨c,rfl⟩
  guardPR := constant 1
  guardExact := by intro c;change 1=1 ↔ True; simp

end LeanToPRA
