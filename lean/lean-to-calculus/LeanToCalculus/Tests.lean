import LeanToCalculus
set_option autoImplicit false
namespace LeanToCalculus.Tests

def toy : Calculus := ⟨Bool,fun b=>b=true,fun b=>b=true⟩
example : (ProofTransport.comp (ProofTransport.identity toy) (ProofTransport.identity toy)).judgment true=true := rfl

-- A non-numeric target checks that the core imposes no natural-number ABI.
inductive BoolKey
instance : Representation BoolKey Bool (Option Bool) where
  encode := some
  decode := id
  valid := fun c=>c.isSome=true
  encodeValid := fun _=>rfl
  roundtrip := fun _=>rfl
  decodeSound := by intro c b h; change c=some b at h; subst c; exact ⟨rfl,rfl⟩
  decodeComplete := by intro c h; cases c with | none=>simp at h | some b=>exact ⟨b,rfl⟩

end LeanToCalculus.Tests
