/-! Target-neutral coherent representation dictionaries. The key distinguishes
alternative encodings; the target may be a typed sort rather than Nat. -/
set_option autoImplicit false
universe u v
namespace LeanToCalculus
class Representation (Key : Type) (Source : Type u) (Code : Type v) where
  encode : Source → Code
  decode : Code → Option Source
  valid : Code → Prop
  encodeValid : ∀ x, valid (encode x)
  roundtrip : ∀ x, decode (encode x) = some x
  decodeSound : ∀ c x, decode c = some x → valid c ∧ encode x = c
  decodeComplete : ∀ c, valid c → ∃ x, decode c = some x

/-- An operation's actual code implementation and host commuting law.
A backend must separately certify its target-language definability and
deductions: this host law does not itself discharge such obligations. -/
structure Operation {K L : Type} {A B : Type u} {C D : Type v}
    (input : Representation K A C) (output : Representation L B D)
    (f : A → B) where
  code : C → D
  commutes : ∀ a, code (input.encode a) = output.encode (f a)
end LeanToCalculus

namespace LeanToCalculus
/-- A target calculus is a judgment type with a literal derivability
predicate and an independently interpreted meaning. -/
structure Calculus where
  Judgment : Type
  derives : Judgment → Prop
  meaning : Judgment → Prop

/-- A checked uptranslation is more than a strength comparison. Its
judgment map has both proof transport and meaning preservation. -/
structure ProofTransport (A B : Calculus) where
  judgment : A.Judgment → B.Judgment
  sound : ∀ j,A.derives j → B.derives (judgment j)
  exactMeaning : ∀ j,A.meaning j ↔ B.meaning (judgment j)

def ProofTransport.identity (A : Calculus) : ProofTransport A A :=
  ⟨id,fun _ h=>h,fun _=>Iff.rfl⟩

def ProofTransport.comp {A B C : Calculus} (f : ProofTransport A B)
    (g : ProofTransport B C) : ProofTransport A C :=
  ⟨g.judgment ∘ f.judgment,fun j h=>g.sound _ (f.sound j h),
    fun j=>(f.exactMeaning j).trans (g.exactMeaning _)⟩
end LeanToCalculus
