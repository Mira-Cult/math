import Mathlib.Computability.Primrec.Basic

/-! Canonical encodings induced by an exact primitive-recursive numerical normalizer. -/
namespace Aperture.ComputabilityBridge
@[instance_reducible] def canonicalEncoding {α : Type} (code : α→Nat) (read : Nat→α)
    (roundtrip : ∀ x, read (code x)=x) : Encodable α where
  encode := code
  decode n := if code (read n)=n then some (read n) else none
  encodek x := by simp [roundtrip]

@[instance_reducible] def canonicalPrimcodable {α : Type} (code : α→Nat) (read : Nat→α)
    (rt : ∀ x, read (code x)=x) (norm : Nat→Nat) (h : Primrec norm)
    (hn : ∀ n, norm n=code (read n)) : Primcodable α where
  toEncodable := canonicalEncoding code read rt
  prim := by
    let _ := canonicalEncoding code read rt
    have hp : Primrec (fun n : Nat=>if norm n=n then n+1 else 0) :=
      Primrec.ite (Primrec.eq.comp h Primrec.id) Primrec.succ (Primrec.const 0)
    apply (Primrec.nat_iff.mp hp).of_eq
    intro n
    change (if norm n=n then n+1 else 0)=Encodable.encode (if code (read n)=n then some (read n) else none)
    rw [hn]
    split
    · rename_i e
      change n+1=code (read n)+1
      rw [e]
    · rfl

end Aperture.ComputabilityBridge
