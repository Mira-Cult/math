import ArithmeticCoding.Primitive

/-! Shared primitive-recursive signature and argument vectors. -/
namespace Aperture.PRA
open Bridge

def push {M : Type} {n : Nat} (x : M) (xs : Fin n → M) : Fin (n+1) → M :=
  Fin.cases x xs

end Aperture.PRA
