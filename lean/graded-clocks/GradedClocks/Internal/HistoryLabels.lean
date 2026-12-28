import GradedClocks.Internal.ApertureDescent
namespace Aperture.Bridge
open Tree Descent

def Labels (E : Order) (code : List Nat → Nat) : Tree Nat → List Nat → Prop
  | .leaf, _ => True
  | .node k, p => ∀ i, E.lt (code (i::p)) (code p) ∧ Labels E code (k i) (i::p)

theorem labelBound {E : Order} {code : List Nat → Nat} {t p} (h : Labels E code t p) :
    bounded E t (below E (code p)) := by
  induction t generalizing p with
  | leaf => trivial
  | node k ih => exact fun i => ⟨_,(h i).1,ih i (h i).2⟩

end Aperture.Bridge
