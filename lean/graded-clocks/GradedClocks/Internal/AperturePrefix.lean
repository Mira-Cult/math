import GradedClocks.Internal.ApertureDescent
namespace Aperture.Descent
open Tree

abbrev Stream := Nat → Nat
def tail (g : Stream) : Stream := fun i => g (i+1)

def reads : Tree Nat → Stream → Nat
  | .leaf, _ => 0
  | .node k, g => reads (k (g 0)) (tail g) + 1

theorem determined (t u : Tree Nat) (same : ∀ g, reads t g = reads u g) : t = u := by
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => rfl
    | node => have := same (fun _ => 0); simp [reads] at this
  | node k ih =>
    cases u with
    | leaf => have := same (fun _ => 0); simp [reads] at this
    | node j =>
      congr 1
      funext i
      apply ih
      intro g
      let s : Stream := fun n => Nat.casesOn n i g
      exact Nat.succ.inj (same s)

def First (E : Order) (g : Stream) (m : Nat) :=
  (∀ i, i < m → E.lt (g (i+1)) (g i)) ∧ ¬ E.lt (g (m+1)) (g m)

theorem count (E : Order) {m : Nat} {g : Stream} (bad : First E g m) :
    reads (check E (g 0)) (tail g) = m+1 := by
  induction m generalizing g with
  | zero =>
    rw [checkEq,reads]
    simp [tail,bad.2,reads]
  | succ m ih =>
    have ok : E.lt (g 1) (g 0) := bad.1 0 (by omega)
    have rest : First E (tail g) m :=
      ⟨fun i hi => bad.1 (i+1) (by omega),bad.2⟩
    rw [checkEq,reads]
    change reads (if E.lt (g 1) (g 0) then check E (g 1) else .leaf) _ + 1 = _
    rw [ite_eq_left ok]
    exact congrArg Nat.succ (ih rest)

theorem firstTree (E : Order) (t : Tree Nat)
    (h : ∀ g, ∃ m, First E g m ∧ reads t g = m+2) : t = descent E := by
  apply determined
  intro g
  obtain ⟨m,b,e⟩ := h g
  exact e.trans (congrArg Nat.succ (count E b)).symm

#print axioms firstTree
end Aperture.Descent
