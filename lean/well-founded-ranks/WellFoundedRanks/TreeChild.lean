import WellFoundedRanks.Tree

namespace Aperture.Tree

/-- Immediate child relation of an intrinsically well-founded branching tree. -/
def Child {A : Type} (t u : Tree A) : Prop :=
  match u with
  | .leaf => False
  | .node f => ∃ i, f i=t

theorem childAccessible {A : Type} (t : Tree A) : Acc Child t := by
  induction t with
  | leaf => exact Acc.intro _ (fun _ h=>False.elim h)
  | node f ih =>
    constructor
    rintro u ⟨i,rfl⟩
    exact ih i

theorem childWF (A : Type) : WellFounded (@Child A) :=
  ⟨childAccessible⟩

end Aperture.Tree
