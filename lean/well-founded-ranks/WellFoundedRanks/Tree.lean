import Std
namespace Aperture

/-! Compare well-founded ranks without choosing ordinal notations.
For each child on the left a child of at least its rank must exist on
the right. This puts successor *inside* the supremum. -/
inductive Tree (A : Type) where
  | leaf
  | node (f : A → Tree A)

namespace Tree
variable {A B C : Type}

def Below : Tree A → Tree B → Prop
  | .leaf, _ => True
  | .node _, .leaf => False
  | .node f, .node g => ∀ a, ∃ b, Below (f a) (g b)

infix:50 " ≼ " => Below

theorem refl (t : Tree A) : t ≼ t := by
  induction t with
  | leaf => trivial
  | node f ih => exact fun a => ⟨a,ih a⟩

theorem trans {t : Tree A} {u : Tree B} {v : Tree C} (h : t ≼ u) (k : u ≼ v) : t ≼ v := by
  induction t generalizing u v with
  | leaf => trivial
  | node f ih =>
    cases u with
    | leaf => exact False.elim h
    | node g =>
      cases v with
      | leaf => exact False.elim k
      | node j =>
        intro a
        obtain ⟨b,hb⟩ := h a
        obtain ⟨c,hc⟩ := k b
        exact ⟨c,ih a hb hc⟩

theorem child (f : A → Tree A) (a : A) : f a ≼ node f := by
  suffices ∀ t : Tree A, ∀ (g : A → Tree A) (i : A), g i = t → t ≼ node g from
    this _ f a rfl
  intro t
  induction t with
  | leaf => intros; trivial
  | node k ih =>
    intro g i e j
    exact ⟨i, by rw [e]; exact ih j k j rfl⟩

theorem strict (f : A → Tree A) (a : A) : ¬ (node f ≼ f a) := by
  suffices ∀ t : Tree A, ∀ (g : A → Tree A) (i : A), g i = t → ¬ (node g ≼ t) from
    this _ f a rfl
  intro t
  induction t with
  | leaf => intros _ _ _ h; exact h
  | node k ih =>
    intro g i e h
    obtain ⟨j,hj⟩ := h i
    rw [e] at hj
    exact ih j k j rfl hj

def join (t u : Tree Nat) : Tree Nat := .node fun i => if i = 0 then t else u

theorem joinLeft (t u : Tree Nat) : t ≼ join t u ∧ ¬ (join t u ≼ t) :=
  ⟨child (fun i : Nat => if i = 0 then t else u) 0,
   strict (fun i : Nat => if i = 0 then t else u) 0⟩

theorem joinRight (t u : Tree Nat) : u ≼ join t u :=
  child (fun i : Nat => if i = 0 then t else u) 1
end Tree
end Aperture
