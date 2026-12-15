module

public import Mathlib.Data.Fintype.Card

/-! Left-to-right transformation products and rank on a finite state set. -/

@[expose] public section

namespace UnaryDyn

abbrev Tr (Q : Type) := Q → Q

variable {Q : Type}

def thenT (f g : Tr Q) : Tr Q := fun q => g (f q)

@[simp] theorem thenT_apply (f g : Tr Q) (q : Q) : thenT f g q = g (f q) := rfl

@[simp] theorem thenT_id (f : Tr Q) : thenT f id = f := rfl

@[simp] theorem id_thenT (f : Tr Q) : thenT id f = f := rfl

theorem thenT_assoc (f g h : Tr Q) :
    thenT (thenT f g) h = thenT f (thenT g h) := rfl

/-- Product in reading order, with the empty product acting trivially. -/
def run : List (Tr Q) → Tr Q
  | [] => id
  | f :: w => thenT f (run w)

@[simp] theorem run_nil : run ([] : List (Tr Q)) = id := rfl

@[simp] theorem run_cons (f : Tr Q) (w : List (Tr Q)) :
    run (f :: w) = thenT f (run w) := rfl

theorem run_append (vs ws : List (Tr Q)) :
    run (vs ++ ws) = thenT (run vs) (run ws) := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, run_cons, ih, run_cons, thenT_assoc]

theorem run_all_id (w : List (Tr Q)) (h : ∀ A ∈ w, A = id) : run w = id := by
  induction w with
  | nil => rfl
  | cons A w ih =>
    rw [run_cons, h A (by simp), id_thenT]
    exact ih (fun B hb => h B (List.mem_cons_of_mem _ hb))

variable [Fintype Q]

noncomputable section

open scoped Classical

def im (f : Tr Q) : Finset Q := Finset.univ.image f

def rk (f : Tr Q) : ℕ := (im f).card

@[simp] theorem rk_id : rk (id : Tr Q) = Fintype.card Q := by
  simp [rk, im]

theorem rk_le (f : Tr Q) : rk f ≤ Fintype.card Q :=
  Finset.card_image_le

theorem rk_pos [Nonempty Q] (f : Tr Q) : 0 < rk f :=
  Finset.card_pos.mpr (Finset.univ_nonempty.image f)

theorem im_mem (f : Tr Q) (q : Q) : f q ∈ im f :=
  Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩

theorem im_thenT (f g : Tr Q) : im (thenT f g) = (im f).image g :=
  Finset.image_image.symm

theorem im_thenT_subset (f g : Tr Q) : im (thenT f g) ⊆ im g := by
  rw [im_thenT]
  exact Finset.image_mono g (Finset.subset_univ _)

theorem rk_thenT_le_left (f g : Tr Q) : rk (thenT f g) ≤ rk f := by
  rw [rk, im_thenT]
  exact Finset.card_image_le

theorem rk_thenT_le_right (f g : Tr Q) : rk (thenT f g) ≤ rk g :=
  Finset.card_le_card (im_thenT_subset f g)

theorem im_thenT_eq {f g : Tr Q} (h : rk g ≤ rk (thenT f g)) :
    im (thenT f g) = im g :=
  Finset.eq_of_subset_of_card_le (im_thenT_subset f g) h

theorem im_congr_thenT {f g : Tr Q} (h : im f = im g) (t : Tr Q) :
    im (thenT f t) = im (thenT g t) := by rw [im_thenT, im_thenT, h]

theorem rk_congr_thenT {f g : Tr Q} (h : im f = im g) (t : Tr Q) :
    rk (thenT f t) = rk (thenT g t) :=
  congrArg Finset.card (im_congr_thenT h t)

/-- Finite lookup of a preimage in the prescribed image set. -/
def undo (head tail z : Tr Q) : Tr Q := fun q =>
  if h : ∃ a ∈ im tail, z a = head q then h.choose else q

/-- When the extension preserves rank, inversion on the image suffices. -/
theorem undo_eq {u tail z : Tr Q} (hi : im tail = im u)
    (hr : rk (thenT u z) = rk u) : undo (thenT u z) tail z = u := by
  rw [rk, im_thenT, rk] at hr
  have inj := Finset.card_image_iff.mp hr
  funext q
  have h : ∃ a ∈ im tail, z a = thenT u z q :=
    ⟨u q, by rw [hi]; exact im_mem _ _, rfl⟩
  rw [undo, dite_eq_left h]
  exact inj (show h.choose ∈ im u from hi ▸ h.choose_spec.1) (im_mem u q) h.choose_spec.2

end

end UnaryDyn
