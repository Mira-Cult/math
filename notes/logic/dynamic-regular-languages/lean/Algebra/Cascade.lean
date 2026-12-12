module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Order.Basic

/-!
The ordered pair construction in BTVZ26, §5.1, equation (1).
A prefix group product acts on the current letter's monoid component.
Tags are inert during multiplication and identify what is erased.
-/

@[expose] public section

namespace UnaryDyn

/-- Semidirect product of a monoid by a group. -/
structure Cascade (M G : Type) where
  fst : M
  snd : G

variable {M G α : Type}

theorem Cascade.ext {x y : Cascade M G} (h : x.fst = y.fst) (e : x.snd = y.snd) :
    x = y := by
  cases x
  cases y
  exact congrArg₂ Cascade.mk h e

/-- Compare monoid components only within a single group fibre. -/
instance [PartialOrder M] : PartialOrder (Cascade M G) where
  le x y := x.fst ≤ y.fst ∧ x.snd = y.snd
  le_refl x := ⟨le_refl _, rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Cascade.ext (le_antisymm h.1 k.1) h.2

theorem cascade_le_iff [PartialOrder M] (x y : Cascade M G) :
    x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd = y.snd := Iff.rfl

variable [Group G]

/-- Group product of a tagged word, ignoring the tags. -/
def groupVal (f : α → Cascade M G) (w : List (ℕ × α)) : G :=
  (w.map (fun p => (f p.2).snd)).prod

@[simp] theorem groupVal_nil (f : α → Cascade M G) : groupVal f [] = 1 := rfl

theorem groupVal_cons (f : α → Cascade M G) (p : ℕ × α) (w : List (ℕ × α)) :
    groupVal f (p :: w) = (f p.2).snd * groupVal f w := rfl

theorem groupVal_append (f : α → Cascade M G) (u v : List (ℕ × α)) :
    groupVal f (u ++ v) = groupVal f u * groupVal f v := by
  induction u with
  | nil => simp
  | cons p u ih => rw [List.cons_append, groupVal_cons, groupVal_cons, ih, mul_assoc]

theorem groupVal_replicate (f : α → Cascade M G) (n j : ℕ) (a : α) :
    groupVal f (List.replicate n (j, a)) = (f a).snd ^ n := by
  rw [groupVal, List.map_replicate, List.prod_replicate]

variable [Monoid M] [MulDistribMulAction G M]

instance : Monoid (Cascade M G) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.fst * (x.snd • y.fst), x.snd * y.snd⟩
  mul_assoc x y z := by
    apply Cascade.ext
    · change (x.fst * (x.snd • y.fst)) * ((x.snd * y.snd) • z.fst) =
        x.fst * (x.snd • (y.fst * (y.snd • z.fst)))
      rw [mul_assoc, mul_smul, smul_mul']
    · exact mul_assoc x.snd y.snd z.snd
  one_mul x := by
    apply Cascade.ext
    · change 1 * ((1 : G) • x.fst) = x.fst
      rw [one_smul, one_mul]
    · exact one_mul _
  mul_one x := by
    apply Cascade.ext
    · change x.fst * (x.snd • (1 : M)) = x.fst
      rw [smul_one, mul_one]
    · exact mul_one _

@[simp] theorem cascade_one_fst : (1 : Cascade M G).fst = 1 := rfl
@[simp] theorem cascade_one_snd : (1 : Cascade M G).snd = 1 := rfl

@[simp] theorem cascade_mul_fst (x y : Cascade M G) :
    (x * y).fst = x.fst * (x.snd • y.fst) := rfl

@[simp] theorem cascade_mul_snd (x y : Cascade M G) :
    (x * y).snd = x.snd * y.snd := rfl

/-- Act on each monoid component by the product strictly before it,
beginning with a specified group element. -/
def annotate (f : α → Cascade M G) (g : G) : List (ℕ × α) → List (ℕ × M)
  | [] => []
  | p :: w => (p.1, g • (f p.2).fst) :: annotate f (g * (f p.2).snd) w

theorem annotate_tags (f : α → Cascade M G) (g : G) (w : List (ℕ × α)) :
    (annotate f g w).map Prod.fst = w.map Prod.fst := by
  induction w generalizing g with
  | nil => rfl
  | cons p w ih => rw [annotate, List.map_cons, List.map_cons, ih]

theorem annotate_append (f : α → Cascade M G) (g : G) (u v : List (ℕ × α)) :
    annotate f g (u ++ v) = annotate f g u ++ annotate f (g * groupVal f u) v := by
  induction u generalizing g with
  | nil => simp [annotate]
  | cons p u ih =>
    simp only [List.cons_append, annotate, ih, groupVal_cons, mul_assoc]

theorem cascade_prod_from (f : α → Cascade M G) (s : Cascade M G) (w : List (ℕ × α)) :
    s * ((w.map Prod.snd).map f).prod =
      ⟨s.fst * ((annotate f s.snd w).map Prod.snd).prod, s.snd * groupVal f w⟩ := by
  induction w generalizing s with
  | nil => simp [annotate]
  | cons p w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← mul_assoc, ih,
        cascade_mul_fst, cascade_mul_snd, groupVal_cons, annotate, List.map_cons,
        List.prod_cons, mul_assoc, mul_assoc]

theorem cascade_prod (f : α → Cascade M G) (w : List (ℕ × α)) :
    ((w.map Prod.snd).map f).prod =
      ⟨((annotate f 1 w).map Prod.snd).prod, groupVal f w⟩ := by
  simpa only [one_mul, cascade_one_fst, cascade_one_snd] using cascade_prod_from f 1 w

private theorem keep_annotate (f : α → Cascade M G) (g : G) (w : List (ℕ × α))
    (keep : ℕ → Bool) {b : Bool} (h : ∀ p ∈ w, keep p.1 = b) :
    ∀ p ∈ annotate f g w, keep p.1 = b := by
  intro p hp
  have hm : p.1 ∈ (annotate f g w).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [annotate_tags] at hm
  obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
  rw [← e, h q hq]

private theorem keep_outer (u v t : List (ℕ × α)) (keep : ℕ → Bool)
    (hu : ∀ p ∈ u, keep p.1 = true)
    (hv : ∀ p ∈ v, keep p.1 = false)
    (ht : ∀ p ∈ t, keep p.1 = true) :
    (u ++ v ++ t).filter (fun p => keep p.1) = u ++ t := by
  have hv' : v.filter (fun p => keep p.1) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [hv p hp])
  rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr hu,
      hv', List.filter_eq_self.mpr ht, List.append_nil]

/-- Deleting a consecutive block of group value one preserves both the
total group value and every annotation outside the block. -/
theorem cascade_delete (f : α → Cascade M G) (w u v t : List (ℕ × α)) (keep : ℕ → Bool)
    (hw : w = u ++ v ++ t)
    (hu : ∀ p ∈ u, keep p.1 = true)
    (hv : ∀ p ∈ v, keep p.1 = false)
    (ht : ∀ p ∈ t, keep p.1 = true)
    (hg : groupVal f v = 1) :
    groupVal f (w.filter (fun p => keep p.1)) = groupVal f w ∧
      annotate f 1 (w.filter (fun p => keep p.1)) =
        (annotate f 1 w).filter (fun p => keep p.1) := by
  rw [hw, keep_outer u v t keep hu hv ht]
  constructor
  · rw [groupVal_append, groupVal_append, groupVal_append, hg, mul_one]
  · rw [annotate_append, annotate_append, annotate_append f 1 u v,
      groupVal_append, hg, mul_one]
    exact (keep_outer _ _ _ keep (keep_annotate f _ u keep hu)
      (keep_annotate f _ v keep hv) (keep_annotate f _ t keep ht)).symm

end UnaryDyn
