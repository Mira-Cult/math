import FiniteOrderAnalysis.Internal.ApertureDiagramAddition

/-! The internal order and the interpretation of truncated
subtraction, defined using diagram witnesses rather than Nat order. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

instance : LE (Q B) := ⟨fun x y => ∃ z, x+z=y⟩
instance : LT (Q B) := ⟨fun x y => S x ≤ y⟩

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
  {x y z : Q B}

theorem seenLe (u : Term a f) (v : Term a g) :
    Form B.table a (fun y => f y ≤ g y) := by
  exact someQ (F := fun y z => f y + z = g y)
    (same (Term.add u.old (Term.here B _)) v.old)

theorem seenLt (u : Term a f) (v : Term a g) :
    Form B.table a (fun y => f y < g y) :=
  seenLe u.next v

theorem le_refl (x : Q B) : x ≤ x := ⟨0,add_zero _⟩
theorem le_s (x : Q B) : x ≤ S x := ⟨S 0,by simp⟩
theorem zero_le (x : Q B) : 0 ≤ x := ⟨x,zero_add _⟩

theorem le_trans (p : x ≤ y) (q : y ≤ z) : x ≤ z := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a+b,(add_assoc _ _ _).symm⟩

theorem plusRight (x y : Q B) : x ≤ x+y := ⟨y,rfl⟩
theorem plusLeft (x y : Q B) : y ≤ x+y := ⟨x,add_comm y x⟩

theorem s_mono (p : x ≤ y) : S x ≤ S y := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨a,s_add _ _⟩

theorem s_cancel (p : S x ≤ S y) : x ≤ y := by
  obtain ⟨a,h⟩ := p
  rw [s_add] at h
  exact ⟨a,S_inj.mp h⟩

theorem no_lt_zero (x : Q B) : ¬ x < 0 := by
  rintro ⟨a,e⟩
  rw [s_add] at e
  exact S_ne_zero _ e

theorem irreflexive (x : Q B) : ¬ x < x := by
  rintro ⟨a,e⟩
  rw [s_add,←add_s] at e
  exact S_ne_zero a (cancel_add (e.trans (add_zero _).symm))

theorem lt_le (p : x < y) : x ≤ y := le_trans (le_s _) p
theorem lt_ne (p : x < y) : x ≠ y := by
  rintro rfl; exact irreflexive _ p

theorem trichotomy (x y : Q B) : x < y ∨ x = y ∨ y < x := by
  refine inductionQ (P := fun i => i < y ∨ i = y ∨ y < i) ?_ ?_ ?_ x
  · apply Form.disj
    · apply seenLt <;> num_expr
    · apply Form.disj
      · num_expr
      · apply seenLt <;> num_expr
  · rcases split y with rfl|⟨i,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (s_mono (zero_le i))
  · intro i h
    rcases h with ⟨a,e⟩|rfl|v
    · rcases split a with rfl|⟨z,rfl⟩
      · rw [add_zero] at e
        exact Or.inr (Or.inl e)
      · rw [add_s,←s_add] at e
        exact Or.inl ⟨_,e⟩
    · exact Or.inr (Or.inr (le_refl _))
    · exact Or.inr (Or.inr (le_trans v (le_s _)))

theorem dichotomy (x y : Q B) : x ≤ y ∨ y < x := by
  rcases trichotomy x y with e|rfl|e
  · exact Or.inl (lt_le e)
  · exact Or.inl (le_refl _)
  · exact Or.inr e

theorem not_lt (h : x ≤ y) : ¬y < x :=
  fun v => irreflexive y (le_trans v h)

theorem lt_of_le (h : x ≤ y) (e : x ≠ y) : x < y := by
  rcases trichotomy x y with p|p|p
  · exact p
  · exact (e p).elim
  · exact (not_lt h p).elim

@[simp] theorem sub_zero (x : Q B) : x-0=x := by
  change two Code.minus 0 x = x
  rw [two,Code.minus,evBase,evProj]; rfl

@[simp] theorem pred_zero : one Code.pred (0 : Q B) = 0 := by
  rw [one,Code.pred,evBase,evZero]

@[simp] theorem pred_next (x : Q B) : one Code.pred (S x) = x := by
  rw [one,Code.pred,evStep,evProj]; rfl

theorem sub_s (x y : Q B) : x-S y = one Code.pred (x-y) := by
  change two Code.minus (S y) x = _
  rw [two,Code.minus,evStep,evOne,evProj]; rfl

theorem sub_add (x y : Q B) : (x+y)-y=x := by
  refine inductionQ (P := fun i => ∀ z, (z+i)-i=z) ?_ ?_ ?_ y x
  · apply allQ; num_expr
  · intro z; simp
  · intro i h z; rw [sub_s,add_s,←s_add,h,pred_next]

theorem plus_sub (x y : Q B) : (x+y)-x=y := by
  rw [add_comm,sub_add]

theorem sub_zero_left (x : Q B) : 0-x=0 := by
  refine inductionQ (P := fun i => 0-i=0) ?_ (sub_zero _) ?_ x
  · num_expr
  · intro i h; rw [sub_s,h,pred_zero]

theorem sub_twice (x y z : Q B) : x-(y+z)=x-y-z := by
  refine inductionQ (P := fun i => x-(y+i)=x-y-i) ?_ ?_ ?_ z
  · num_expr
  · simp
  · intro i h; rw [add_s,sub_s,sub_s,h]

theorem sub_is_zero : x-y=0 ↔ x ≤ y := by
  constructor
  · intro h
    rcases dichotomy x y with e|⟨a,rfl⟩
    · exact e
    · rw [s_add,←add_s,plus_sub] at h
      exact (S_ne_zero _ h).elim
  · rintro ⟨a,rfl⟩
    rw [sub_twice,show x-x=0 by simpa using plus_sub x 0,sub_zero_left]

end
end Aperture.Names.Mixed.Numerics

