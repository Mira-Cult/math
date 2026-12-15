import AperturePortTypes

/-! Truncation of any accepted binary order.  Points outside a supplied
strict cut are retained as an initial segment in the ordinary numerical
order. No internal proof of transitivity, linearity or decision is used. -/
namespace Aperture.PositivePort.Restrict
open Bridge Code Descent Tree Segment
variable {k : Nat} (i : Levels.Present k) (x : Nat)

def flag : PR 1 := Code.two i.code (.proj 0) (Code.constant x)
def program : PR 2 := port (pad i.code) (flag i x) (.proj 0) .zero

theorem accepted (g : 2 ≤ k) : BinaryChecked k (program i x) :=
  recode g (pad i.code) (flag i x) (.proj 0) .zero
    (padChecked g i.code ⟨i.proof,i.checked⟩)

theorem eval (b a : Nat) :
    test (program i x) b a =
      if test i.code a x = 0 then
        if test i.code b x = 0 then (if b < a then 1 else 0) else 0
      else
        if test i.code b x = 0 then 1 else
          if test i.code b a = 1 then 1 else 0 := by
  simp only [test,program,port,runChoose,runEq,runLt,runOne,runInc,evInvoke,
    evZero,evProj,flag,unary,runTwo,runConstant,eval3,pad]
  rfl

theorem bits (b a : Nat) :
    test (program i x) b a = 0 ∨ test (program i x) b a = 1 := by
  rw [eval]
  repeat' first | split | exact Or.inl rfl | exact Or.inr rfl

def Step (b a : Nat) :=
  (¬ (Levels.order i).lt b x ∧ ¬ (Levels.order i).lt a x ∧ b < a) ∨
  (¬ (Levels.order i).lt b x ∧ (Levels.order i).lt a x) ∨
  ((Levels.order i).lt b x ∧ (Levels.order i).lt a x ∧ (Levels.order i).lt b a)

theorem edge (b a : Nat) : test (program i x) b a = 1 ↔ Step i x b a := by
  rw [eval,Step,Levels.represents i a x,Levels.represents i b x]
  by_cases h : (Levels.order i).lt a x <;> by_cases g : (Levels.order i).lt b x
  · simp only [h,g,not_true_eq_false,false_and,false_or,true_and,ite_true]
    change _ ↔ test i.code b a = 1
    simp
  · simp [h,g]
  · simp [h,g]
  · simp [h,g]

theorem irrefl (b : Nat) : test (program i x) b b ≠ 1 := by
  rw [Ne,edge]
  simp [Step,(Levels.order i).irrefl]

theorem trans {a b c}
    (r : test (program i x) a b = 1) (s : test (program i x) b c = 1) :
    test (program i x) a c = 1 := by
  rw [edge] at r s ⊢
  rcases r with ⟨u,v,e⟩|⟨u,v⟩|⟨u,v,e⟩ <;>
    rcases s with ⟨w,z,h⟩|⟨w,z⟩|⟨w,z,h⟩ <;> try contradiction
  · exact Or.inl ⟨u,z,Nat.lt_trans e h⟩
  · exact Or.inr (Or.inl ⟨u,z⟩)
  · exact Or.inr (Or.inl ⟨u,z⟩)
  · exact Or.inr (Or.inr ⟨u,z,(Levels.order i).trans e h⟩)

theorem linear (a b : Nat) : a = b ∨ test (program i x) a b = 1 ∨ test (program i x) b a = 1 := by
  rw [edge,edge]
  by_cases u : (Levels.order i).lt a x <;> by_cases v : (Levels.order i).lt b x
  · rcases (Levels.order i).total a b with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u,v,e⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v,u,e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v,u⟩)))
  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨u,v⟩)))
  · rcases Nat.lt_trichotomy a b with e|e|e
    · exact Or.inr (Or.inl (Or.inl ⟨u,v,e⟩))
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl ⟨v,u,e⟩))

noncomputable def input (g : 2 ≤ k) : Levels.Present k where
  toInput := ⟨program i x,Classical.choose (accepted i x g),Classical.choose_spec (accepted i x g)⟩
  binary := bits i x
  irreflexive := irrefl i x
  transitive := trans i x
  linear := linear i x

end Aperture.PositivePort.Restrict
