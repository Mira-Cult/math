import Std

import ArithmeticCalculus.Embedding

/-! Enumerability is used for a maximal diagram, not a proof search. -/
namespace Z3Source.Diagram

def cp (x y : Nat) := (x+y)*(x+y)+x

@[simp] theorem cp_eq {x y a b} : cp x y = cp a b ↔ x = a ∧ y = b := by
  constructor
  · intro h
    unfold cp at h
    have gap (i j : Nat) (e : i < j) : i*i + i < j*j := by
      have m := Nat.mul_le_mul (Nat.succ_le_of_lt e) (Nat.succ_le_of_lt e)
      simp only [Nat.succ_mul,Nat.mul_succ] at m
      omega
    rcases Nat.lt_trichotomy (x+y) (a+b) with l|p|r
    · have := gap _ _ l; omega
    · rw [p] at h; omega
    · have := gap _ _ r; omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem cp_left (x y : Nat) : x ≤ cp x y := by unfold cp; omega

@[simp] theorem sort_eq {s t : SortTy} : s.level = t.level ↔ s = t :=
  ⟨SortTy.level_injective,by rintro rfl; rfl⟩

def num : NumTm → Nat
  | .zero => cp 0 0
  | .var x => cp 1 x
  | .succ x => cp 2 (num x)
  | .add x y => cp 3 (cp (num x) (num y))
  | .mul x y => cp 4 (cp (num x) (num y))

theorem num_inj (x y : NumTm) (e : num x = num y) : x = y := by
  induction x generalizing y <;> cases y <;> simp_all [num] <;> grind

@[simp] theorem num_eq {x y : NumTm} : num x = num y ↔ x = y :=
  ⟨num_inj x y,by rintro rfl; rfl⟩

def tm : Tm → Nat
  | .num x => cp 0 (num x)
  | .setVar t i => cp (t.level+1) i

@[simp] theorem tm_eq {x y : Tm} : tm x = tm y ↔ x = y := by
  cases x <;> cases y <;> simp [tm]

def key : Fm → Nat
  | .bot => cp 0 0
  | .eq s x y => cp 1 (cp s.level (cp (tm x) (tm y)))
  | .mem s x y => cp 2 (cp s.level (cp (tm x) (tm y)))
  | .neg x => cp 3 (key x)
  | .and x y => cp 4 (cp (key x) (key y))
  | .or x y => cp 5 (cp (key x) (key y))
  | .imp x y => cp 6 (cp (key x) (key y))
  | .all s x => cp 7 (cp s.level (key x))
  | .ex s x => cp 8 (cp s.level (key x))

theorem key_inj (x y : Fm) (e : key x = key y) : x = y := by
  induction x generalizing y <;> cases y <;> simp_all [key] <;> grind

end Z3Source.Diagram

