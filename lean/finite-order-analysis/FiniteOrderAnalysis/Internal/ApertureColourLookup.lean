import FiniteOrderAnalysis.Internal.ApertureColourMachine

/-! The successor and base cases of lookup on arbitrary diagram indices. -/
namespace Aperture.Names.Mixed.Numerics.SharedColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

def bump (p m : Q B) :=
  encode (S (first m)) (encode (first (second m)) (push p (second (second m))))

theorem s_lt_s {x y : Q B} : S x < S y ↔ x < y := ⟨s_cancel,s_mono⟩

theorem le_not_lt {x y : Q B} : ¬x < y ↔ y ≤ x := by
  exact ⟨fun p => (dichotomy y x).resolve_right p,not_lt⟩

theorem sub_step {x y : Q B} (h : y≤x) : S x-y=S (x-y) := by
  obtain ⟨v,rfl⟩ := h
  rw [←add_s,plus_sub,plus_sub]

theorem sub_rec {x y : Q B} (h : y≤x) : x=(x-y)+y := by
  obtain ⟨v,rfl⟩ := h
  rw [plus_sub,add_comm]

def more (x : Q B) := if x=0 then 0 else S x

@[simp] theorem more_zero : more (0 : Q B)=0 := by simp [more]
@[simp] theorem more_s (x : Q B) : more (S x)=S (S x) := by simp [more]

theorem bump_step (p r c m i : Q B) :
    getCode r c (bump p m) (S i) = more (getCode r c m i) := by
  simp only [getCode,bump,first_pair,second_pair,item_push,ifZero,ifEq,ifLt,sum,diff,
    num_zero,s_add,s_lt_s]
  by_cases h : i < first m
  · rw [ite_eq_left h,ite_eq_left h]
    split <;> simp [*,apply_ite more]
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases u : r=0
    · rw [ite_eq_left u,ite_eq_left u,more_s]
    · rw [ite_eq_right u,ite_eq_right u]
      by_cases v : i < first m + first (second m)
      · erw [ite_eq_left v,ite_eq_left v,more_zero]
      · erw [ite_eq_right v,ite_eq_right v,more_s,
          sub_step (le_trans (plusLeft _ _) (le_not_lt.mp v))]

theorem bump_zero (p r c m : Q B) :
    getCode r c (bump p m) 0 =
      if p=0 then S 0 else if p=S c then S 0 else 0 := by
  simp only [getCode,bump,first_pair,second_pair,item_zero,head_push,ifZero,ifEq,ifLt,num_zero,
    ite_eq_left (lt_s (zero_le _))]

theorem from_more {z j : Q B} (h : more z=S j) : ∃ t, j=S t ∧ z=S t := by
  rcases split z with rfl|⟨v,rfl⟩
  · rw [more_zero] at h; exact (S_ne_zero _ h.symm).elim
  · rw [more_s,S_inj] at h; exact ⟨v,h.symm,rfl⟩

end
end Aperture.Names.Mixed.Numerics.SharedColours.Machine
