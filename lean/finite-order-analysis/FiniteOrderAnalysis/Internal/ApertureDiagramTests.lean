import FiniteOrderAnalysis.Internal.ApertureDiagramSubtraction

/-! Internal evaluation of the actual PR conditional programs. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

theorem le_antisymm {x y : Q B} (p : x ≤ y) (q : y ≤ x) : x=y := by
  rcases trichotomy x y with e|e|e
  · exact (not_lt q e).elim
  · exact e
  · exact (not_lt p e).elim

theorem not_le {x y : Q B} : ¬x ≤ y ↔ y < x := by
  refine ⟨fun h => ?_,fun h e => not_lt e h⟩
  exact (dichotomy x y).resolve_left h

theorem sum_zero {x y : Q B} : x+y=0 ↔ x=0 ∧ y=0 := by
  refine ⟨fun h => ?_,fun ⟨a,b⟩ => by rw [a,b,add_zero]⟩
  exact ⟨le_antisymm (h ▸ plusRight x y) (zero_le _),
    le_antisymm (h ▸ plusLeft x y) (zero_le _)⟩

theorem choose (x y z : PR n) (xs : Args B n) :
    eval B (Code.chooseZero x y z) xs =
      if eval B x xs = 0 then eval B y xs else eval B z xs := by
  rw [Code.chooseZero,evComp]
  let u := addArg (eval B y xs) (addArg (eval B z xs) Fin.elim0)
  have h : (fun i => eval B (Fin.cases x (Fin.cases y (fun _ => z)) i) xs) =
      addArg (eval B x xs) u := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [h]
  rcases split (eval B x xs) with e|⟨i,e⟩
  · rw [e,evBase,evProj,ite_eq_left rfl]; rfl
  · rw [e,evStep,evProj,ite_eq_right (S_ne_zero _)]; rfl

theorem eqIf (x y u v : PR n) (xs : Args B n) :
    eval B (Code.eqIf x y u v) xs =
      if eval B x xs = eval B y xs then eval B u xs else eval B v xs := by
  rw [Code.eqIf,choose,evAdd,evSub,evSub,sum_zero,sub_is_zero,sub_is_zero]
  have p (a b : Q B) : a ≤ b ∧ b ≤ a ↔ a = b :=
    ⟨fun h => le_antisymm h.1 h.2,fun e => e ▸ ⟨le_refl _,le_refl _⟩⟩
  rw [p]

theorem ltIf (x y u v : PR n) (xs : Args B n) :
    eval B (Code.ltIf x y u v) xs =
      if eval B x xs < eval B y xs then eval B u xs else eval B v xs := by
  rw [Code.ltIf,choose,evSub,sub_is_zero,←not_le]
  by_cases h : eval B y xs ≤ eval B x xs <;> simp [h]

end
end Aperture.Names.Mixed.Numerics

