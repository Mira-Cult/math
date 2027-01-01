import GradedClocks.ClosedOpening.Numerical.Programs
import Mathlib.SetTheory.Ordinal.Basic
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 100000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.Code
open Aperture.Graded.Port.Numerical
open Ordinal
noncomputable section
/-- Add the one fresh final point, coded by zero, to the literal
all-natural padded board order. -/
def topRelation (n d : Nat) (x y : Nat) : Prop :=
  x≠0 ∧ (y=0 ∨ (K n d).lt (x-1) (y-1))

def topPR (n d : Nat) : PR 2 :=
  chooseZero (.proj 0) .zero
    (chooseZero (.proj 1) (inc .zero) (two (orderPR n d) (one pred (.proj 0)) (one pred (.proj 1))))

theorem topPRExact (n d x y : Nat) :
    test (topPR n d) x y=1 ↔ topRelation n d x y := by
  unfold topPR test topRelation
  rw [runChoose]
  change (if x=0 then 0 else (chooseZero (.proj 1) (inc .zero)
    (two (orderPR n d) (one pred (.proj 0)) (one pred (.proj 1)))).eval
    (cons x (cons y Fin.elim0)))=1 ↔ _
  by_cases hx : x=0
  · simp [hx]
  · rw [ite_eq_right hx,runChoose]
    change (if y=0 then 1 else (two (orderPR n d) (one pred (.proj 0)) (one pred (.proj 1))).eval
      (cons x (cons y Fin.elim0)))=1 ↔ _
    by_cases hy : y=0
    · simp [hx,hy]
    · rw [ite_eq_right hy,runTwo,runOne,runOne]
      change test (orderPR n d) (unary pred x) (unary pred y)=1 ↔ _
      rw [runPred,runPred,orderPR_exact]
      simp [hx,hy]

instance topWellOrder (n d : Nat) : IsWellOrder Nat (topRelation n d) where
  wf := by
    have hp (x : Nat) : Acc (topRelation n d) (x+1) := by
      induction x using (K n d).wf.induction with
      | h x ih=>
        refine ⟨_,?_⟩
        intro y hy
        cases y with
        | zero=>exact False.elim (hy.1 rfl)
        | succ y=>exact ih y (by simpa [topRelation] using hy.2.resolve_left (Nat.succ_ne_zero _))
    refine ⟨?_⟩
    intro x
    cases x with
    | zero=>
      refine ⟨_,?_⟩
      intro y hy
      cases y with
      | zero=>exact False.elim (hy.1 rfl)
      | succ y=>exact hp y
    | succ y=>exact hp y
  trichotomous x y hxy hyx := by
    cases x with
    | zero=>
      cases y with
      | zero=>rfl
      | succ y=>exact False.elim (hyx ⟨Nat.succ_ne_zero _,Or.inl rfl⟩)
    | succ x=>
      cases y with
      | zero=>exact False.elim (hxy ⟨Nat.succ_ne_zero _,Or.inl rfl⟩)
      | succ y=>
        rcases (K n d).total x y with h|h|h
        · exact congrArg Nat.succ h
        · exact False.elim (hxy ⟨Nat.succ_ne_zero _,Or.inr (by simpa using h)⟩)
        · exact False.elim (hyx ⟨Nat.succ_ne_zero _,Or.inr (by simpa using h)⟩)

theorem topGreatest (n d x : Nat) : ¬topRelation n d 0 x := fun h=>h.1 rfl

#print axioms topPRExact
#print axioms topWellOrder
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
