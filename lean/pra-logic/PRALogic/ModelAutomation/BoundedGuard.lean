import ArithmeticCoding.BoundedReceiptGuard
import PRALogic.ModelAutomation.PackedArithmetic

/-! The bounded universal loop used by the actual PA receipt checker
works in arbitrary PRA models, including nonstandard bounds. The
reverse direction uses a concrete last-failure register, so no induction
on a formula containing an external quantifier is needed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.BoundedGuard
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

abbrev every (p : PR 2) (n a : M) : M := at2 (everyPR p) n a

def lastBadPR (p : PR 2) : PR 2 := .recN .zero
  (eqIf (two p (.proj 1) (.proj 2)) (constant 1) (.proj 0) (inc (.proj 1)))
abbrev lastBad (p : PR 2) (n a : M) : M := at2 (lastBadPR p) n a

theorem everyZero (p : PR 2) (a : M) : every p Z a=O := by
  unfold every at2 everyPR;rw [Equations.recZ,constE];rfl

theorem everySucc (p : PR 2) (n a : M) : every p (S n) a=
    open Classical in if every p n a=Z then Z else if at2 p n a=O then O else Z := by
  classical
  unfold every at2 everyPR
  rw [Equations.recS,chooseE,eqIfE',twoE,constE,Equations.proj,Equations.zero,Equations.proj,Equations.proj]
  change cond (every p n a) Z (if at2 p n a=O then O else Z)=(if every p n a=Z then Z else if at2 p n a=O then O else Z)
  by_cases h:every p n a=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

theorem everyBit (p : PR 2) (n a : M) : every p n a=Z∨every p n a=O := by
  rcases casesZS n with e|⟨k,rfl⟩
  · exact .inr (e ▸ everyZero p a)
  · rw [everySucc]
    split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · exact .inl rfl

theorem lastZero (p : PR 2) (a : M) : lastBad p Z a=Z := by
  unfold lastBad at2 lastBadPR;rw [Equations.recZ,Equations.zero]

theorem lastSucc (p : PR 2) (n a : M) : lastBad p (S n) a=
    open Classical in if at2 p n a=O then lastBad p n a else S n := by
  classical
  unfold lastBad at2 lastBadPR
  rw [Equations.recS,eqIfE',twoE,Equations.proj,Equations.proj,constE,Equations.proj,incE,Equations.proj]
  rfl

theorem lastZeroIff (p : PR 2) (n a : M) : every p n a=O ↔ lastBad p n a=Z := by
  have h : ∀ n, (every p n a=O → lastBad p n a=Z) ∧ (lastBad p n a=Z → every p n a=O) := by
    apply Model.induction (fun n=> (every p n a=O → lastBad p n a=Z) ∧ (lastBad p n a=Z → every p n a=O)) (by pra_matrix)
    · rw [everyZero,lastZero]
      exact ⟨fun _=>rfl,fun _=>rfl⟩
    · intro i ih
      have old : every p i a=O ↔ lastBad p i a=Z := ⟨ih.1,ih.2⟩
      have next : every p (S i) a=O ↔ lastBad p (S i) a=Z := by
        rw [everySucc,lastSucc]
        by_cases h:at2 p i a=O
        · rw [ite_eq_left h,ite_eq_left h]
          rcases everyBit p i a with e|e
          · rw [ite_eq_left e]
            exact iff_of_false (Equations.nz _ ∘ Eq.symm) (fun q=>Equations.nz _ (e.symm.trans (old.mpr q)).symm)
          · rw [ite_eq_right (e ▸ Equations.nz Z)]
            exact iff_of_true rfl (old.mp e)
        · rw [ite_eq_right h,ite_eq_right h]
          split <;> exact iff_of_false (Equations.nz _ ∘ Eq.symm) (Equations.nz _)
      exact ⟨next.mp,next.mpr⟩
  exact ⟨(h n).1,(h n).2⟩

/-- QF induction suffices to maintain a concrete index of a bad entry. -/
theorem lastInvariant (p : PR 2) (n a : M) :
    lastBad p n a=Z ∨ (lastBad p n a≤ₚ n ∧ at2 p (P (lastBad p n a)) a≠O) := by
  apply Model.induction (fun n=>lastBad p n a=Z ∨
    (lastBad p n a≤ₚ n ∧ at2 p (P (lastBad p n a)) a≠O)) (by unfold LEq;pra_matrix)
  · exact .inl (lastZero p a)
  · intro i ih
    rw [lastSucc]
    by_cases h:at2 p i a=O
    · rw [ite_eq_left h]
      exact ih.imp id (fun ⟨a,b⟩=>⟨leTrans a (leStep _),b⟩)
    · rw [ite_eq_right h,predS]
      exact .inr ⟨leR _,h⟩

theorem everyForward (p : PR 2) (n a i : M) (h : every p n a=O) (hi : i<ₚ n) : at2 p i a=O := by
  have step : ∀ n,every p n a=O → i<ₚ n → at2 p i a=O := by
    apply Model.induction (fun n=>every p n a=O → i<ₚ n → at2 p i a=O) (by unfold LTh LEq;pra_matrix)
    · intro _ hn;exact False.elim (noSuccZ _ hn)
    · intro j ih hh hj
      rw [everySucc] at hh
      have e : at2 p j a=O := by
        apply Classical.byContradiction
        intro he
        rw [ite_eq_right he] at hh
        split at hh <;> exact Equations.nz _ hh.symm
      have prev : every p j a=O := by
        rcases everyBit p j a with z|o
        · rw [ite_eq_left z] at hh
          exact False.elim (Equations.nz _ hh.symm)
        · exact o
      rcases ltOrEq (lePred hj) with a|a
      · exact ih prev a
      · rw [a];exact e
  exact step n h hi

theorem everyExactModel (p : PR 2) (n a : M) : every p n a=O ↔ ∀ i,i<ₚ n→at2 p i a=O := by
  constructor
  · intro h i hi; exact everyForward p n a i h hi
  · intro h
    rcases lastInvariant p n a with z|⟨le,bad⟩
    · exact (lastZeroIff p n a).mpr z
    · by_cases z:lastBad p n a=Z
      · exact (lastZeroIff p n a).mpr z
      · have lt : P (lastBad p n a)<ₚ n := by unfold LTh;rw [pos z];exact le
        exact False.elim (bad (h _ lt))

#print axioms everyExactModel
end Aperture.PRA.Packed.BoundedGuard
