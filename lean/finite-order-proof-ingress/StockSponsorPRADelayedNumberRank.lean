import StockSponsorPRASeats
import StockSponsorPRATerminal

/-! Exact arbitrary-model polynomial comparisons of the thirteen genuine
Numerals clauses. Here p is the original gauge load; x and y are
actual subterm sizes once model field recursion has supplied them.
The two transformed slots use the old carry, not a new paid shortcut. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.NumberRank
open Aperture.PRA
variable {M : Type} [Ops M] [Model M]

def five (x : M) := timesM (lit 5) x
def runc (p x : M) := p ⊕ₚ five x ⊕ₚ lit 2
def plus (p x : M) := p ⊕ₚ five x ⊕ₚ lit 3
def mul (p x : M) := p ⊕ₚ five x ⊕ₚ lit 4
def carry (p : M) := S p

theorem five_succ (x : M) : five (S x) = five x ⊕ₚ lit 5 := timesM_S_right ..
theorem five_add (x y : M) : five (x ⊕ₚ y) = five x ⊕ₚ five y := by
  refine Model.induction (fun y => five (x ⊕ₚ y) = five x ⊕ₚ five y) ?_ ?_ ?_ y
  · unfold five timesM
    pra_matrix
  · rw [addZ,show five (Z : M) = Z from timesM_Z_right _,addZ]
  · intro q h
    rw [addS,five_succ,h,five_succ,addAssoc]

private theorem lit_le {n m : Nat} (h : n ≤ m) : (lit n : M) ≤ₚ lit m := by
  induction h with
  | refl => exact leR _
  | @step m _ ih => exact leTrans ih (leStep _)

private theorem strict (z : M) {n m : Nat} (h : n < m) :
    z ⊕ₚ lit n <ₚ z ⊕ₚ lit m := by
  change S (z ⊕ₚ lit n) ≤ₚ _
  rw [← addS,← lit_succ]
  exact leAddLeft _ (lit_le h)

private theorem commute (x y z : M) :
    x ⊕ₚ y ⊕ₚ z = x ⊕ₚ z ⊕ₚ y := by
  rw [addAssoc,addComm y z,← addAssoc]

theorem start_plus (p x : M) : runc p x <ₚ plus p x := strict _ (by decide)
theorem start_times (p x : M) : p <ₚ mul p x := by
  change S p ≤ₚ _
  unfold mul
  have k := strict (p ⊕ₚ five x) (by decide : 0 < 4)
  rw [lit_zero,addZ] at k
  exact leTrans (leSucc (leParts p (five x))) k
theorem step_plus (p x : M) : p <ₚ plus p x := by
  change S p ≤ₚ _
  unfold plus
  have k := strict (p ⊕ₚ five x) (by decide : 0 < 3)
  rw [lit_zero,addZ] at k
  exact leTrans (leSucc (leParts p (five x))) k
theorem step_times (p x : M) : runc (carry p) x <ₚ mul p x := by
  unfold runc carry mul
  rw [addSucc,addSucc,← addS (p ⊕ₚ five x) (lit 2)]
  exact strict _ (by decide : 3 < 4)
theorem step_carry (p : M) : p <ₚ carry p := leR _
theorem run_start_step (p x : M) : p <ₚ runc p x := by
  change S p ≤ₚ _
  unfold runc
  have k := strict (p ⊕ₚ five x) (by decide : 0 < 2)
  rw [lit_zero,addZ] at k
  exact leTrans (leSucc (leParts p (five x))) k
theorem run_succ (p x : M) : runc p x <ₚ runc p (S x) := by
  unfold runc
  rw [five_succ,← addAssoc,addAssoc (p ⊕ₚ five x),← lit_add]
  exact strict _ (by decide)
theorem run_add (p x y : M) : runc (plus p x) y <ₚ runc p (S (x ⊕ₚ y)) := by
  unfold runc plus
  rw [commute (p ⊕ₚ five x) (lit 3) (five y),
    five_succ,five_add,← addAssoc p,← addAssoc p,
    addAssoc ((p ⊕ₚ five x) ⊕ₚ five y),addAssoc ((p ⊕ₚ five x) ⊕ₚ five y),
    ← lit_add,← lit_add]
  exact strict _ (by decide)
theorem run_mul (p x y : M) : runc (mul p x) y <ₚ runc p (S (x ⊕ₚ y)) := by
  unfold runc mul
  rw [commute (p ⊕ₚ five x) (lit 4) (five y),
    five_succ,five_add,← addAssoc p,← addAssoc p,
    addAssoc ((p ⊕ₚ five x) ⊕ₚ five y),addAssoc ((p ⊕ₚ five x) ⊕ₚ five y),
    ← lit_add,← lit_add]
  exact strict _ (by decide)

#print axioms five_add
#print axioms start_plus
#print axioms start_times
#print axioms step_plus
#print axioms run_start_step
#print axioms step_times
#print axioms run_succ
#print axioms run_add
#print axioms run_mul
end StockSponsor.PRA.Delayed.NumberRank
