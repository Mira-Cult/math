import SourceProofTransport.Sponsor.StockSponsorLaunch

/-!
**Search terms** · effective ordinal notation | strict partial order |
certified comparison | cumulative withdrawals | administrative debt

One comparison suffices for single moves, blocks and macros. The offset
records how many payments have *already* happened. A comparison checks
all claimed withdrawals, so increasing the offset alone buys nothing.
-/

set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor

deriving instance DecidableEq for Arg, Plan

mutual
def valueEq (x y : V) : Decidable (x = y) := by
  cases x <;> cases y
  case unit.unit => exact .isTrue rfl
  case pair.pair l r u v =>
    let _ := valueEq l u
    let _ := valueEq r v
    rw [V.pair.injEq]
    infer_instance
  case fn.fn p g q h =>
    let _ := storeEq g h
    rw [V.fn.injEq]
    infer_instance
  all_goals exact .isFalse (by intro bad; cases bad)
termination_by structural x

def storeEq (g h : List V) : Decidable (g = h) := by
  cases g <;> cases h
  case nil.nil => exact .isTrue rfl
  case cons.cons a l b r =>
    let _ := valueEq a b
    let _ := storeEq l r
    rw [List.cons.injEq]
    infer_instance
  all_goals exact .isFalse (by intro bad; cases bad)
termination_by structural g
end

instance : DecidableEq V := valueEq
deriving instance DecidableEq for Bill


structure Mark where
  bill : Bill
  offset : Nat
  debt : Nat

/-- On raw marks this is decidable. On certified marks it is well-founded.
The optional domain proof is not used by the comparison. -/
def Below (y x : Mark) : Prop :=
  x.offset ≤ y.offset ∧
  withdraw (y.offset - x.offset) x.bill = some y.bill ∧
  (x.offset < y.offset ∨ y.debt < x.debt)

instance (x y : Mark) : Decidable (Below y x) := by
  unfold Below
  infer_instance

def compareMarks (y x : Mark) : Bool := decide (Below y x)

theorem compare_iff {x y : Mark} : compareMarks y x = true ↔ Below y x :=
  decide_eq_true_iff

theorem Below.trans {x y z : Mark} (u : Below z y) (v : Below y x) : Below z x := by
  obtain ⟨a,h,b⟩ := u
  obtain ⟨c,j,d⟩ := v
  have e := (withdraw_iff.mp j).trans (withdraw_iff.mp h)
  rw [show y.offset - x.offset + (z.offset - y.offset) = z.offset - x.offset by omega] at e
  exact ⟨by omega,withdraw_iff.mpr e,by omega⟩

theorem Below.irrefl (x : Mark) : ¬ Below x x :=
  fun ⟨_,_,h⟩ => h.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _)

theorem Below.inherit {x y : Mark} (e : Below y x) (valid : Nonempty (Note x.bill)) :
    Nonempty (Note y.bill) := spent valid (withdraw_iff.mp e.2.1)

abbrev Certified := {x : Mark // Nonempty (Note x.bill)}
def Before (x y : Certified) := Below x.val y.val

/-- This proof uses the *existence* of a strict scale interpretation.
None of its values are fields of the notation, queried by the checker,
or computed in the descent construction. -/
theorem before_wf : WellFounded Before := by
  constructor
  intro x
  obtain ⟨n,h⟩ := (x.property.elim Note.valid) level
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    generalize eq : x.val.debt = d
    induction d using Nat.strongRecOn generalizing x with
    | ind d jh =>
      constructor
      intro y e
      obtain ⟨a,w,b⟩ := e
      obtain ⟨m,z,t⟩ := (withdraw_iff.mp w).strict h
      by_cases small : m < n
      · exact ih m small y z
      · have same : m = n := by omega
        subst m
        exact jh y.val.debt (by omega) y z rfl

#print axioms compare_iff
#print axioms before_wf
#print axioms Below.trans

end StockSponsor
