import OrdinalAnalysis.Refutation
import OrdinalAnalysis.Capability.Resource

/-! # Refutation criteria for common atomic contracts

A criterion consumes the exact input family of the positive contract. It
cannot treat lack of proof search success as a mathematical obstruction.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
open Operational
universe u v w x

namespace Capability.Calibration

/-- The absence of even one required rank excludes every selector, no matter
which realization requirement is used. This is stronger than the failure of
one particular algorithm; cofinality need not supply the missing rank. -/
theorem noExactRankSelectorOfMissingName {Name : Type u} {Program : Type v}
    {Rank : Type w} {Realizes : (Name → Program) → Sort x}
    {nameRank : Name → Rank} {programRank : Program → Rank}
    {equivalent : Rank → Rank → Prop} (n : Name)
    (missing : ∀ p, ¬ equivalent (nameRank n) (programRank p)) :
    ExactRankSelector Realizes nameRank programRank equivalent → False := by
  intro S
  exact missing (S.select n) (S.exact n)

end Capability.Calibration

namespace Capability.Resource

/-- A witness to a strictly larger actual trace rules out the proposed
finite bound on the *same* admitted traces. -/
theorem noTraceCostUpperOfOverrun {S : Signature} {T : Target S}
    {cost : List (Label S) → Nat}
    {admissible : Nat → S.View → List (Label S) → S.View → Prop}
    {bound : Nat → Nat} (n : Nat) (x y : S.View) (ls : List (Label S))
    (trace : Trace T x ls y) (allowed : admissible n x ls y)
    (overrun : bound n < cost ls) : ¬ TraceCostUpper T cost admissible bound :=
  fun upper => (Nat.not_le_of_gt overrun) (upper n x ls y trace allowed)

/-- Every candidate finite bound fails if the trace family at even one
fixed input is unbounded. The cost function is fixed before the bound. -/
theorem noTraceCostUpperOfUnbounded {S : Signature} {T : Target S}
    {cost : List (Label S) → Nat}
    {admissible : Nat → S.View → List (Label S) → S.View → Prop}
    (n : Nat) (h : ∀ b, ∃ x ls y, Trace T x ls y ∧ admissible n x ls y ∧ b < cost ls)
    (bound : Nat → Nat) : ¬ TraceCostUpper T cost admissible bound := by
  obtain ⟨x,ls,y,tr,ok,lt⟩ := h (bound n)
  exact noTraceCostUpperOfOverrun n x y ls tr ok lt

/-- Unbounded traces refute *sharp upper bounds*, but do not on their own
refute `TraceCostAttained` at a nominated cost. -/
theorem noSharpTraceCostOfUnbounded {S : Signature} {T : Target S}
    {cost : List (Label S) → Nat}
    {admissible : Nat → S.View → List (Label S) → S.View → Prop}
    (n : Nat) (h : ∀ b, ∃ x ls y, Trace T x ls y ∧ admissible n x ls y ∧ b < cost ls)
    (bound : Nat → Nat) : ¬ (TraceCostUpper T cost admissible bound ∧
      TraceCostAttained T cost admissible bound) :=
  fun both => noTraceCostUpperOfUnbounded n h bound both.1

/-- A missing attainable value is the precise obstruction to that atomic
attainment claim. It is independent of any upper-bound claim. -/
theorem noTraceCostAttainedOfMissingValue {S : Signature} {T : Target S}
    {cost : List (Label S) → Nat}
    {admissible : Nat → S.View → List (Label S) → S.View → Prop}
    {bound : Nat → Nat} (n : Nat)
    (h : ∀ x ls y, Trace T x ls y → admissible n x ls y → cost ls ≠ bound n) :
    ¬ TraceCostAttained T cost admissible bound := by
  intro attained
  obtain ⟨x,ls,y,tr,ok,eq⟩ := attained n
  exact h x ls y tr ok eq

end Capability.Resource
end OrdinalAnalysis
