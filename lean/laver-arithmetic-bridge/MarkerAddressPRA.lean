import MarkerAddressModel
import PRALogic.Completeness
import PRALogic.ModelArithmetic

namespace Aperture.MarkerAddress
open Bridge Code Batch
namespace ObjectProof
open Aperture.PRA Aperture.PRA.Object

/-- A literal local object-PRA invariant of the least-receipt scan:
    once a smaller receipt has succeeded, the canonicality test stays
    rejected at the next bound. Free variables are count, state, index. -/
def leastRejectedStep (M : Interface) : Fm :=
  .imp (.eq (.three (leastPR M) (.var 0) (.var 1) (.var 2)) .zero)
    (.eq (.three (leastPR M) (.succ (.var 0)) (.var 1) (.var 2)) .zero)

theorem leastRejectedStepProof (M : Interface) :
    Derives plain [] (leastRejectedStep M) := by
  apply complete
  intro X ox mx sat ν ass
  simp only [leastRejectedStep,Fm.holds,Tm.valThree,Tm.valZero,Tm.valSucc,Tm.val]
  change at3 (leastPR M) (ν 0) (ν 1) (ν 2) = Z →
    at3 (leastPR M) (S (ν 0)) (ν 1) (ν 2) = Z
  intro h
  unfold at3 leastPR
  rw [Equations.recS,chooseE,Equations.proj,Equations.zero]
  change cond (at3 (leastPR M) (ν 0) (ν 1) (ν 2)) Z _ = Z
  rw [h,condZ]


/-- A new receipt succeeds at the current bound: the next least-status
    check rejects. This is the other local transition to zero. -/
def foundReceiptStep (M : Interface) : Fm :=
  .imp (Fm.eq (.three (statusPR M) (.var 1) (.var 2) (.var 0)) .zero).neg
    (.eq (.three (leastPR M) (.succ (.var 0)) (.var 1) (.var 2)) .zero)

theorem foundReceiptStepProof (M : Interface) :
    Derives plain [] (foundReceiptStep M) := by
  apply complete
  intro X ox mx sat ν ass
  simp only [foundReceiptStep,Fm.holds,Fm.holdsNeg,Tm.valThree,Tm.valZero,Tm.valSucc,Tm.val]
  intro h
  change at3 (leastPR M) (S (ν 0)) (ν 1) (ν 2) = Z
  unfold at3 leastPR
  rw [Equations.recS,chooseE,Equations.proj,Equations.zero]
  change cond (at3 (leastPR M) (ν 0) (ν 1) (ν 2)) Z _ = Z
  by_cases e : at3 (leastPR M) (ν 0) (ν 1) (ν 2) = Z
  · rw [e,condZ]
  · rw [condNZ e,chooseE,Equations.zero,incE,Equations.zero]
    have y : Aperture.PRA.eval (three (statusPR M) (.proj 2) (.proj 3) (.proj 1))
          (Aperture.PRA.push (at3 (leastPR M) (ν 0) (ν 1) (ν 2)) (Aperture.PRA.push (ν 0) (Aperture.PRA.push (ν 1) (Aperture.PRA.push (ν 2) Fin.elim0)))) =
          at3 (statusPR M) (ν 1) (ν 2) (ν 0) := by
      unfold three at3
      rw [Equations.comp]
      congr 1
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j <;>
        simp only [Fin.cases_succ,Fin.cases_zero,Equations.proj,Aperture.PRA.push] <;> rfl
    change cond (Aperture.PRA.eval (three (statusPR M) (.proj 2) (.proj 3) (.proj 1))
      (Aperture.PRA.push (at3 (leastPR M) (ν 0) (ν 1) (ν 2)) (Aperture.PRA.push (ν 0) (Aperture.PRA.push (ν 1) (Aperture.PRA.push (ν 2) Fin.elim0))))) (S Z) Z = Z
    rw [y,condNZ h]

/-- The exact remaining object-PRA local append target, with free
    numerical address and paired receipt. No global well-foundedness. -/
def localDescentMatrix (M : Interface) (q : Nat) : Fm :=
  .imp (.eq (.two (appendGuardPR M q) (.var 0) (.var 1)) (.succ .zero))
    (.eq (.two (beforeCodePR M q)
      (.two appendOnePR (.var 0) (.var 1)) (.var 0)) (.succ .zero))

/-- Standard truth alone is not an object-PRA derivation. This theorem
    pins the exact numerical target so the remaining nonstandard-model
    argument cannot silently change the comparator or guard. -/
theorem localDescentStandard (M : Interface) (q : Nat) (ν : Nat → Nat) :
    (localDescentMatrix M q).holds ν := by
  simp only [localDescentMatrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  change test (appendGuardPR M q) (ν 0) (ν 1) = 1 →
    test (beforeCodePR M q) (test appendOnePR (ν 0) (ν 1)) (ν 0) = 1
  exact localLiteralDescent M q (ν 0) (ν 1)

/-- Exact local literal descent in empty object PRA, for arbitrary
    supplied PR macro/schedule and fixed numerical root. -/
theorem localDescentProof (M : Interface) (q : Nat) :
    Derives plain [] (localDescentMatrix M q) := by
  apply complete
  intro X ox mx sat ν ass
  simp only [localDescentMatrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  exact Aperture.MarkerAddress.Model.localDescentModel M q (ν 0) (ν 1)

#print axioms localDescentProof
#print axioms localDescentStandard
#print axioms foundReceiptStepProof

#print axioms leastRejectedStepProof
end ObjectProof

end Aperture.MarkerAddress
