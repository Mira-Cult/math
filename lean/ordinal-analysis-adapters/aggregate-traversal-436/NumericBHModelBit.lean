import NumericBHModelCompare

/-! The literal pair-table program is Boolean in every source model. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.OpenAggregate NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.PRA FiniteTrace.PRCourse
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

theorem compareStepBit (t state : M) :
    at2 bhCompareStep t state=Z∨at2 bhCompareStep t state=O := by
  unfold bhCompareStep at2 allBelowPR someNotBelowPR TraversalPosition.width
  simp only [chooseModel,eqIfModel,fourCompModel,tupleLookupEval,oneE,fE,gE,pairE,constantModel,Equations.zero,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,labelEval,argsEval,twoE]
  change let value := if F t=Z then Z else if G t=Z then Z else
      if traceStepM (F t) (G t) t state=O then
        if (if belowFailureM (argsM (F t)) (G t) t state=Z then O else Z)=O then O
        else belowFailureM (argsM (G t)) (F t) t state
      else belowFailureM (argsM (G t)) (F t) t state
    value=Z∨value=O
  have bit : belowFailureM (argsM (G t)) (F t) t state=Z∨belowFailureM (argsM (G t)) (F t) t state=O :=
    earlierBit _ _ _
  dsimp only
  split <;> try (exact Or.inl rfl)
  split <;> try (exact Or.inl rfl)
  split
  · split
    · simp
    · simpa only [ite_eq_right zeroNeOne] using bit
  · exact bit

theorem lessBit (a b : M) : lessM a b=Z∨lessM a b=O := by
  rw [lessCourse,courseEqM]
  exact compareStepBit _ _

theorem lessNonzeroIff (a b : M) : lessM a b≠Z ↔ lessM a b=O := by
  rcases lessBit a b with e|e
  · simp [e,zeroNeOne]
  · simp [e,show (O:M)≠Z from Equations.nz _]

#print axioms lessBit
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
