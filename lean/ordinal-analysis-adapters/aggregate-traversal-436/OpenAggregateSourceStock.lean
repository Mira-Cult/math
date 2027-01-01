import OpenAggregateActualAccessibility

/-! Literal Stock well-ordering sentence for the actual accepted
numeric BH cut, with invalid codes placed in a numerical initial
block. The only remaining premise is actual source comparator
linearity, not any externally supplied well-order or rank. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinOrderConstructors
open FiniteOrderAnalysis.HenkinBHLinearity
noncomputable section
variable {B : Base}

def actualSelector (g n : Nat) : PR 1 := NativeLongAsk.FinitePlan.Numeric.eqBit (bhLegalPR g n) (constant 1)
def paddedActual (g n : Nat) : PR 2 := paddedCut bhComparePR (actualSelector g n)

theorem actualSelectorModel (g n : Nat) (a : Q B) :
    at1 (actualSelector g n) a= if ActualLegal g n a then O else Z := by
  unfold actualSelector at1 NativeLongAsk.FinitePlan.Numeric.eqBit
  rw [eqIfModel]
  simp only [constantModel,Equations.zero,numeralModel]
  rfl

theorem paddedActualCompare (g n : Nat) (a b : Q B) :
    FiniteOrderAnalysis.HenkinOrderProduct.below (paddedActual g n) a b→Padded (ActualLegal g n) (ActualOrder g n) a b := by
  intro lt
  unfold FiniteOrderAnalysis.HenkinOrderProduct.below paddedActual at lt
  rw [paddedCutModel] at lt
  rw [←praZero B,←praSucc (Z:Q B)] at lt
  change (if at1 (actualSelector g n) a=Z then
    if at1 (actualSelector g n) b=Z then (if a<b then O else Z) else O
    else if at1 (actualSelector g n) b=Z then Z else lessM a b)=O at lt
  rw [actualSelectorModel,actualSelectorModel] at lt
  by_cases ha:ActualLegal g n a
  · rw [ite_eq_left ha,ite_eq_right (show (O:Q B)≠Z from Equations.nz _)] at lt
    by_cases hb:ActualLegal g n b
    · rw [ite_eq_left hb,ite_eq_right (show (O:Q B)≠Z from Equations.nz _)] at lt
      exact .inr ⟨ha,hb,ha,hb,lt⟩
    · rw [ite_eq_right hb,ite_eq_left rfl] at lt
      exact False.elim (zeroNeOne lt)
  · rw [ite_eq_right ha,ite_eq_left rfl] at lt
    by_cases hb:ActualLegal g n b
    · exact .inl ⟨ha,.inl hb⟩
    · rw [ite_eq_right hb,ite_eq_left rfl] at lt
      by_cases ab:a<b
      · exact .inl ⟨ha,.inr ⟨hb,ab⟩⟩
      · rw [ite_eq_right ab] at lt
        exact False.elim (zeroNeOne lt)

theorem actualStockConditional (g n : Nat)
    (lin : ∀ M : Henkin (g+2), Linear (fun a b : Q (NativeQuery.GradeTypingBridge.modelBase M)=>lessM a b=O) (ActualLegal g n)) :
    ∃ q : Pf, infer (Ctx.empty (g+2)) q=some ⟨[],[WO (formula (paddedActual g n))]⟩ := by
  apply noBadStock (by omega)
  intro M
  exact NoBad.mono (paddedNoBad (actualLegalSeen g n) (actualNoBad M (lin M))) (paddedActualCompare g n)

#print axioms actualStockConditional
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
