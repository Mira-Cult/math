import OpenAggregateSourceStock
import OpenAggregateActualLinear

/-! Literal accepted same-grade Stock well-ordering proof of each
actual numerical ordinary indexed BH aggregate cut. No host
ordinal rank or abstract trace well-foundedness premise. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeQuery.GradeTypingBridge
open Z3Source Z3Source.Diagram Aperture.Bridge Aperture.Formula
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinBHLinearity
noncomputable section

theorem actualFixedCutStock (g n : Nat) :
    ∃ q : Pf, infer (Ctx.empty (g+2)) q=some ⟨[],[WO (formula (paddedActual g n))]⟩ :=
  actualStockConditional g n (fun _=>actualLinear g n)

#print axioms actualFixedCutStock
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
