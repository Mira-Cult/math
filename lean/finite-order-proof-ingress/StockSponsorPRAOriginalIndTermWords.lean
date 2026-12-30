import StockSponsorPRAOriginalIndSelector
import StockSponsorPRADelayedGrammar
import StockModelOrderedCat

/-! The actual two closed term words used by the original q25 circuit
pass the arbitrary-model tagged parser. No model-code reification or
well-formedness claim on unrelated model data is used. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.IndIngress
open Aperture.PRA
open StockSponsorSourceWordCheck (clauses)
open StockModelSourceGrammar (Parsed syntax_node pickModel Slots)
open StockModelOrderedCat (size size_cons size_zero)
open StockWordFields (nth)

variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

private theorem singletonPayload (a : M) : size (consN a Z) = lit 1 := by
  rw [size_cons,size_zero] <;> rfl

theorem parsedIndZeroNumeral : Parsed .numeral (node0M 1 : M) := by
  change Parsed .numeral (consN (lit 1) (Z : M))
  apply (syntax_node .numeral (by decide) _ _).mpr
  have select : pickModel (lit 1 : M) (clauses .numeral) = some [] := by
    simp (config := {decide := true}) only [clauses,pickModel,StockStackGo.lit_eq,
      ite_true,ite_false]
  rw [select]
  change size (Z : M) = lit 0 ∧ True
  exact ⟨size_zero,True.intro⟩

theorem parsedIndSlotZero : Parsed .numeral (node1M 0 (Z : M)) := by
  change Parsed .numeral (consN (lit 0) (consN (Z : M) Z))
  apply (syntax_node .numeral (by decide) _ _).mpr
  have select : pickModel (lit 0 : M) (clauses .numeral) = some [.scalar] := by
    simp (config := {decide := true}) only [clauses,pickModel,StockStackGo.lit_eq,
      ite_true,ite_false]
  rw [select]
  change size (consN (Z : M) Z) = lit 1 ∧ (True ∧ True)
  exact ⟨singletonPayload _,⟨True.intro,True.intro⟩⟩

theorem parsedIndNumSucc (a : M) (pa : Parsed .numeral a) :
    Parsed .numeral (node1M 2 a) := by
  change Parsed .numeral (consN (lit 2) (consN a Z))
  apply (syntax_node .numeral (by decide) _ _).mpr
  have select : pickModel (lit 2 : M) (clauses .numeral) = some [.child .numeral] := by
    simp (config := {decide := true}) only [clauses,pickModel,StockStackGo.lit_eq,
      ite_true,ite_false]
  rw [select]
  change size (consN a Z) = lit 1 ∧ (Parsed .numeral (nth (consN a Z) 0) ∧ True)
  have read : nth (consN a Z) 0 = a := headCons _ _
  rw [read]
  exact ⟨singletonPayload _,⟨pa,True.intro⟩⟩

theorem parsedIndNumericTerm (a : M) (pa : Parsed .numeral a) :
    Parsed .term (node1M 0 a) := by
  change Parsed .term (consN (lit 0) (consN a Z))
  apply (syntax_node .term (by decide) _ _).mpr
  have select : pickModel (lit 0 : M) (clauses .term) = some [.child .numeral] := by
    simp (config := {decide := true}) only [clauses,pickModel,StockStackGo.lit_eq,
      ite_true,ite_false]
  rw [select]
  change size (consN a Z) = lit 1 ∧ (Parsed .numeral (nth (consN a Z) 0) ∧ True)
  have read : nth (consN a Z) 0 = a := headCons _ _
  rw [read]
  exact ⟨singletonPayload _,⟨pa,True.intro⟩⟩

theorem parsedIndZeroTerm : Parsed .term (zeroTermWord : M) :=
  parsedIndNumericTerm _ parsedIndZeroNumeral

theorem parsedIndSuccSlotTerm : Parsed .term (succSlotTermWord : M) :=
  parsedIndNumericTerm _ (parsedIndNumSucc _ parsedIndSlotZero)

#print axioms parsedIndZeroTerm
#print axioms parsedIndSuccSlotTerm
end StockSponsor.PRA.Delayed.IndIngress
