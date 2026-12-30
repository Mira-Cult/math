import StockSponsorPRADelayedAfterExtensionality
import StockSponsorPRAOriginalIndRepScalars
import StockSponsorPRAOriginalIndTermWords
/-!
**Search terms** · induction | comprehension | raw formula substitution | lift through a binder | parser preservation
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace StockSponsor.PRA.Delayed.Inst
open Aperture.PRA
open Aperture.Bridge (PR)
open Numeric
open IndIngress
open StockSponsorSourceWordCheck (clauses)
open StockModelSourceGrammar (Parsed syntax_node syntax_case syntax_nonzero pickModel Slots SlotType)
open StockModelOrderedCat (size size_cons size_zero)
open StockIndexedSourcePRNumTransform (numPR shiftTmPR substNPR substNVar shiftNPR)
open StockIndexedSourcePRLift (numLiftPR numLiftVar tmLiftPR fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockD4NominalSourceLegal (nominalScope)
open StockStackGo (lit_eq)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem parsed_form {w : M} (h : FormCase w) : Parsed .formula w := by
  cases h
  all_goals
    apply (syntax_node .formula (by decide) _ _).mpr
    simp (config := {decide := true}) only [clauses,pickModel,lit_eq,ite_true,ite_false,
      StockModelSourceGrammar.Slots,SlotType,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
    constructor
    · change size _ = _
      simp only [size_cons,size_zero]
      rfl
    repeat' first | assumption | constructor

theorem var (i : M) : Parsed .numeral (node1M 0 i) := by
  apply (syntax_node .numeral (by decide) _ _).mpr
  simp (config := {decide := true}) only [clauses,pickModel,lit_eq,ite_true,ite_false,StockModelSourceGrammar.Slots,SlotType]
  exact ⟨(size_cons ..).trans (by rw [size_zero]; rfl),trivial⟩

theorem bin (i : Nat) (x y : M) (hx : Parsed .numeral x) (hy : Parsed .numeral y) (j : i = 3 ∨ i = 4) :
    Parsed .numeral (node2M i x y) := by
  rcases j with rfl|rfl
  all_goals
    apply (syntax_node .numeral (by decide) _ _).mpr
    simp (config := {decide := true}) only [clauses,pickModel,lit_eq,ite_true,ite_false,
      StockModelSourceGrammar.Slots,SlotType,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
    exact ⟨(size_cons ..).trans (by rw [size_cons,size_zero]; rfl),hx,hy,trivial⟩

theorem set (s i : M) : Parsed .term (node2M 1 s i) := by
  apply (syntax_node .term (by decide) _ _).mpr
  simp (config := {decide := true}) only [clauses,pickModel,lit_eq,ite_true,ite_false,StockModelSourceGrammar.Slots,SlotType]
  exact ⟨(size_cons ..).trans (by rw [size_cons,size_zero]; rfl),trivial⟩

#print axioms parsed_form
end StockSponsor.PRA.Delayed.Inst
