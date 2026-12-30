import StockSponsorPRADelayedInstFormula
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

open StockModelCutInferRow (input4)
open Covariance (open_stable_value open_stable stored_read stored_nominal digit_form)

def base (a : M) := eval fullSubPR (input4 a Z Z zeroTermWord)
def raised (a : M) := at3 fullLiftPR a Z O
def next (a : M) := eval fullSubPR (input4 (raised a) Z Z succSlotTermWord)
def body (a b : M) := render a (bindScope Z b)

theorem succ_level : Numeric.level (succSlotTermWord : M) = Z := by
  rw [level_eq,succSlotTermWord,fieldM_node1_0,ite_eq_left rfl]

theorem raised_at (a : M) : raised a = liftAt Z a (amount Z (consN Z Z)) := by
  rw [amount_cons,amount_empty,ite_eq_left rfl]
  unfold raised at3 fullLiftPR
  rw [twoE,pairE,Equations.proj,Equations.proj,Equations.proj]; rfl

theorem raised_parsed {a : M} (p : Parsed .formula a) : Parsed .formula (raised a) := by
  rw [raised_at]
  exact (grammar _ _ _ _ p parsedIndSuccSlotTerm succ_level).1

theorem next_parsed {a : M} (p : Parsed .formula a) : Parsed .formula (next a) := by
  have h := (grammar _ Z _ _ (raised_parsed p) parsedIndSuccSlotTerm succ_level).2
  rw [amount_empty] at h
  unfold next input4
  rw [sub_root]; exact h

theorem base_body {a b : M} (p : Parsed .formula a) (h : at1 nominalScope b = O) :
    render (base a) b = plugM eZeroM Z (body a b) := by
  have o := open_fullSub a b Z _ p parsedIndZeroTerm h
    (by rw [level_eq,zeroTermWord,fieldM_node1_0,ite_eq_left rfl])
  rw [zeroTermWord,digit_form,num_step _ (node0M 1) (Equations.nz _),fieldM_node0_0,
    ite_eq_right (lit_ne (a:=1) (b:=0) (by decide)),ite_eq_left rfl] at o
  exact o.symm

theorem next_body {a b : M} (p : Parsed .formula a) (h : at1 nominalScope b = O) (n : M) :
    plugM (ePM Z n) Z (body (next a) b) = plugM (eSuccM (ePM Z n)) Z (body a b) := by
  let D := held Z (ePM Z n) b
  have hd : at1 nominalScope D = O :=
    (StockD4NominalSourceLegal.cons_iff ..).mpr ⟨by rw [ePM,fieldM_node2_2]; rfl,h⟩
  have lifted : body (raised a) D = body a b := by
    have eq := lift_formula_at a b (consN Z Z) Z (ePM Z n) p
    rw [nest_cons,nest_cons,nest_empty,nest_empty] at eq
    rw [body,raised_at]; exact eq
  have o := open_fullSub _ D _ _ (raised_parsed p) parsedIndSuccSlotTerm hd succ_level
  have value : term succSlotTermWord D = eSuccM (ePM Z n) := by
    unfold D
    rw [succSlotTermWord,digit_form,num_succ,num_var,held,Numeric.read_head]
  rw [value] at o
  rw [body,open_stable _ _ _ _ (next_parsed p) (fun s i => stored_read b s i (stored_nominal b h)),
    ← lifted]
  exact o.symm

#print axioms base_body
#print axioms next_body
end StockSponsor.PRA.Delayed.Inst
