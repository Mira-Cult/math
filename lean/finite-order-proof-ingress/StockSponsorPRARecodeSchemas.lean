import StockSponsorPRARecodeTheory

/-!
**Search terms** · induction step at offset one | comprehension | extensionality | primitive recursive schema codes
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open Checker
open StockWordFields (nth)
open StockD4SourceHeight (left right)
open StockModelCutInference (seqM)
open StockModelCutInferRow (input4)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockModelSourceGrammar (Slots SlotType)
open Delayed.Roster (bumped)
attribute [local instance] Classical.propDecidable
open Delayed.Template (tmWord)
open Delayed.Numeric (amount_cons amount_empty)
open Delayed.IndIngress (zeroTermWord parsedIndZeroTerm parsedIndSuccSlotTerm)
open StockIndexedSourcePRLift (fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)

theorem comprehensionRule : Rule (M:=M) 23 := by
  intro p c l r h
  theory_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  have a : Parsed .formula (nth p 2) := h.args.2.1
  have fit := allowedFit hs
  have small := leTrans (leStep _) fit
  apply (rule24 ..).mpr
  simp only [dataAt,fstPair,sndPair,envWidth,e,seqAt,sideCons,sideZ,fm_ex,fm_all,fm_and,
    fm_imp,fm_mem,varNative,tm_set,liftFormula _ a,pushed _ _ small]
  exact ⟨⟨fit,typedForm _ _ a wf⟩,rfl⟩

theorem extensionRule : Rule (M:=M) 24 := by
  intro p c l r h
  theory_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  apply (rule25 ..).mpr
  simp only [dataAt,envWidth,e,seqAt,sideCons,sideZ,fm_all,fm_and,fm_imp,fm_eq,fm_mem,
    varNative,tm_set]
  exact ⟨allowedFit hs,rfl⟩

theorem liftedInd {a : M} (ok : Parsed .formula a) :
    fm (at3 fullLiftPR a Z O) = Checker.liftM Z O (fm a) := by
  change fm (Delayed.Inst.raised a) = _
  rw [Delayed.Inst.raised_at,liftFormulaPath _ _ _ ok,amount_cons,amount_empty,ite_eq_left rfl]
  rfl

theorem baseInstance {a : M} (ok : Parsed .formula a) :
    fm (eval fullSubPR (input4 a Z Z (tmWord (.num .zero)))) =
      substM Z Z (lit (Aperture.Graded.PrimitiveDescent.Walk.term (.num .zero))) (fm a) := by
  have h : Parsed .term (tmWord (.num .zero) : M) := parsedIndZeroTerm
  have e : Delayed.Numeric.level (tmWord (.num .zero) : M) = Z := by
    rw [Delayed.Numeric.level_eq,tmWord,fieldM_node1_0,ite_eq_left rfl]
  rw [subFormula h e ok,termLit]

theorem stepInstance {a : M} (ok : Parsed .formula a) :
    fm (eval fullSubPR (input4 (at3 fullLiftPR a Z O) Z Z (tmWord (.num (.succ (.var 0)))))) =
      substM Z Z (lit (Aperture.Graded.PrimitiveDescent.Walk.term (.num (.succ (.var 0)))))
        (Checker.liftM Z O (fm a)) := by
  have h : Parsed .term (tmWord (.num (.succ (.var 0))) : M) := parsedIndSuccSlotTerm
  have e : Delayed.Numeric.level (tmWord (.num (.succ (.var 0))) : M) = Z := Delayed.Inst.succ_level
  have g : Parsed .formula (at3 fullLiftPR a Z O) := Delayed.Inst.raised_parsed ok
  rw [subFormula h e g,termLit,liftedInd ok]

theorem inductionRule : Rule (M:=M) 25 := by
  intro p c l r h
  theory_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  have a : Parsed .formula (nth p 1) := h.args.1
  have fit := allowedFit hs
  apply (rule26 ..).mpr
  simp only [dataAt,envWidth,e,seqAt,sideCons,sideZ,fm_imp,fm_all,pushed _ _ fit,
    baseInstance a,show S (Z:M) = O from rfl,stepInstance a]
  exact ⟨⟨fit,typedForm _ _ a wf⟩,rfl⟩

#print axioms comprehensionRule
#print axioms extensionRule
#print axioms liftedInd
#print axioms inductionRule
end StockSponsor.PRA.Recode
