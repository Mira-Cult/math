import StockSponsorPRARecodeLiterals

/-!
**Search terms** · arithmetic theory schemas | sorted equality reflexivity and substitution | PA literals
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
open StockIndexedSourcePRScope (srcField srcTag testTag)
open StockIndexedSourcePRInferTheory (strict)
open StockIndexedSourcePRTermCheck (allowed)
open StockIndexedSourcePRInferQuant (quantPR pick suffix)
open StockModelOrderedCat (size)
open StockWordFields (field_model const_model)
open StockLegacyInitGate (equalEval)
open Delayed.Numeric (src_two src_three has_level)
open StockD4LeafInfer (four_actual)
open StockIndexedSourcePRLift (seqLiftPR fullLiftPR)
open StockIndexedSourcePRSeqWell (seqWfPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockIndexedSourcePRInferTheory (theoryPR iffPR extPR paPR var0PR)
open Delayed.Template (tmWord tm_eval)

def var0 (s : M) :=
  cond s (tmWord (.num (.var 0))) (node2M 1 (Aperture.PRA.P s) Z)

theorem varE {k : Nat} (s : PR k) (v : Fin k → M) :
    eval (var0PR s) v = var0 (eval s v) := by
  rw [var0PR,chooseE,tm_eval,src_two,oneE,predE,Equations.zero]; rfl

theorem varNative (s : M) : tm (var0 s) = pairN s Z := by
  rcases peel s with e|⟨t,rfl⟩
  · rw [e,var0,condZ,tmWord,Delayed.Template.numWord,tm_num,num_var,lit_zero,zeroPair,zeroPair]
  rw [var0,condS,predS,tm_set]

variable {j : Nat} {p c l r : M}

def v2 (p c : M) := push p (push c Fin.elim0)

theorem Inputs.theory (h : Inputs j p c l r) (lo : 23 ≤ j) :
    row p c l r = eval (theoryPR fullLiftPR fullSubPR) (v2 p c) := by
  unfold row localAll
  have tag := StockD4InferStrict.tag4 p c l r _ h.tag h.nz
  rw [StockD4InferStrict.compare _ j 19 _ _ _ tag,ite_eq_right (by omega : ¬ j < 19),
    StockD4InferStrict.compare _ j 23 _ _ _ tag,ite_eq_right (by omega : ¬ j < 23),
    twoE,Equations.proj,Equations.proj]
  rfl

theorem Inputs.theoryTag (h : Inputs j p c l r) :
    eval (srcTag (.proj 0)) (v2 p c) = lit j := by
  change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) (v2 p c) = _
  rw [StockD4LeafInfer.tag_eval,Equations.proj]
  exact (StockD4SourceHeight.tag_head _ h.nz).trans h.tag

theorem Inputs.theoryField (h : Inputs j p c l r) (i : Nat) :
    eval (srcField (.proj 0) i) (v2 p c) = nth p (i+1) := h.rawField (Equations.proj _ _) _

omit [Model M] [Ops M] in
theorem v21 (p c : M) : v2 p c 1 = c := rfl

theorem theoryThree {k : Nat} (a b d : PR k) (t : Nat) (v : Fin k → M) :
    eval (StockIndexedSourcePRInferTheory.src3 t a b d) v =
      node3M t (eval a v) (eval b v) (eval d v) := src_three ..

macro "theory_row " h:ident " as " e:ident : tactic => `(tactic|
  (have work := Inputs.theory $h (by decide)
   unfold theoryPR at work
   simp (config := {decide := true}) only [testTag,equalEval,Inputs.theoryTag $h,const_model,
     StockStackGo.lit_eq,ite_true,ite_false] at work
   simp only [strict,equalEval,StockIndexedSourcePRInferTheory.right,allowE,pushCtxE,threeE,
     four_actual,theorySeqE,pushE,tm_eval,extPR,iffPR,varE,src_two,theoryThree,twoE,
     Inputs.theoryField $h,Nat.reduceAdd,incE,Equations.zero,Equations.proj,v21] at work
   have $e := work))

theorem refl : Rule (M:=M) 26 := by
  intro p c l r h
  theory_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨has,e⟩ := onlyIf h.live e
  have ok : Parsed .term (nth p 2) := h.args.2.1
  apply (rule27 ..).mpr
  simp only [dataAt,fstPair,sndPair,envWidth,e,seqAt,sideCons,sideZ,fm_eq]
  exact ⟨⟨allowedFit hs,typedTerm ok has⟩,rfl⟩

theorem equalitySubst : Rule (M:=M) 27 := by
  intro p c l r h
  theory_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨ha,e⟩ := onlyIf h.live e
  obtain ⟨hb,e⟩ := onlyIf h.live e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  have a : Parsed .term (nth p 2) := h.args.2.1
  have b : Parsed .term (nth p 3) := h.args.2.2.1
  have f : Parsed .formula (nth p 4) := h.args.2.2.2.1
  have fit := allowedFit hs
  apply (rule28 ..).mpr
  simp only [dataAt,fstPair,sndPair,envWidth,e,seqAt,sideCons,sideZ,fm_eq,pushed _ _ fit,
    subFormula a (has_level _ _ _ ha) f,subFormula b (has_level _ _ _ hb) f]
  exact ⟨⟨⟨⟨fit,typedTerm a ha⟩,typedTerm b hb⟩,typedForm _ _ f wf⟩,rfl⟩

theorem arithmetic : Rule (M:=M) 28 := by
  intro p c l r h
  theory_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  have low : nth p 1 <ₚ lit 6 := h.args.1
  have chosen := paLit (srcField (.proj 0) 0) (v2 p c) (by rw [h.theoryField];exact low)
  rw [h.theoryField] at chosen
  apply (rule29 ..).mpr
  rw [envWidth,e,seqAt,sideCons,sideZ,chosen]
  exact ⟨allowedFit hs,rfl⟩

#print axioms varNative
#print axioms refl
#print axioms equalitySubst
#print axioms arithmetic
end StockSponsor.PRA.Recode
