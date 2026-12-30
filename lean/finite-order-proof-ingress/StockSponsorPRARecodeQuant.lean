import StockSponsorPRARecodePlain
import OriginalSeedRecoder.Transport.ReviewQuant

/-!
**Search terms** · quantified proof rules | witnessed instances | eigenvariable premises | weak-base numerical checks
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

def allow (s c : M) := cond (S s ⊖ₚ size c) O Z

theorem allowE {k : Nat} (s c : PR k) (v : Fin k → M) :
    eval (allowed s c) v = allow (eval s v) (eval c v) := by
  rw [StockIndexedSourcePRTermCheck.allowed,chooseE,Aperture.PRA.subE,incE,incE,oneE,Equations.zero]; rfl

theorem allowedFit {s c : M} (h : allow s c = O) : s <ₚ size c := by
  by_cases e : S s ⊖ₚ size c = Z
  · exact e
  rw [allow,condNZ e] at h
  exact False.elim (oneNeZero h.symm)

theorem theorySeqE {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (StockIndexedSourcePRInferTheory.seqPR a b) v = seqM (eval a v) (eval b v) :=
  seqE _ _ _

theorem pickE {k : Nat} (a : PR k) (v : Fin k → M) :
    eval (pick a) v = Aperture.PRA.head (eval a v) := Delayed.read_head _ _

theorem suffixE {k : Nat} (a : PR k) (v : Fin k → M) :
    eval (suffix a) v = Aperture.PRA.tail (eval a v) := Delayed.read_tail _ _

theorem pushCtxE {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (one StockIndexedSourcePRContext.pushPR (pair a b)) v = bumped (eval a v) (eval b v) := by
  rw [oneE,pairE]; rfl

variable {j : Nat} {p c l r : M}

def v3 (p c l : M) := push p (push c (push l Fin.elim0))

theorem Inputs.quant (h : Inputs j p c l r) (lo : 19 ≤ j) (hi : j < 23) :
    row p c l r = eval (quantPR seqLiftPR seqWfPR fullSubPR) (v3 p c l) :=
  StockD4InferStrict.quantShape p c l r j h.tag h.nz lo hi

theorem Inputs.quantTag (h : Inputs j p c l r) :
    eval (srcTag (.proj 0)) (v3 p c l) = lit j := by
  change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) (v3 p c l) = _
  rw [StockD4LeafInfer.tag_eval,Equations.proj]
  exact (StockD4SourceHeight.tag_head _ h.nz).trans h.tag

theorem Inputs.quantField (h : Inputs j p c l r) (i : Nat) :
    eval (srcField (.proj 0) i) (v3 p c l) = nth p (i+1) := h.rawField (Equations.proj _ _) _

omit [Model M] [Ops M] in
theorem v31 (p c l : M) : v3 p c l 1 = c := rfl
omit [Model M] [Ops M] in
theorem v32 (p c l : M) : v3 p c l 2 = l := rfl

macro "quant_row " h:ident " as " e:ident : tactic => `(tactic|
  (have work := Inputs.quant $h (by decide) (by decide)
   unfold quantPR at work
   simp (config := {decide := true}) only [testTag,equalEval,Inputs.quantTag $h,const_model,
     StockStackGo.lit_eq,ite_true,ite_false] at work
   simp only [strict,equalEval,chooseE,allowE,pushCtxE,threeE,four_actual,theorySeqE,pushE,
     field_model,pickE,suffixE,src_two,twoE,Inputs.quantField $h,Nat.reduceAdd,incE,
     Equations.zero,Equations.proj,v31,v32] at work
   have $e := work))

theorem allLeft : Rule (M:=M) 19 := by
  intro p c l r h
  quant_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨has,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨nz,e⟩ := demand h.live e
  obtain ⟨head,e⟩ := onlyIf h.live e
  have ok : Parsed .formula (nth p 2) := h.args.2.1
  have term : Parsed .term (nth p 3) := h.args.2.2.1
  have fit := allowedFit hs
  have subEq := subFormula term (has_level _ _ _ has) ok
  apply (rule20 ..).mpr
  simp only [dataAt,fstPair,sndPair]
  rw [h.left (by decide) (by decide),envWidth,
    pushed _ _ fit,lSide,rSide,sideHead nz,sideTail nz,e,seqAt,sideCons,fm_all,head,subEq]
  exact ⟨⟨⟨fit,typedForm _ _ ok wf⟩,typedTerm term has⟩,Equations.nz _,sideNz nz,rfl,rfl⟩

theorem exRight : Rule (M:=M) 21 := by
  intro p c l r h
  quant_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨has,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨nz,e⟩ := demand h.live e
  obtain ⟨head,e⟩ := onlyIf h.live e
  have ok : Parsed .formula (nth p 2) := h.args.2.1
  have term : Parsed .term (nth p 3) := h.args.2.2.1
  have fit := allowedFit hs
  have subEq := subFormula term (has_level _ _ _ has) ok
  apply (rule22 ..).mpr
  simp only [dataAt,fstPair,sndPair]
  rw [h.left (by decide) (by decide),envWidth,
    pushed _ _ fit,lSide,rSide,sideHead nz,sideTail nz,e,seqAt,sideCons,fm_ex,head,subEq]
  exact ⟨⟨⟨fit,typedForm _ _ ok wf⟩,typedTerm term has⟩,Equations.nz _,sideNz nz,rfl,rfl⟩

theorem allRight : Rule (M:=M) 20 := by
  intro p c l r h
  quant_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨checked,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨sideEq,e⟩ := onlyIf h.live e
  have ok : Parsed .formula (nth p 2) := h.args.2.1
  have seq : Parsed .sequent (nth p 3) := h.args.2.2.1
  have fit := allowedFit hs
  have child := (h.lhs (by decide)).2
  rw [below,ite_eq_left (by decide),sideEq,seqAt,sideCons,(moveSeq seq _).1,(moveSeq seq _).2] at child
  apply (rule21 ..).mpr
  simp only [dataAt,fstPair,sndPair]
  rw [envWidth,pushed _ _ fit,e,seqAt,sideCons,fm_all]
  refine ⟨⟨⟨fit,typedForm _ _ ok wf⟩,clearSeq seq checked⟩,child,?_⟩
  rw [sides,fstPair,sndPair]; rfl

theorem exLeft : Rule (M:=M) 22 := by
  intro p c l r h
  quant_row h as e
  obtain ⟨hs,e⟩ := onlyIf h.live e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨checked,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨sideEq,e⟩ := onlyIf h.live e
  have ok : Parsed .formula (nth p 2) := h.args.2.1
  have seq : Parsed .sequent (nth p 3) := h.args.2.2.1
  have fit := allowedFit hs
  have child := (h.lhs (by decide)).2
  rw [below,ite_eq_left (by decide),sideEq,seqAt,sideCons,(moveSeq seq _).1,(moveSeq seq _).2] at child
  apply (rule23 ..).mpr
  simp only [dataAt,fstPair,sndPair]
  rw [envWidth,pushed _ _ fit,e,seqAt,sideCons,fm_ex]
  refine ⟨⟨⟨fit,typedForm _ _ ok wf⟩,clearSeq seq checked⟩,child,?_⟩
  rw [sides,fstPair,sndPair]; rfl

#print axioms allLeft
#print axioms exRight
#print axioms allRight
#print axioms exLeft
end StockSponsor.PRA.Recode
