import StockSponsorPRARecodeInductionStep
import StockSponsorPRADelayedStructuralInfer
import OriginalSeedRecoder.Transport.ReviewStructural
import OriginalSeedRecoder.Transport.ReviewLogical

/-!
**Search terms** · head inversion | comparison of ordered sides | checker local equation | original variable slots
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
open StockIndexedSourcePRInferLocal (localPR orRefuse wfGuard seqPR sourceUnary sourceBinary)
open StockIndexedSourcePRScope (srcField srcTag testTag)
open StockWordFields (field_model const_model)
open StockLegacyInitGate (equalEval)
open StockD4InferStrict (plainShape tag4)
open Delayed (read_head read_tail)
attribute [local instance] Classical.propDecidable

omit [Model M] in
theorem onlyIf {a y : M} {b : Prop} [Decidable b] (live : a ≠ Z)
    (e : a = if b then y else Z) : b ∧ a = y := by
  by_cases h : b
  · rw [ite_eq_left h] at e; exact ⟨h,e⟩
  rw [ite_eq_right h] at e; exact False.elim (live e)

theorem demand {a x y : M} (live : a ≠ Z) (e : a = cond x Z y) : x ≠ Z ∧ a = y := by
  by_cases h : x = Z
  · rw [h,condZ] at e; exact False.elim (live e)
  rw [condNZ h] at e; exact ⟨h,e⟩

theorem sideNz {l : M} (h : l ≠ Z) : side l ≠ Z := by
  rw [← StockPairRaw.cons_eta l h,sideCons]; exact Equations.nz _

theorem sideHead {l : M} (h : l ≠ Z) :
    Aperture.PRA.head (side l) = fm (Aperture.PRA.head l) := by
  rw [← StockPairRaw.cons_eta l h,sideCons,headCons,headCons]

theorem sideTail {l : M} (h : l ≠ Z) : Aperture.PRA.tail (side l) = side (Aperture.PRA.tail l) := by
  rw [← StockPairRaw.cons_eta l h,sideCons,tailCons,tailCons]

theorem lSide (x : M) : L (S (sq x)) = side (nth x 0) := by rw [L,predS,sides,fstPair]
theorem rSide (x : M) : R (S (sq x)) = side (nth x 1) := by rw [R,predS,sides,sndPair]

theorem seqE {k : Nat} (x y : PR k) (v : Fin k → M) :
    eval (StockIndexedSourcePRInferLocal.seqPR x y) v = seqM (eval x v) (eval y v) := by
  rw [StockIndexedSourcePRInferLocal.seqPR,pushE,pushE,Equations.zero];rfl

theorem unaryE {k : Nat} (t : Nat) (x : PR k) (v : Fin k → M) :
    eval (sourceUnary t x) v = node1M t (eval x v) := by
  rw [sourceUnary,StockIndexedSourcePRInferLocal.fCons,incE,pairE,const_model,pushE,Equations.zero];rfl

theorem binaryE {k : Nat} (t : Nat) (x y : PR k) (v : Fin k → M) :
    eval (sourceBinary t x y) v = node2M t (eval x v) (eval y v) := by
  rw [sourceBinary,StockIndexedSourcePRInferLocal.fCons,incE,pairE,const_model,seqE];rfl

variable {j : Nat} {p c l r : M}

theorem Inputs.rawField (h : Inputs j p c l r) {k : Nat} {v : Fin k → M}
    {u : PR k} (e : eval u v = p) (i : Nat) : eval (srcField u i) v = nth p (i+1) := by
  change eval (StockIndexedSourcePRBounds.srcField u i) v = _
  rw [StockD4SourceHeight.field_raw _ _ _ (by rw [e];exact h.nz),e]

theorem Inputs.plain (h : Inputs j p c l r) (b : j < 19) :
    row p c l r = eval localPR (input4 p c l r) :=
  plainShape p c l r j h.tag h.nz b

theorem Inputs.plainTag (h : Inputs j p c l r) :
    eval (srcTag (.proj 0)) (input4 p c l r) = lit j := tag4 p c l r _ h.tag h.nz

theorem Inputs.plainField (h : Inputs j p c l r) (i : Nat) :
    eval (srcField (.proj 0) i) (input4 p c l r) = nth p (i+1) :=
  h.rawField (Equations.proj _ _) _

omit [Model M] in
theorem Inputs.left (h : Inputs j p c l r) (need : StockD4SourceHeight.left j ≠ none)
    (plain : j ≠ 20 ∧ j ≠ 22) :
    infer (env c) (kid p (StockD4SourceHeight.left j)) = S (sq l) := by
  have x := (h.lhs need).2
  rwa [below,ite_eq_right (by omega)] at x

omit [Model M] in
theorem Inputs.right (h : Inputs j p c l r) (need : StockD4SourceHeight.right j ≠ none)
    (plain : j ≠ 20 ∧ j ≠ 22) :
    infer (env c) (kid p (StockD4SourceHeight.right j)) = S (sq r) := by
  have x := (h.rhs need).2
  rwa [below,ite_eq_right (by omega)] at x

omit [Model M] [Ops M] in
theorem i0 (p c l r : M) : input4 p c l r 0 = p := rfl
omit [Model M] [Ops M] in
theorem i1 (p c l r : M) : input4 p c l r 1 = c := rfl
omit [Model M] [Ops M] in
theorem i2 (p c l r : M) : input4 p c l r 2 = l := rfl
omit [Model M] [Ops M] in
theorem i3 (p c l r : M) : input4 p c l r 3 = r := rfl

macro "plain_row " h:ident " as " e:ident : tactic => `(tactic|
  (have work := Inputs.plain $h (by decide)
   unfold localPR at work
   simp (config := {decide := true}) only [testTag,equalEval,Inputs.plainTag $h,const_model,
     StockStackGo.lit_eq,ite_true,ite_false] at work
   simp only [wfGuard,orRefuse,equalEval,chooseE,seqE,unaryE,binaryE,pushE,field_model,
     read_head,read_tail,twoE,Inputs.plainField $h,Nat.reduceAdd,oneE,predE,incE,pairE,
     Equations.zero,Equations.proj,i0,i1,i2,i3,const_model] at work
   have $e := work))

theorem identity : Rule (M:=M) 0 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨wf,eq⟩ := onlyIf h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  rw [eq,seqAt,sideCons,sideZ]
  exact (rule1 ..).mpr ⟨typedForm _ _ ok wf,rfl⟩

#print axioms identity
end StockSponsor.PRA.Recode
