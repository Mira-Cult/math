import StockSponsorPRARecodeEigenSides
import StockSponsorPRARecodeSubFormula
import StockD4SourceDownEigen
import StockD4SourceAsked

/-!
**Search terms** · recoding preserves inference | pair of scoped children | arbitrary-model quantifier-free induction | 29 local rules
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

open StockIndexedSourcePRRoute (childPtr nextCtx)
open StockD4SourceHeight (chosen holds)
open StockD4InferChildEquation (childTable)
open StockD4LeafInfer (roh)
open StockIndexedSourcePRInferRoot (wholeInfer)
open StockModelSourceGrammar (cannot_zero)
attribute [local instance] Classical.propDecidable

def raw (p c : M) := at1 wholeInfer (roh p c)
def row (p c l r : M) := eval localAll (input4 p c l r)
def below (j : Nat) (p c : M) := if j = 20 ∨ j = 22 then bumped c (nth p 1) else c

def Read (p c l : M) (o : Option Nat) :=
  o ≠ none → l ≠ Z ∧ infer (env c) (kid p o) = S (sq l)

structure Inputs (j : Nat) (p c l r : M) : Prop where
  nz : p ≠ Z
  tag : Aperture.PRA.head p = lit j
  args : Slots p 1 (operands j)
  live : row p c l r ≠ Z
  lhs : Read p (below j p c) l (left j)
  rhs : Read p (below j p c) r (right j)

def Rule (j : Nat) : Prop :=
  ∀ p c l r : M, Inputs j p c l r →
    infer (env c) (nodeN (lit (j+1)) (dataAt j p) (kid p (left j)) (kid p (right j))) =
      S (sq (row p c l r))

def Correct (p c : M) : Prop :=
  Parsed .proof p → raw p c ≠ Z → infer (env c) (pf p) = S (sq (raw p c))

def follow (p c a : M) := pairN (at2 childPtr p a) (at2 nextCtx p c)

theorem ctxBelow {p c : M} {j : Nat} (nz : p ≠ Z) (tag : Aperture.PRA.head p = lit j) :
    at2 nextCtx p c = below j p c := by
  unfold below
  split
  · rename_i e; exact StockD4SourceDownEigen.nextCtx_exact p c j tag nz e
  · rename_i e; exact StockD4SourceAsked.same_ctx p c j tag nz (by omega)

theorem premise {p c : M} {j : Nat} (ok : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit j) (bound : j < 29) (live : raw p c ≠ Z)
    (b : Bool) (a : M) (ha : a = if b then O else Z)
    (ih : F (follow p c a) <ₚ p → Correct (F (follow p c a)) (G (follow p c a))) :
    Read p (below j p c) (at3 childTable p c a) (chosen j b) := by
  intro need
  have bit : a = Z ∨ a = O := by cases b <;> simp [ha]
  have h : at3 childTable p c a ≠ Z := by
    refine StockD4InferStrict.demanded p c Z a j bound tag ok bit ?_ ?_
    · cases b
      · rw [ha,ite_eq_left (by rfl)]; exact need
      · rw [ha,ite_eq_left rfl,ite_eq_right oneNeZero]; exact need
    rw [StockModelCutRootSequent.infer_model]
    exact live
  refine ⟨h,?_⟩
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ ok)
  have ptr := StockD4SourceHeight.pointer p j tag nz b
  rw [← ha] at ptr
  have useSlot : holds (operands j) (chosen j b) := by
    have cat := childCatalog ⟨j,bound⟩
    cases b
    · exact cat.1
    · exact cat.2.1
  cases e : chosen j b with
  | none => exact False.elim (need e)
  | some k =>
    rw [e] at ptr useSlot
    change at2 childPtr p a = nth p k at ptr
    have child := childParsed (fieldsOf ok tag) useSlot
    have alive : nth p k ≠ Z := fun q => cannot_zero (q ▸ child)
    have eq : at3 childTable p c a = raw (nth p k) (below j p c) := by
      rw [StockD4InferChildEquation.child_eval,StockD4SourceHeight.state_model,ptr,
        condNZ alive,condS,predS,fstPair,sndPair,ctxBelow nz tag]
      rfl
    unfold follow at ih
    rw [fstPair,sndPair,ptr,ctxBelow nz tag] at ih
    rw [eq] at h ⊢
    exact ih (fieldSmall nz k) child h

theorem preserveBy (rules : ∀ j, j < 29 → Rule (M:=M) j) (p c : M) : Correct p c := by
  let good := fun u : M => Correct (F u) (G u)
  let turn := fun a (u : M) => follow (F u) (G u) a
  have all : ∀ u, good u := by
    refine Delayed.binaryQF good F (turn Z) (turn O) ?_ ?_ ?_ ?_ ?_
    · unfold good Correct Parsed raw roh infer Printer.visit pf sq env StockModelOrderedCat.size
        consN pairN tri F G
      pra_matrix
    · unfold F; pra_matrix
    · unfold turn follow F G pairN tri; pra_matrix
    · unfold turn follow F G pairN tri; pra_matrix
    intro w l r ok h
    obtain ⟨j,tag,b⟩ := tagOf ok
    have nz : F w ≠ Z := fun e => cannot_zero (e ▸ ok)
    have eq := StockD4InferChildEquation.whole (F w) (G w) ok
    rw [pfAt nz tag b,raw,eq]
    exact rules j b _ _ _ _ ⟨nz,tag,fieldsOf ok tag,(fun z => h (eq.trans z)),
      premise ok tag b h false Z rfl l,premise ok tag b h true O rfl r⟩
  have z := all (pairN p c)
  unfold good at z
  rw [fstPair,sndPair] at z
  exact z

#print axioms premise
#print axioms preserveBy
end StockSponsor.PRA.Recode
