import StockSponsorPRADelayedTerm

/-!
**Search terms** · E.up arithmetic fragment | appendAt shiftStep | guarded number translation
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static (shiftStep)
open StockIndexedUnifiedPRRawPlug (plugStep)
private theorem unaryE_M (tag : Nat) (x : PR 3) (v : Fin 3 → M) :
    eval (StockIndexedUnifiedPRArithmetic.unary tag x) v = node1M tag (eval x v) := by
  unfold StockIndexedUnifiedPRArithmetic.unary
  simp only [push_model, const_model, Equations.zero]; rfl

private theorem node2E_M (tag : Nat) (x y : PR 3) (v : Fin 3 → M) :
    eval (StockIndexedUnifiedPRPaintThin.node2 tag x y) v = node2M tag (eval x v) (eval y v) := by
  unfold StockIndexedUnifiedPRPaintThin.node2 StockIndexedUnifiedPRPaintThin.vector2
  simp only [push_model, const_model, Equations.zero]; rfl


-- Same prior-table argument as plugM_rec. Here the recursive calls run
-- shiftStep, and an arithmetic term never changes the binder depth.
theorem lift_rec (w : M) (tag : lit 2 ≤ₚ fieldM w 0) :
    let t := fieldM w 0
    let a := liftSlot (fieldM w 1)
    let b := liftSlot (fieldM w 2)
    liftSlot w =
      if t = lit 3 then eSuccM a else if t = lit 4 then eAddM a b
      else if t = lit 5 then eMulM a b else if t = lit 6 then
        eAbsM (fieldM w 1) (at2 (appendAt shiftStep) (pairN (fieldM w 2) O) Z)
      else if t = lit 8 then eEqM a b else if t = lit 9 then eApM a b
      else if t = lit 10 then eNegM a else if t = lit 11 then eConjM a b else if t = lit 12 then
        eAllM (fieldM w 1) (at2 (appendAt shiftStep) (pairN (fieldM w 2) O) Z)
      else w := by
  intro t a b
  have miss : t ≠ lit 1 := by
    intro e
    have lt : (lit 1 : M) <ₚ t := tag
    rw [e] at lt
    exact notLT _ lt
  let tb := at2 (tableAt shiftStep) (pairN w Z) Z
  have eq : liftSlot w = at3 plugStep (pairN w Z) tb Z := by
    rw [liftSlot,appendAt_eq]
    change at3 shiftStep (pairN w Z) tb Z = _
    unfold at3 shiftStep
    have z : push (pairN w Z) (push tb (push (Z : M) Fin.elim0)) 0 = pairN w Z := rfl
    rw [matchTagMiss _ _ _ _ _ (by rw [oneE,Equations.proj,z,fE,fstPair]; exact miss),
      threeE,Equations.proj,Equations.proj,Equations.zero]
    rfl
  rw [eq]
  have ⟨sa,sb⟩ := fieldM_slack_M tag
  have small (y : M) (h : S y <ₚ w) (d : M) (hd : d ≤ₚ O) :
      valAtM (pairN w Z ⊖ₚ S (pairN y d)) tb = at2 (appendAt shiftStep) (pairN y d) Z := by
    apply priorM_tableAtM
    have lt := combinedKey_M (d:=Z) h hd
    rwa [addZero] at lt
  unfold at3 plugStep
  have h0 : push (pairN w Z) (push tb (push (Z : M) Fin.elim0)) 0 = pairN w Z := rfl
  have h1 : push (pairN w Z) (push tb (push (Z : M) Fin.elim0)) 1 = tb := rfl
  simp only [pMatchIte,unaryE_M,node2E_M,pairE,incE,oneE,priorE,fieldE,Equations.proj,
    h0,h1,fE,gE,fstPair,sndPair,small _ sa Z (leZ _),small _ sb Z (leZ _),
    small _ sb (S Z) (leR _)]
  rw [ite_eq_right miss]
  rfl

set_option linter.unusedSimpArgs false in
theorem lift_num (a : NumTm) :
    let ν := fun i => node1M 1 (lit i : M)
    let μ := fun i => node1M 1 (S (lit i) : M)
    liftSlot (readNum ν a) = readNum μ a := by
  intro ν μ
  induction a
  case var i => exact lift_slot _
  all_goals rw [readNum,readNum,lift_rec _ (by
    first | rw [eZeroM,fieldM_node0_0] | rw [eSuccM,fieldM_node1_0]
          | rw [eAddM,fieldM_node2_0] | rw [eMulM,fieldM_node2_0]
    exact Template.lit_le (by decide))]
  all_goals simp_all (config := {decide := true}) only [eZeroM,eSuccM,eAddM,eMulM,fieldM_node0_0,
    fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false]

#print axioms lift_rec
#print axioms lift_num
end Numeric
end StockSponsor.PRA.Delayed
