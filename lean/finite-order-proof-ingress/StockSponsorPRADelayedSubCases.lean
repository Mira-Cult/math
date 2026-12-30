import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedFormInduct

/-!
**Search terms** · fullSubPR equations | quantified body under sorted scope | table lookup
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

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)



open StockD4NominalSourceLegal (nominalScope)


open StockIndexedSourcePRNumTransform (numPR numStep src1 src2 buildNode shiftNPR substNPR substNVar shiftTmPR)


open StockIndexedSourcePRSubst (termSubPR termStep)
open StockIndexedSourcePRScope (levelPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockModelSourceGrammar (Parsed)

open StockIndexedSourcePRSubst (fullSubPR fstep src3)

theorem fetch_under (s w p t x : M) (j : Nat) (lo : 2 ≤ j) (ok : Parsed .formula x) :
    fetch s w (node2M j t x) (amount s p) x
      (if s = t then S (amount s p) else amount s p) = subAt s w x (amount s (consN t p)) := by
  have nz : x ≠ Z := fun e => StockModelSourceGrammar.syntax_nonzero .formula (by decide) (e ▸ ok)
  have lt : S x <ₚ node2M j t x := by
    have gap := (fieldM_slack_M (w:=node2M j t x) (by rw [fieldM_node2_0]; exact Template.lit_le lo)).2
    rw [fieldM_node2_2] at gap
    exact gap
  rw [amount_cons,show (t = s) = (s = t) from propext eq_comm]
  apply fetch_lt
  split
  · exact key_under lt nz _
  · exact key_lt (leTrans (leStep _) lt) _

theorem fetch_old (s w a k : M) (j : Nat) (nz : a ≠ Z) :
    fetch s w a k (fieldM a j) k = subAt s w (fieldM a j) k :=
  fetch_lt _ _ _ _ _ _ (key_lt (fieldM_lt_any nz _) _)

set_option linter.unusedSimpArgs false

theorem render_bottom (b : M) : render (node0M 0) b = eBotM := by
  have e : (node0M 0 : M) = lit StockD4LeafInfer.botCode := by
    rw [node0M,consN,pairN,lit_zero,addZ,addZ,triZ]
    rfl
  rw [e]
  exact StockD4BotRender.exact _

theorem case0 (s w p : M) (hw : level w = s) :
    subAt s w (node0M 0) (amount s p) =
      node0M 0 := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node0_0,StockStackGo.lit_eq,ite_true,ite_false]

theorem case1 (s w p x y z : M) (hw : level w = s) :
    subAt s w (node3M 1 x y z) (amount s p) =
      node3M 1 x (subTm y s (amount s p) (at2 shiftTmPR w (amount s p)))
        (subTm z s (amount s p) (at2 shiftTmPR w (amount s p))) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node3_0,StockStackGo.lit_eq,ite_true,ite_false]
  rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem case2 (s w p x y z : M) (hw : level w = s) :
    subAt s w (node3M 2 x y z) (amount s p) =
      node3M 2 x (subTm y s (amount s p) (at2 shiftTmPR w (amount s p)))
        (subTm z s (amount s p) (at2 shiftTmPR w (amount s p))) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node3_0,StockStackGo.lit_eq,ite_true,ite_false]
  rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem case3 (s w p x : M) (hw : level w = s) :
    subAt s w (node1M 3 x) (amount s p) =
      node1M 3 (subAt s w x (amount s p)) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node1_0,StockStackGo.lit_eq,ite_true,ite_false]
  have nz : node1M 3 x ≠ Z := Equations.nz _
  rw [fetch_old _ _ _ _ 1 nz,fieldM_node1_1]

theorem case4 (s w p x y : M) (hw : level w = s) :
    subAt s w (node2M 4 x y) (amount s p) =
      node2M 4 (subAt s w x (amount s p)) (subAt s w y (amount s p)) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node2_0,StockStackGo.lit_eq,ite_true,ite_false]
  have nz : node2M 4 x y ≠ Z := Equations.nz _
  rw [fetch_old _ _ _ _ 1 nz,fetch_old _ _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2]

theorem case5 (s w p x y : M) (hw : level w = s) :
    subAt s w (node2M 5 x y) (amount s p) =
      node2M 5 (subAt s w x (amount s p)) (subAt s w y (amount s p)) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node2_0,StockStackGo.lit_eq,ite_true,ite_false]
  have nz : node2M 5 x y ≠ Z := Equations.nz _
  rw [fetch_old _ _ _ _ 1 nz,fetch_old _ _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2]

theorem case6 (s w p x y : M) (hw : level w = s) :
    subAt s w (node2M 6 x y) (amount s p) =
      node2M 6 (subAt s w x (amount s p)) (subAt s w y (amount s p)) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node2_0,StockStackGo.lit_eq,ite_true,ite_false]
  have nz : node2M 6 x y ≠ Z := Equations.nz _
  rw [fetch_old _ _ _ _ 1 nz,fetch_old _ _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2]

theorem case7 (s w p x y : M) (hw : level w = s) (ok : Parsed .formula y) :
    subAt s w (node2M 7 x y) (amount s p) =
      node2M 7 x (subAt s w y (amount s (consN x p))) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node2_0,StockStackGo.lit_eq,ite_true,ite_false]
  rw [fieldM_node2_1,fieldM_node2_2,fetch_under _ _ _ _ _ _ (by decide) ok]

theorem case8 (s w p x y : M) (hw : level w = s) (ok : Parsed .formula y) :
    subAt s w (node2M 8 x y) (amount s p) =
      node2M 8 x (subAt s w y (amount s (consN x p))) := by
  rw [sub_step _ _ _ _ hw]
  simp (config := {decide := true}) only [fieldM_node2_0,StockStackGo.lit_eq,ite_true,ite_false]
  rw [fieldM_node2_1,fieldM_node2_2,fetch_under _ _ _ _ _ _ (by decide) ok]

#print axioms fetch_under
#print axioms case7
#print axioms case8
end Numeric
end StockSponsor.PRA.Delayed
