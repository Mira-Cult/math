import StockD4QuantNominalAtoms
import StockSponsorPRADelayedPlug

/-!
**Search terms** · closed formula codes | binder depth | parameter-free equality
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



def Safe (d a : M) := wfEM a = O ∧ closedEM a d = O

variable {d x y : M}

theorem Safe.mono (h : Safe d x) {e : M} (le : d ≤ₚ e) : Safe e x :=
  ⟨h.1,closedEM_mono le h.2⟩

theorem Safe.plug (h : Safe d x) (v : M) : plugM v d x = x :=
  plugM_of_closed_wf h.1 h.2

set_option linter.unusedSimpArgs false

theorem safe_slot {i : M} (lt : i <ₚ d) : Safe d (node1M 1 i) := by
  unfold Safe
  rw [wfEM_rec,closedEM_rec]
  simp (config := {decide := true}) only [fieldM_node1_0,fieldM_node1_1,StockStackGo.lit_eq,
    ite_true,ite_false,lt,and_self]

theorem safe_p (d s i : M) : Safe d (ePM s i) := by
  unfold Safe
  rw [wfEM_rec,closedEM_p]
  simp (config := {decide := true}) only [ePM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false,and_self]

theorem Safe.succ (h : Safe d x) : Safe d (eSuccM x) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eSuccM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,and_self]
  · rw [closedEM_succ]; exact h.2

theorem Safe.add (h : Safe d x) (g : Safe d y) : Safe d (eAddM x y) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eAddM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,g.1,and_self]
  · exact (closedEM_add ..).mpr ⟨h.2,g.2⟩

theorem Safe.mul (h : Safe d x) (g : Safe d y) : Safe d (eMulM x y) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eMulM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,g.1,and_self]
  · exact (closedEM_mul ..).mpr ⟨h.2,g.2⟩

theorem Safe.eq (h : Safe d x) (g : Safe d y) : Safe d (eEqM x y) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eEqM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,g.1,and_self]
  · exact (closedEM_eq ..).mpr ⟨h.2,g.2⟩

theorem Safe.ap (h : Safe d x) (g : Safe d y) : Safe d (eApM x y) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eApM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,g.1,and_self]
  · exact (closedEM_ap ..).mpr ⟨h.2,g.2⟩

theorem Safe.neg (h : Safe d x) : Safe d (eNegM x) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eNegM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,and_self]
  · rw [closedEM_neg]; exact h.2

theorem Safe.conj (h : Safe d x) (g : Safe d y) : Safe d (eConjM x y) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eConjM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,g.1,and_self]
  · exact (closedEM_conj ..).mpr ⟨h.2,g.2⟩

theorem Safe.all (h : Safe (S d) x) (s : M) : Safe d (eAllM s x) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eAllM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,and_self]
  · rw [closedEM_all]; exact h.2

theorem Safe.abs (h : Safe (S d) x) (s : M) : Safe d (eAbsM s x) := by
  refine ⟨?_,?_⟩
  · rw [wfEM_rec]
    simp (config := {decide := true}) only [eAbsM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
      fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.1,and_self]
  · rw [closedEM_abs]; exact h.2

theorem Safe.arr (h : Safe d x) (g : Safe d y) : Safe d (arrM x y) :=
  (h.conj g.neg).neg

theorem Safe.iff (h : Safe d x) (g : Safe d y) : Safe d (iffM x y) :=
  (h.arr g).conj (g.arr h)

theorem safe_literal (i k : Nat) (h : i < k) : Safe (lit k : M) (slot i) :=
  safe_slot (Template.lit_le h)

#print axioms safe_literal
#print axioms Safe.iff
#print axioms Safe.plug
end Numeric
end StockSponsor.PRA.Delayed
