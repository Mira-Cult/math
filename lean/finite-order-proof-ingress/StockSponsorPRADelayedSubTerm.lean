import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedShiftTm

/-!
**Search terms** · subTm | sorted original witness | rendering commutes with term substitution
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

theorem level_zero (w : M) (h : level w = Z) : fieldM w 0 = lit 0 := by
  rw [level_eq] at h
  split at h
  · assumption
  · exact False.elim (Equations.nz _ h)

theorem sub_set (a w b path t : M) (tag : fieldM a 0 = lit 1)
    (ht : S (fieldM a 1) = t) (ok : Parsed .term w) (h : at1 nominalScope b = O)
    (hw : level w = t) :
    term (subTm a t (amount t path) (at2 shiftTmPR w (amount t path))) (nest b path) =
      replaceName (term w b) b path t (fieldM a 2) := by
  have ne : fieldM a 0 ≠ lit 0 := by rw [tag]; exact lit_ne (by decide)
  rw [sub_tm,ite_eq_right ne,ite_eq_left ht]
  dsimp only [replaceName]
  split
  · rw [← hw,shifted_term _ _ _ ok h]
  by_cases z : fieldM a 2 ⊖ₚ amount t path = Z
  · rw [z,condZ,condZ,term_set_eval _ _ tag,ht]
  · rw [condNZ z,condNZ z,term_set_eval _ _ (fieldM_node2_0 ..),fieldM_node2_1,fieldM_node2_2,ht]

theorem opens_term (a b path s w : M) (ok : Parsed .term a)
    (hw : Parsed .term w) (h : at1 nominalScope b = O) (level_w : level w = s) :
    Opens (term w b) (depth path) (term a (nest (bindScope s b) path))
      (term (subTm a s (amount s path) (at2 shiftTmPR w (amount s path))) (nest b path)) := by
  rcases term_tag _ ok with t|t
  · rw [sub_tm,ite_eq_left t,term_numeric _ _ t]
    by_cases z : s = Z
    · rw [z] at level_w ⊢
      have e := level_zero w level_w
      rw [condZ,shift_tm,ite_eq_left e,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1,
        term_numeric _ _ (fieldM_node1_0 ..),fieldM_node1_1,term_numeric _ _ e]
      exact subst_num _ _ _ _ h
    · rw [condNZ z,term_numeric _ _ t]
      exact keep_num _ _ _ _ _ h z
  · by_cases eq : S (fieldM a 1) = s
    · rw [sub_set _ _ _ _ _ t eq hw h level_w,term_set_eval _ _ t,eq]
      exact opens_same _ _ _ _ _ h (stable_term _ _ hw h).2
    · have ne : fieldM a 0 ≠ lit 0 := by rw [t]; exact lit_ne (by decide)
      rw [sub_tm,ite_eq_right ne,ite_eq_right eq,term_set_eval _ _ t,term_set_eval _ _ t]
      exact opens_other _ _ _ _ _ _ h (Ne.symm eq)

#print axioms sub_set
#print axioms opens_term
end Numeric
end StockSponsor.PRA.Delayed
