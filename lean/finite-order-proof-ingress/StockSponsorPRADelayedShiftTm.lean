import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedSubNum

/-!
**Search terms** · termHasPR | substituted set variable | shifted_term typed witness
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

def level (w : M) := at1 (levelPR (.proj 0)) w

theorem level_eval {k : Nat} (q : PR k) (g : Fin k → M) :
    eval (levelPR q) g = level (eval q g) := by
  unfold level at1 levelPR testTag
  simp only [const_model,equalEval,source_tag,source_field,incE,Equations.zero,Equations.proj]
  rfl

theorem has_level (w s c : M) (h : at3 termHasPR w s c = O) : level w = s := by
  let v := push w (push s (push c Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = s := rfl
  change eval termHasPR v = O at h
  unfold termHasPR at h
  rw [equalEval,Equations.proj,v1,Equations.zero] at h
  split at h
  · rename_i e
    rw [level_eval,Equations.proj,v0] at e
    exact e
  · exact False.elim (Equations.nz _ h.symm)

theorem level_eq (w : M) :
    level w = if fieldM w 0 = lit 0 then Z else S (fieldM w 1) := by
  unfold level at1 levelPR testTag
  rw [equalEval,source_tag,incE,source_field,Equations.zero,Equations.proj,const_model]
  rfl

theorem shift_tm (w k : M) :
    at2 shiftTmPR w k = if fieldM w 0 = lit 0 then node1M 0 (at2 shiftNPR (fieldM w 1) k)
      else node2M 1 (fieldM w 1) (fieldM w 2 ⊕ₚ k) := by
  unfold at2 shiftTmPR testTag
  simp only [equalEval,source_tag,source_field,src_one,src_two,const_model,twoE,addE,Equations.proj]
  rfl

theorem shifted_term (w b path : M) (ok : Parsed .term w) (h : at1 nominalScope b = O) :
    term (at2 shiftTmPR w (amount (level w) path)) (nest b path) = term w b := by
  rw [shift_tm,level_eq]
  rcases term_tag _ ok with t|t
  · rw [ite_eq_left t,ite_eq_left t,term_numeric _ _ (fieldM_node1_0 ..),
      fieldM_node1_1,shift_num _ _ _ h,term_numeric _ _ t]
  · have ne : fieldM w 0 ≠ lit 0 := by rw [t]; exact lit_ne (by decide)
    rw [ite_eq_right ne,ite_eq_right ne,term_set_eval _ _ (fieldM_node2_0 ..),fieldM_node2_1,
      fieldM_node2_2,outer,raised_name _ _ _ _ h,term_set_eval _ _ t]

def subTm (a s k w : M) := eval termSubPR (push a (push s (push k (push w Fin.elim0))))

theorem sub_tm (a s k w : M) :
    let q := fieldM a 1
    let i := fieldM a 2
    subTm a s k w =
      if fieldM a 0 = lit 0 then
        cond s (if fieldM w 0 = lit 0 then
          node1M 0 (at2 substNPR q (pairN k (fieldM w 1))) else a) a
      else if S q = s then
        if i = k then w else cond (i ⊖ₚ k) a (node2M 1 q (Aperture.PRA.P i))
      else a := by
  unfold subTm termSubPR termStep
  simp only [testTag,equalEval,source_tag,source_field,src_one,src_two,const_model,twoE,
    oneE,predE,pairE,incE,chooseE,subE,Equations.proj]
  rfl

#print axioms has_level
#print axioms shifted_term
#print axioms sub_tm
end Numeric
end StockSponsor.PRA.Delayed
