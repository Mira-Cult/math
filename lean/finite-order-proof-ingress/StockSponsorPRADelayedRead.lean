import StockD4QuantNominalAtoms
import StockSponsorPRADelayedGuardOpen

/-!
**Search terms** · scope lookup | nominal atom | missing sort | de Bruijn default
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



abbrev sortId := Rep.ofInput (id : Z3Source.SortTy → Z3Source.SortTy)
def entries (b t : M) := rows sortId b t
def readName (b t i : M) :=
  let r := entries b t
  let y := at2 lookupPR i r
  cond y (ePM t (i ⊖ₚ at1 lenPR r)) (Aperture.PRA.P y)

theorem rows_exact (g : Rep u s) (b x : M) :
    rows g b x = entries b (at1 g.out.pr x) := by
  unfold entries rows
  congr 1
  apply StockD4GuardWidth.map_congr
  intro i
  rw [← StockPairRaw.pair_eta i,keep_eval,keep_eval,sortId,Rep_ofInput_M]

theorem read_eval {j : X → Nat} (f : Rep u l) (g : Rep u s) (i : Rep u j) (x : M) :
    at1 (f.Scope_names g i).out.pr x = readName (at1 f.out.pr x) (at1 g.out.pr x) (at1 i.out.pr x) := by
  rw [Rep.Scope_names,Rep_change_M]
  have fetch : at1 ((f.Scope_row g).get? i).out.pr x =
      at2 lookupPR (at1 i.out.pr x) (entries (at1 f.out.pr x) (at1 g.out.pr x)) := by
    rw [Rep.get?,Calc_combine_M,rows_eval,rows_exact]; rfl
  have size : at1 (f.Scope_row g).length.out.pr x =
      at1 lenPR (entries (at1 f.out.pr x) (at1 g.out.pr x)) := by
    unfold Rep.length Static.fromCalc
    rw [Calc_change_M,Calc_len_M,rows_eval,rows_exact]
  unfold readName
  unfold Rep.getD at1
  rw [chooseE,oneE,predE]
  unfold at1 at fetch
  rw [fetch]
  congr 1
  rw [← at1,Rep_E_p_M,level_val,diff_rep,size]
  rfl

theorem read_empty (s i : M) : readName Z s i = ePM s i := by
  dsimp only [readName]
  unfold entries rows
  rw [mapVec_Z,foldrM_Z,lookupPR_zero_list,condZ,lenPR_Z,subZ]

theorem read_skip (s t a b i : M) (ne : t ≠ s) :
    readName (consN (pairN t a) b) s i = readName b s i := by
  have h : entries (consN (pairN t a) b) s = entries b s := by
    unfold entries rows
    rw [mapVec_cons,foldrM_cons,merge_eval,keep_eval,sortId,Rep_ofInput_M,ite_eq_right ne,app_zero]
  unfold readName
  rw [h]

theorem read_head (s a b : M) : readName (consN (pairN s a) b) s Z = a := by
  dsimp only [readName]
  unfold entries
  rw [rows_cons _ _ _ _ _ (by rw [sortId,Rep_ofInput_M]),lookupPR_Z_cons,condS,predS]

theorem read_tail (s a b i : M) : readName (consN (pairN s a) b) s (S i) = readName b s i := by
  dsimp only [readName]
  unfold entries
  rw [rows_cons _ _ _ _ _ (by rw [sortId,Rep_ofInput_M]),lookupPR_S_cons,lenPR_cons,subSS]

#print axioms read_eval
#print axioms read_empty
#print axioms read_skip
#print axioms read_head
#print axioms read_tail
end Numeric
end StockSponsor.PRA.Delayed
