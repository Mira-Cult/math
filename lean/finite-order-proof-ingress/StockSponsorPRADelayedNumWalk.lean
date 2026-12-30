import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedOpensAlgebra

/-!
**Search terms** · source numeral substitution | shiftNPR | numPR fold | model equations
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


theorem source_tag {k : Nat} (q : PR k) (g : Fin k → M) :
    eval (srcTag q) g = fieldM (eval q g) 0 := by
  rw [srcTag,oneE,oneE,predE,fE,Template.field_nth]
  rfl

theorem source_field {k : Nat} (q : PR k) (i : Nat) (g : Fin k → M) :
    eval (srcField q i) g = fieldM (eval q g) (i+1) := by
  by_cases e : eval q g = Z
  · rw [srcField,fieldE,oneE,oneE,predE,gE,e,predZ,sndZ,fieldM_Z,fieldM_Z]
  exact arg q i g e

theorem src_one {k : Nat} (q : PR k) (i : Nat) (g : Fin k → M) :
    eval (src1 i q) g = node1M i (eval q g) := by
  rw [src1,buildNode,incE,pairE,const_model,pushE,Equations.zero]; rfl

theorem src_two {k : Nat} (q r : PR k) (i : Nat) (g : Fin k → M) :
    eval (src2 i q r) g = node2M i (eval q g) (eval r g) := by
  rw [src2,buildNode,incE,pairE,const_model,pushE,pushE,Equations.zero]; rfl

theorem walk_zero (op : PR 2) (c : M) : at2 (numPR op) Z c = at2 op Z c := by
  rw [numPR,appendAt_eq]
  let tab := at2 (tableAt (numStep op)) Z c
  let g := push (Z : M) (push tab (push c Fin.elim0))
  have g0 : g 0 = Z := rfl
  have g2 : g 2 = c := rfl
  change eval (numStep op) g = _
  rw [numStep,testTag,equalEval,source_tag,Equations.proj,g0,fieldM_Z,const_model,
    lit_zero,ite_eq_left rfl,twoE,source_field,Equations.proj,Equations.proj,g0,g2,fieldM_Z]

theorem walk_step (op : PR 2) (w c : M) (nz : w ≠ Z) :
    let t := fieldM w 0
    let a := fieldM w 1
    let b := fieldM w 2
    let l := at2 (numPR op) a c
    let r := at2 (numPR op) b c
    at2 (numPR op) w c = if t = lit 0 then at2 op a c else if t = lit 1 then w
      else if t = lit 2 then node1M 2 l else if t = lit 3 then node2M 3 l r else node2M 4 l r := by
  intro t a b l r
  let tab := at2 (tableAt (numStep op)) w c
  let g := push w (push tab (push c Fin.elim0))
  have g0 : g 0 = w := rfl
  have g1 : g 1 = tab := rfl
  have g2 : g 2 = c := rfl
  have prior (i : Nat) : valAtM (w ⊖ₚ S (fieldM w i)) tab = at2 (numPR op) (fieldM w i) c :=
    priorM_tableAtM _ _ (fieldM_lt_any nz _)
  rw [numPR,appendAt_eq]
  change eval (numStep op) g = _
  unfold numStep
  simp only [testTag,equalEval,source_tag,const_model,twoE,src_one,src_two,priorE,source_field,
    Equations.proj,g0,g1,g2,prior]
  rfl

def numeral (b w : M) := number (oldPR numFrame) w (pairN Z b)

theorem num_empty (b : M) : numeral b Z = readName b Z Z := by
  rw [numeral,number_empty,old_name,numFrame,Rep_second_M,Rep_ofInput_M,sndPair]

theorem num_step (b w : M) (nz : w ≠ Z) :
    let t := fieldM w 0
    let a := fieldM w 1
    let l := numeral b a
    let r := numeral b (fieldM w 2)
    numeral b w = if t = lit 0 then readName b Z a else if t = lit 1 then eZeroM
      else if t = lit 2 then eSuccM l else if t = lit 3 then eAddM l r else eMulM l r := by
  unfold numeral
  rw [value_rec _ _ _ nz,old_name,numFrame,Rep_second_M,Rep_ofInput_M,sndPair]

theorem num_independent (b y : M) : ∀ w, number (oldPR numFrame) w (pairN y b) = numeral b w := by
  apply strongQF
  · unfold numeral number fieldM; pra_matrix
  intro w ih
  by_cases z : w = Z
  · rw [z,number_empty,num_empty,old_name,numFrame,Rep_second_M,Rep_ofInput_M,sndPair]
  rw [value_rec _ _ _ z,num_step _ _ z,old_name,ih _ (fieldM_lt_any z 1),
    ih _ (fieldM_lt_any z 2),numFrame,Rep_second_M,Rep_ofInput_M,sndPair]

theorem term_numeric (w b : M) (h : fieldM w 0 = lit 0) :
    term w b = numeral b (fieldM w 1) := by rw [term_num_eval _ _ h,num_independent]

#print axioms walk_step
#print axioms num_step
#print axioms term_numeric
end Numeric
end StockSponsor.PRA.Delayed
