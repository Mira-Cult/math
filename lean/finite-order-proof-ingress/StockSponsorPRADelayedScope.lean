import StockSponsorPRADelayedNames

/-!
**Search terms** · binder opening | slot shift | named scope prefix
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

open Static (shiftStep replacement)
open StockIndexedUnifiedPRArithmetic (unary)

theorem replaceZero (i : M) : at3 Static.replacement Z i Z = node1M 1 (S i) := by
  unfold at3 Static.replacement
  rw [ltIfFalse _ _ _ _ _ (by rw [Equations.proj,Equations.proj]; exact leZ _),
    chooseE,Equations.proj]
  have z : push Z (push i (push Z Fin.elim0)) 0 = Z := rfl
  rw [z,condZ]
  dsimp only [StockIndexedUnifiedPRArithmetic.unary]
  rw [pushE,pushE,paintConstE,incE,Equations.proj,Equations.zero]
  rfl

def liftSlot (a : M) := at2 (appendAt shiftStep) (pairN a Z) Z

theorem lift_slot (i : M) : liftSlot (node1M 1 i) = node1M 1 (S i) := by
  rw [liftSlot,appendAt_eq]
  let w := pairN (node1M 1 i) Z
  let t := at2 (tableAt shiftStep) w Z
  let g := push w (push t (push Z Fin.elim0))
  have e : g 0 = w := rfl
  have z : g 2 = Z := rfl
  have first : eval (one Aperture.Code.first (.proj 0)) g = node1M 1 i := by
    rw [oneE,Equations.proj,e,fE,fstPair]
  change eval shiftStep g = _
  rw [shiftStep,matchTagHit _ _ _ _ _ (by rw [first,fieldM_node1_0]),threeE,
    fieldE,first,fieldM_node1_1,oneE,Equations.proj,Equations.proj,e,z,gE,sndPair,replaceZero]

def riseRow : PR 2 := pair (one Aperture.Code.first (.proj 0))
  (two (appendAt shiftStep) (pair (one Aperture.Code.second (.proj 0)) .zero) .zero)

theorem rise_eval (s a x : M) :
    at2 riseRow (pairN s a) x = pairN s (liftSlot a) := by
  unfold at2 riseRow
  have e : push (pairN s a) (push x Fin.elim0) 0 = pairN s a := rfl
  simp only [pairE,oneE,twoE,Equations.proj,e,fE,gE,fstPair,sndPair,Equations.zero]
  rfl

def bindScope (t b : M) := consN (pairN t (node1M 1 Z)) (at2 (mapVec riseRow) b Z)

theorem bind_eval (f : Rep u l) (g : Rep u s) (x : M) :
    at1 (f.Scope_bind g).out.pr x = bindScope (at1 g.out.pr x) (at1 f.out.pr x) := by
  rw [Rep.Scope_bind,Rep.Scope_hold,Rep_cons_M,Rep_pair_M,Rep.E_slot,args1_M,Rep_K_M,
    lit_zero,Rep.Scope_risen,tabulate_eval,bindScope]
  congr 1
  apply StockD4GuardWidth.map_congr
  intro i
  rw [binary_m,Rep_pair_M,Rep_first_M,item_rep,Rep.E_up,Rep.renameAt,
    Calc_combine_M,Calc_zip_M,Rep_second_M,item_rep,Rep.none,Calc_K_M,lit_zero,Rep.nat,Rep_K_M,lit_zero]
  have v : push i (push Z Fin.elim0) 0 = i := rfl
  unfold at2 riseRow
  simp only [pairE,oneE,twoE,Equations.proj,v,fE,gE,Equations.zero]
  rfl

theorem double_scope (b : M) : ∃ a, bindScope Z (bindScope Z b) = twoScope a := by
  unfold bindScope
  rw [mapVec_cons,rise_eval,lift_slot]
  exact ⟨_,rfl⟩

#print axioms double_scope
#print axioms bind_eval
end Numeric
end StockSponsor.PRA.Delayed
