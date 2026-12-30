import StockSponsorPRADelayedDescriptor

/-!
**Search terms** · de Bruijn index | scope row projection | matching sort prefixes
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

def mergeList : PR 2 :=
  let p := Rep.ofInput (id : List E × List E → List E × List E)
  Static.binary (p.first.append p.second).out.pr

theorem merge_eval (a b : M) : at2 mergeList a b = app a b := by
  unfold mergeList
  rw [binary_m,Rep_append_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]

def keep (s : Rep u s) : PR 2 :=
  let p := Rep.item (A:=Z3Source.SortTy × E) u
  Static.binary (p.first.ifSort (s.param _) (p.second.cons Rep.nil) Rep.nil).out.pr

theorem keep_eval (g : Rep u s) (x a b : M) :
    at2 (keep g) (pairN a b) x = if a = at1 g.out.pr x then consN b Z else Z := by
  unfold keep Rep.ifSort Rep.pick
  rw [binary_m,Calc_change_M,Calc_pick_M,Rep_first_M,item_rep,fstPair,param_rep,
    Rep_cons_M,Rep_second_M,item_rep,sndPair,Rep_nil_M]

def rows (g : Rep u s) (b x : M) := foldrM mergeList (at2 (mapVec (keep g)) b x) Z

theorem rows_eval (f : Rep u l) (g : Rep u s) (x : M) :
    at1 (f.Scope_row g).out.pr x = rows g (at1 f.out.pr x) x := by
  unfold Rep.Scope_row Rep.flatMap Rep.flat
  rw [Rep_change_M,Rep_change_M,Rep_foldRight_M,tabulate_eval,Rep_nil_M]
  rfl

theorem rows_cons (g : Rep u s) (t a b x : M) (e : at1 g.out.pr x = t) :
    rows g (consN (pairN t a) b) x = consN a (rows g b x) := by
  unfold rows
  rw [mapVec_cons,foldrM_cons,merge_eval,keep_eval,e,ite_eq_left rfl,app_cons,app_zero]

theorem getD_val {A : Type} [Pack A] {a : X → Option A} {b : X → A}
    (f : Rep u a) (g : Rep u b) (x v : M) (e : at1 f.out.pr x = S v) :
    at1 (f.getD g).out.pr x = v := by
  unfold at1 at e
  unfold at1 Rep.getD
  rw [chooseE,e,condS,oneE,e,predE,predS]

theorem names_hit {j : X → Nat} (f : Rep u l) (g : Rep u s) (i : Rep u j) (x v : M)
    (hit : at2 lookupPR (at1 i.out.pr x) (rows g (at1 f.out.pr x) x) = S v) :
    at1 (f.Scope_names g i).out.pr x = v := by
  rw [Rep.Scope_names,Rep_change_M]
  apply getD_val
  rw [Rep.get?,Calc_combine_M,rows_eval]
  exact hit

def oneScope (b : M) := consN (pairN Z (node1M 1 Z)) b
def twoScope (b : M) := oneScope (consN (pairN Z (node1M 1 O)) b)

theorem names_zero (f : Rep u l) (x b : M) (e : at1 f.out.pr x = oneScope b) :
    at1 f.namesNat.out.pr (pairN Z x) = node1M 1 Z := by
  unfold Rep.namesNat
  apply names_hit
  rw [item_rep,param_rep,e,oneScope,rows_cons _ _ _ _ _ (by rw [Rep.sortNat,Calc_K_M,lit_zero]),
    lookupPR_Z_cons]

theorem names_one (f : Rep u l) (x b : M) (e : at1 f.out.pr x = twoScope b) :
    at1 f.namesNat.out.pr (pairN O x) = node1M 1 O := by
  unfold Rep.namesNat
  apply names_hit
  rw [item_rep,param_rep,e,twoScope,oneScope,
    rows_cons _ _ _ _ _ (by rw [Rep.sortNat,Calc_K_M,lit_zero]),
    rows_cons _ _ _ _ _ (by rw [Rep.sortNat,Calc_K_M,lit_zero]),O,
    lookupPR_S_cons,lookupPR_Z_cons]

#print axioms names_zero
#print axioms names_one
#print axioms names_hit
#print axioms rows_cons
end Numeric
end StockSponsor.PRA.Delayed
