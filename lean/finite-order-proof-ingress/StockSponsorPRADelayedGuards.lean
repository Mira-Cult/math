import StockSponsorPRADelayedRotation
import StockSponsorPRAFromTree
import StockSponsorPRASeats

/-!
**Search terms** · scope header congruence | guard roster | unchanged nominal stack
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

open StockSponsor.Static (Rep Scope binary foldStep)
open StockSponsor.Static.Occurrence (inputWord)
open StockD4OldRootSigned (rootG c_eval s_eval)
open StockModelEmptyGuardRoster (one_m two_m src_m first_m second_m binary_m zero_m)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open Aperture.Code (first second constant iterate)
open StockSponsor.Graph.Numeric (rev cat)

theorem flat_congr (a : PR 1) (w y : M) (h : at1 a w = at1 a y) :
    let ar := two rev a (constant 0)
    let op := two cat (one Aperture.Code.first (.proj 0)) (one Aperture.Code.second (.proj 0))
    let g := one Aperture.Code.second (two (iterate (foldStep op)) (one lenPR ar) (pair ar (constant 0)))
    at1 g w = at1 g y := by
  intro ar op g
  have pair_eq (f g : PR 1) (x : M) : at1 (pair f g) x = pairN (at1 f x) (at1 g x) := by
    unfold at1; rw [pairE]
  simp only [g,ar,one_m,two_m,pair_eq,zero_m,h]

theorem up_eq {X : Type} {u : X → Nat} {a : X → RichGentzen.E} (n : Rep u a) (x : M) :
    at1 ((Rep.K 0).E_up n).out.pr x =
      at2 (StockIndexedUnifiedPRTableAt.appendAt Static.shiftStep) (pairN (at1 n.out.pr x) Z) Z := by
  unfold Rep.E_up Rep.renameAt
  rw [Calc_combine_M,Calc_zip_M]
  have e : at1 (Static.K (u:=u) 0).pr x = Z := Calc_K_M _ _
  simp only [Rep.nat,Rep.K,Static.fromCalc,Rep.none,e]

theorem number_congr {X : Type} {u : X → Nat} {a : X → RichGentzen.E} (n : Rep u a) (x y : M)
    (e : at1 n.out.pr x = at1 n.out.pr y) :
    at1 n.E_number.out.pr x = at1 n.E_number.out.pr y := by
  let t := (Rep.K 0 (u:=u)).E_slot
  let r := (Rep.K 1 (u:=u)).E_slot
  let v := (Rep.K 0).E_up t
  let z := (Rep.K 0).E_up v
  let arr := fun {a b : X → RichGentzen.E} (p : Rep u a) (q : Rep u b) => (p.E_conj q.E_neg).E_neg
  let inv := (Rep.K 0).E_all ((Rep.K 0).E_all (arr (r.E_eq t)
    ((arr (z.E_ap r) (z.E_ap t)).E_conj (arr (z.E_ap t) (z.E_ap r)))))
  let ind := (t.E_ap Rep.E_zero).E_conj ((Rep.K 0).E_all
    (arr (v.E_ap t) (v.E_ap t.E_succ)))
  let f := (Rep.K 1).E_all (arr (inv.E_conj ind) (t.E_ap ((Rep.K 0).E_up n)))
  change at1 f.out.pr x = at1 f.out.pr y
  have slot (i : Nat) (w : M) : at1 (Rep.K (u:=u) i).E_slot.out.pr w = node1M 1 (lit i) := by
    rw [show at1 (Rep.K (u:=u) i).E_slot.out.pr w =
      node1M 1 (at1 (Rep.K (u:=u) i).out.pr w) from args1_M 1 _ w,Rep_K_M]
  simp only [f,inv,ind,arr,z,v,t,r,Rep_E_all_M,Rep_K_M,Rep_E_conj_M,Rep_E_neg_M,Rep_E_ap_M,
    Rep_E_succ_M,Rep_E_zero_M,Rep_E_eq_M,slot,up_eq,e]

set_option maxHeartbeats 2000000 in
theorem guard_congr (p q c b : M) :
    at1 rootG (pairN p (pairN c b)) = at1 rootG (pairN q (pairN c b)) := by
  let w := pairN p (pairN c b)
  let y := pairN q (pairN c b)
  let h := Rep.item (A:=Z3Source.SortTy × Nat) StockSponsor.Static.Occurrence.key
  let g := h.first
  let i := h.second
  let r := inputWord.second.second.param (Z3Source.SortTy × Nat)
  let n := r.Scope_names g i
  let f := (g.E_guard n).Signed_pos
  let z := inputWord.second.first
  change at1 (two (mapVec (binary f.out.pr)) z.Scope_keys.out.pr (.proj 0)) w =
    at1 (two (mapVec (binary f.out.pr)) z.Scope_keys.out.pr (.proj 0)) y
  rw [two_m,two_m,src_m,src_m]
  change at2 (mapVec (binary f.out.pr)) (at1 z.Scope_keys.out.pr w) w =
    at2 (mapVec (binary f.out.pr)) (at1 z.Scope_keys.out.pr y) y
  rw [StockD4GuardWidth.keys_congr z z w y ((c_eval p c b).trans (c_eval q c b).symm)]
  apply StockD4GuardWidth.map_congr
  intro j
  rw [binary_m,binary_m]
  let x := pairN j w
  let u := pairN j y
  have ge : at1 g.out.pr x = at1 g.out.pr u := by
    change at1 (one Aperture.Code.first (one Aperture.Code.first (.proj 0))) x = at1 (one Aperture.Code.first (one Aperture.Code.first (.proj 0))) u
    simp only [x,u,one_m,first_m,src_m,fstPair]
  have ie : at1 i.out.pr x = at1 i.out.pr u := by
    change at1 (one Aperture.Code.second (one Aperture.Code.first (.proj 0))) x = at1 (one Aperture.Code.second (one Aperture.Code.first (.proj 0))) u
    simp only [x,u,one_m,first_m,second_m,src_m,fstPair]
  have re : at1 r.out.pr x = at1 r.out.pr u := by
    change at1 (one inputWord.second.second.out.pr (one Aperture.Code.second (.proj 0))) x =
      at1 (one inputWord.second.second.out.pr (one Aperture.Code.second (.proj 0))) u
    simp only [x,u,w,y,one_m,second_m,src_m,sndPair,s_eval]
  have row : at1 (r.Scope_row g).out.pr x = at1 (r.Scope_row g).out.pr u := by
    apply flat_congr
    rw [tabulate_eval,tabulate_eval,re]
    apply StockD4GuardWidth.map_congr
    intro k
    rw [binary_m,binary_m]
    simp only [Rep.ifSort,Rep.pick,Static.Calc.change,Calc_pick_M,Rep_cons_M,Rep_nil_M,Rep_first_M,Rep_second_M,Rep.item,Calc_fst_M,Calc_input_M,Rep.param,Rep_via_M,Calc_snd_M,fstPair,sndPair,ge]

  have ne : at1 n.out.pr x = at1 n.out.pr u := by
    let t := (r.Scope_row g).out.pr
    let form : PR 1 := Aperture.Code.chooseZero (two StockIndexedUnifiedPRScaffold.lookupPR i.out.pr t)
      (pNode2 0 g.out.pr (Aperture.Code.sub i.out.pr (one lenPR t)))
      (one Aperture.Code.pred (two StockIndexedUnifiedPRScaffold.lookupPR i.out.pr t))
    change at1 form x = at1 form u
    unfold form at1
    simp only [chooseE,twoE,pNode2E,subE,oneE,predE]
    unfold at1 at ie ge row
    rw [ie,ge,show eval t (push x Fin.elim0) = eval t (push u Fin.elim0) from row]
  change at1 f.out.pr x = at1 f.out.pr u
  simp only [f,Rep_Signed_pos_M,Rep.E_guard,StockSponsor.Static.Calc.change,Calc_pick_M]
  simp only [Calc_K_M,ge,Rep.E_equality,Calc_before_M,Rep_pair_M,ne]
  rw [number_congr n x u ne]

#print axioms guard_congr
end StockSponsor.PRA.Delayed
