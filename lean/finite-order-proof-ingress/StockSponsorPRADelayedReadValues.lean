import StockSponsorPRADelayedReadMove

/-!
**Search terms** · reader instruction encoding | exact relation opening | link projections
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (lookupPR dropPR tailPR)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (binary_m)
open StockWordFields (nth)
open StockIndexedSourcePRScope (natPR)
open Static (Rep)
open RichGentzen (E Br Line)
open Z3Source (Ctx SortTy NumTm Tm)
open StockNatMatrixCov (NumPlan NatPair)
open Numeric (readName describePR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {c : X → Ctx}
variable {t : X → NumTm} {h : X → Tm} {a : X → E} {s : X → SortTy} {C : X → Br}
variable {plan : X → NumPlan} {np : X → NatPair}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons)
open StockD4NominalSourceLegal (nominalScope)
open Closing (inside)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG)

open Static.Provider (make0 make1 make2 make3 make4)
open StockModelSourceSetRefl (rule varCode)
open RelateCodeModel.ReadRank (askJob)
open Static (tick period)
open Static.Relate (clauses)
open Numeric (eqAt)

open Numeric

open Static.Relate (Link)
open RichGentzen (Tree)
variable {b y w : X → E} {rev : X → Bool} {p : X → Tree} {v : X → Link}

theorem rel_eval (g : Rep u s) (h : Rep u a) (k : Rep u b) (x : M) :
    at1 (g.StockSealedRelationTermSelf_relBody h k).out.pr x =
      relMatrix (at1 g.out.pr x) (at1 h.out.pr x) (at1 k.out.pr x) := by
  let i := (Rep.K (u:=u) 1).E_slot
  let j := (Rep.K (u:=u) 0).E_slot
  let up := Rep.K (u:=u) 0
  let A := (up.E_up (up.E_up h)).E_ap i
  let B := (up.E_up (up.E_up k)).E_ap j
  change at1 ((g.E_equality i j).E_arr ((A.E_arr B).E_conj (B.E_arr A))).out.pr x = _
  unfold A B i j up
  simp only [arr_rep,eq_eval_rep,slot_eval,Rep_K_M,Rep_E_conj_M,Rep_E_ap_M,up_eval]
  rfl

theorem bit_eval {A : Type} [Static.Pack A] {r t : X → A} (i : Rep u rev)
    (l : Rep u r) (m : Rep u t) (x : M) :
    at1 (i.ifBit l m).out.pr x =
      if at1 i.out.pr x = Z then at1 m.out.pr x else at1 l.out.pr x := by
  rw [Rep.ifBit,Calc_change_M,Calc_pick_M,Calc_K_M,lit_zero]

theorem method_eval (h : Rep u w) (i : Rep u a) (k : Rep u y) (j : Rep u b)
    (d : Rep u C) (x : M) :
    at1 (h.Relate_method i k j d).out.pr x =
      methodM (at1 h.out.pr x) (at1 i.out.pr x) (at1 k.out.pr x) (at1 j.out.pr x)
        (at1 d.out.pr x) := by
  unfold Rep.Relate_method
  simp only [id,Rep_pair_M,rightT_eval,Rep_cons_M,cap_notT,cap_andF,cap_notF,Rep_nil_M,
    Closing.Tree_clash_val,Rep_E_conj_M,Rep_E_neg_M,Rep_E_ap_M]
  rfl

theorem useIff_eval {e : X → E} (z : Rep u e) (h : Rep u w) (i : Rep u a)
    (k : Rep u y) (j : Rep u b) (r : Rep u rev) (d : Rep u C) (t : Rep u p) (x : M) :
    at1 (z.Relate_useIff h i k j r d t).out.pr x =
      useIffM (at1 z.out.pr x) (at1 h.out.pr x) (at1 i.out.pr x) (at1 k.out.pr x)
        (at1 j.out.pr x) (at1 r.out.pr x) (at1 d.out.pr x) (at1 t.out.pr x) := by
  unfold Rep.Relate_useIff
  simp only [id,Rep_pair_M,Rep_cons_M,cap_notT,cap_andF,cap_notF,cap_andT,
    Rep_first_M,Rep_second_M,bit_eval,method_eval,Rep_Signed_pos_M,rightT_eval,arr_rep,
    Rep_E_ap_M,Rep_E_conj_M,Rep_E_neg_M]
  rfl

#print axioms rel_eval
#print axioms useIff_eval
end StockSponsor.PRA.Delayed.Linked
