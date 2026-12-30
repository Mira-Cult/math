import StockSponsorPRADelayedMatrixTotal

/-!
**Search terms** · EqSubst | Matrix view | reversed scopes | signed negation
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

def build (f v C : M) := at1 buildPR (pairN f (pairN v C))
def lscope (v : M) := F (G v)
def rscope (v : M) := F (G (G v))
def cells (v : M) := F (G (G (G v)))
def nums (v : M) := F (G (G (G (G v))))
def slots (v : M) := G (G (G (G (G v))))
def view (h l r c n s : M) := pairN h (pairN l (pairN r (pairN c (pairN n s))))

def twists := (Rep.item (A:=Cell) (fun _ : Unit => 0)).Matrix_twist.out.pr
def swaps := (Rep.item (A:=Slot) (fun _ : Unit => 0)).Slot_reverse.out.pr
def rev (v w : M) :=
  view (F v) (rscope v) (lscope v)
    (at2 (mapVec (Static.binary twists)) (cells v) w) (nums v)
    (at2 (mapVec (Static.binary swaps)) (slots v) w)

theorem reversed (p : Rep u v) (z : M) :
    at1 p.View_rev.out.pr z = rev (at1 p.out.pr z) z := by
  unfold Rep.View_rev Rep.View_mk
  simp only [Rep_pair_M,tabulate_eval,Rep.View_high,Rep.View_r,Rep.View_l,Rep.View_cells,
    Rep.View_nums,Rep.View_slots,Rep.fieldsView,Rep_first_M,Rep_second_M]
  rfl

theorem expression {l : X → Static.Scope} (p : Rep u l) (h : Rep u f) (z : M) :
    at1 (p.Scope_expression h).out.pr z = render (at1 h.out.pr z) (at1 p.out.pr z) := by
  rw [Rep.Scope_expression,Static.FmRec.applyAt,Rep_ofCode_M,Rep_pair_M]; rfl

theorem left (p : Rep u v) (z : M) : at1 p.View_l.out.pr z = lscope (at1 p.out.pr z) := by
  unfold Rep.View_l Rep.fieldsView
  rw [Rep_first_M,Rep_second_M]; rfl

theorem right (p : Rep u v) (z : M) : at1 p.View_r.out.pr z = rscope (at1 p.out.pr z) := by
  unfold Rep.View_r Rep.fieldsView
  rw [Rep_first_M,Rep_second_M,Rep_second_M]; rfl

def reverse (f v C : M) := rev v (pairN f (pairN v C))
def negRoof (f v C : M) :=
  consN (sPosM (render f (rscope v))) (consN (sNegM (render f (lscope v))) C)

theorem neg (f v C : M) :
    build (node1M 3 f) v C =
      trNotTM (render f (lscope v)) (trNotFM (render f (rscope v))
        (build f (reverse (node1M 3 f) v C) (negRoof f v C))) := by
  apply finish
  unfold table menu
  refine dispatch_hit_all_M (i:=3) ((fm_tag (node1M 3 f) (pairN v C)).trans (fieldM_node1_0 ..)) rfl ?_
  refine clause_bind_all_M (Mid := fun u => u =
    build f (reverse (node1M 3 f) v C) (negRoof f v C)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node1M_ne_zero _ _) 1
    · erw [Rep_pair_M,Rep_pair_M,reversed]
      simp only [Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,expression,left,right,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node1_1]
      rfl
  intro t ht
  refine pure_all_M ?_
  erw [Closing.Tree_notT_val,Closing.Tree_notF_val]
  simp only [expression,left,right,Rep_via_M,Rep_answer_M,Calc_fst_M,Calc_input_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node1_1,ht]
  rfl

#print axioms reversed
#print axioms neg
end StockSponsor.PRA.Delayed.Covariance
