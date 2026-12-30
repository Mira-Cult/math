import StockSponsorPRADelayedReadEnds
import StockSponsorPRADelayedExtSetShelterShell

/-!
**Search terms** · set equality | CodeRoof | ordered fresh parameters | both signed branches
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

open RelateCodeModel (rankPR rawAsk rawMove)
open RelateCodeModel.ReadRank (moveJob desc link child_turn child_rank)
open ReadDispatch (historical)
open Static (Task Clause Calc)
open Static.Relate (readCase opening ask)
set_option maxHeartbeats 400000

open Static (endRules)
open Static.Relate (D Need)
open Aperture.Code (left)

open StockSetRefutePass (CodeRoof)
open ExtSetShelterShell (afterA leftRoof rightRoof shelter)
open Static (Piece)
variable {j : X → CodeRoof} {m n : X → Piece}

namespace ReadSet

def pack (s x y C : M) := pairN s (pairN x (pairN y C))
def level (w : M) := F w
def lhs (w : M) := F (G w)
def rhs (w : M) := F (G (G w))
def frame (w : M) := G (G (G w))
def matrix (w : M) := relMatrix (level w) (lhs w) (rhs w)
def first (w : M) := ePM (level w) (brRoofM (frame w))
def opened (w : M) := plugM (first w) O (matrix w)
def mid (w : M) := afterA (level w) (opened w) (frame w)
def second (w : M) := ePM (level w) (brRoofM (mid w))
def fa (w : M) := eApM (lhs w) (first w)
def gb (w : M) := eApM (rhs w) (second w)
def equal (w : M) := eqAt (level w) (first w) (second w)
def L (w : M) := leftRoof (level w) (opened w) (equal w) (fa w) (gb w) (frame w)
def R (w : M) := rightRoof (level w) (opened w) (equal w) (fa w) (gb w) (frame w)
def collect (w p q : M) := shelter (level w) (matrix w) (opened w) (equal w) (fa w) (gb w)
  (frame w) (complete p (trClashM (rhs w) (second w))) (complete q (trClashM (lhs w) (first w)))

theorem cover_eval {n : X → Static.Relate.Need} (g : Rep u s) (r : Rep u n) (x y z : M)
    (e : at1 r.Need_d.out.pr z = desc x y) :
    at1 (g.Relate_cover r).out.pr z = pack (at1 g.out.pr z) x y (at1 r.Need_roof.out.pr z) := by
  change at1 (g.pair (r.Need_d.D_ends.first.pair (r.Need_d.D_ends.second.pair r.Need_roof))).out.pr z = _
  simp only [Rep_pair_M,Rep_first_M,Rep_second_M,ends_eval _ _ _ _ e,fstPair,sndPair]
  rfl


theorem left_eval (p : Rep u j) (z : M) :
    at1 p.Relate_goLeft.out.pr z = RelateCodeModel.ReadRank.link (first (at1 p.out.pr z))
      (second (at1 p.out.pr z)) Z (L (at1 p.out.pr z)) := by
  let t := p.CodeRoof_sort
  let x := p.CodeRoof_x
  let y := p.CodeRoof_y
  let C := p.CodeRoof_C
  let i := t.StockSealedRelationTermSelf_relBody x y
  let a := t.level.E_p C.RichGentzen_bound
  let j := a.E_plug (Rep.K 1) i
  let A := (t.level.E_all j).Signed_neg.cons C
  let b := t.level.E_p A.RichGentzen_bound
  let U := x.E_ap a
  let V := y.E_ap b
  let f := U.E_arr V
  let g := V.E_arr U
  let e := t.E_equality a b
  let I := f.E_conj g
  let H := e.StockPALeavesSymbolicThree_rightF I ((e.E_arr I).Signed_neg.cons A)
  let d := U.StockPALeavesSymbolicThree_rightF V (f.Signed_neg.cons H)
  change at1 (a.pair (b.pair ((a.D_read b).pair ((Rep.K 0).pair d)))).out.pr z = _
  unfold d H I e g f V U b A j a i C y x t
  simp only [Rep_pair_M,Rep.D_read,args2_M,rightF_eval,
    Rep_cons_M,Rep_Signed_neg_M,arr_rep,Rep_E_ap_M,eq_eval_rep,Rep_E_all_M,Rep_E_plug_M,
    Rep_E_p_M,rep_bound,Rep_E_conj_M,Rep_K_M,rel_eval,level_val,Rep.CodeRoof_sort,
    Rep.CodeRoof_x,Rep.CodeRoof_y,Rep.CodeRoof_C,Rep.fieldsCodeRoof,Rep_first_M,Rep_second_M]
  rfl

theorem right_eval (p : Rep u j) (z : M) :
    at1 p.Relate_goRight.out.pr z = RelateCodeModel.ReadRank.link (first (at1 p.out.pr z))
      (second (at1 p.out.pr z)) O (R (at1 p.out.pr z)) := by
  let t := p.CodeRoof_sort
  let x := p.CodeRoof_x
  let y := p.CodeRoof_y
  let C := p.CodeRoof_C
  let i := t.StockSealedRelationTermSelf_relBody x y
  let a := t.level.E_p C.RichGentzen_bound
  let j := a.E_plug (Rep.K 1) i
  let A := (t.level.E_all j).Signed_neg.cons C
  let b := t.level.E_p A.RichGentzen_bound
  let U := x.E_ap a
  let V := y.E_ap b
  let f := U.E_arr V
  let g := V.E_arr U
  let e := t.E_equality a b
  let I := f.E_conj g
  let H := e.StockPALeavesSymbolicThree_rightF I ((e.E_arr I).Signed_neg.cons A)
  let d := V.StockPALeavesSymbolicThree_rightF U (g.Signed_neg.cons H)
  change at1 (a.pair (b.pair ((a.D_read b).pair ((Rep.K 1).pair d)))).out.pr z = _
  unfold d H I e g f V U b A j a i C y x t
  simp only [Rep_pair_M,Rep.D_read,args2_M,rightF_eval,
    Rep_cons_M,Rep_Signed_neg_M,arr_rep,Rep_E_ap_M,eq_eval_rep,Rep_E_all_M,Rep_E_plug_M,
    Rep_E_p_M,rep_bound,Rep_E_conj_M,Rep_K_M,rel_eval,level_val,Rep.CodeRoof_sort,
    Rep.CodeRoof_x,Rep.CodeRoof_y,Rep.CodeRoof_C,Rep.fieldsCodeRoof,Rep_first_M,Rep_second_M]
  rfl

theorem collect_eval (p : Rep u j) (l : Rep u m) (r : Rep u n) (z : M) :
    at1 (p.Relate_shelter l r).out.pr z = collect (at1 p.out.pr z) (at1 l.out.pr z)
      (at1 r.out.pr z) := by
  let t := p.CodeRoof_sort
  let x := p.CodeRoof_x
  let y := p.CodeRoof_y
  let C := p.CodeRoof_C
  let i := t.StockSealedRelationTermSelf_relBody x y
  let a := t.level.E_p C.RichGentzen_bound
  let j := a.E_plug (Rep.K 1) i
  let A := (t.level.E_all j).Signed_neg.cons C
  let b := t.level.E_p A.RichGentzen_bound
  let U := x.E_ap a
  let V := y.E_ap b
  let f := U.E_arr V
  let g := V.E_arr U
  let e := t.E_equality a b
  let I := f.E_conj g
  let P := U.StockPALeavesSymbolicThree_impF V (l.Static_plugTree (y.Tree_clash b))
  let Q := V.StockPALeavesSymbolicThree_impF U (r.Static_plugTree (x.Tree_clash a))
  change at1 (t.level.Tree_fresh (t.level.E_all i) C.RichGentzen_bound
    (t.level.Tree_fresh j A.RichGentzen_bound
      (e.StockPALeavesSymbolicThree_impF I (f.Tree_andF g P Q)))).out.pr z = _
  unfold P Q I e g f V U b A j a i C y x t
  simp only [Closing.Tree_fresh_val,impF_eval,Closing.Tree_andF_val,complete_eval,Closing.Tree_clash_val,
    Rep_cons_M,Rep_Signed_neg_M,arr_rep,Rep_E_ap_M,eq_eval_rep,Rep_E_all_M,Rep_E_plug_M,
    Rep_E_p_M,rep_bound,Rep_E_conj_M,Rep_K_M,rel_eval,level_val,Rep.CodeRoof_sort,
    Rep.CodeRoof_x,Rep.CodeRoof_y,Rep.CodeRoof_C,Rep.fieldsCodeRoof,Rep_first_M,Rep_second_M]
  rfl

#print axioms cover_eval
#print axioms left_eval
#print axioms right_eval
#print axioms collect_eval
end ReadSet
end StockSponsor.PRA.Delayed.Linked
