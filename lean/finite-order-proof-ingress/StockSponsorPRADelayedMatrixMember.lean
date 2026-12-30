import StockSponsorPRADelayedMatrixMove
/-!
**Search terms** · induction | EqSubst | arithmetic matrix | membership covariance | two instantiations | EqSubst matrix
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Anchored (mapAtM mapAt_length mapAt_lookup)
open StockModelOrderedCat (size size_cons size_zero)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open Static (Rep Pack code)
open Z3Source (SortTy Ctx)
open StockNatMatrixCov (GuardCell)
open Numeric (readName read_eval getD_val)
variable {M : Type} [Ops M] [Model M]
variable {X A B : Type} {u : X → Nat} {l : X → Static.Scope} {r : X → RichGentzen.Br}
variable {c : X → Ctx} {n : X → Nat}
attribute [local instance] Classical.propDecidable

open Linked (Keeps)
variable {gs : X → List GuardCell}

open Numeric
open RichGentzen (E)
open Roster (Visible)
variable {m n' : X → E} {t : X → SortTy}

open Linked (Terms planSource decode_hit planCell planName variablePR variable_val lookup_hit
  pairTree planLink bounded_describe descriptor read_value depth_rec)
open StockIndexedSourcePRScope (natPR)
open StockNatMatrixCov (NumPlan Basis Cell NatPair)
open Z3Source (NumTm)
open RichGentzen (Line Br)
open Static.Matrix (View)
open StockModelEmptyGuardRoster (binary_m)
variable {v : X → View} {flag : X → Bool} {num : X → NumTm} {plan : X → NumPlan}

open StockD4OldRootSigned (cons_lit named_lit)
open StockIndexedSourcePRScope (srcField srcTag testTag)
open StockIndexedUnifiedPRTableAt (tableAt)
open StockWordFields (const_model)
open StockLegacyInitGate (equalEval)
open Static.NumFold (step)
open Linked (termRow)

variable {num' : X → NumTm} {flag' : X → Bool} {line : X → Line}
open Linked (pair_eval pair_checked numeral_eval keeps_self terms)

variable {C H x y w a b d e : M} {P : M → Prop}

open RichGentzen (Tree)
open Linked (readAt readRoof openPartM complete openPart_check applyT rel_eval relMatrix complete_pair apply_cons apply_nil wrap_allT wrap_notT wrap_andF wrap_notF wrap_andT)
open Closing (Tree_notT_val Tree_notF_val Tree_andF_val Tree_andT_val Tree_allT_val Tree_clash_val)
variable {tree tree' : X → Tree}

theorem member_val (p : Rep u v) (a : Rep u num) (i : Rep u n) (g : Rep u r)
    (z C : M) (h : LowDigits (at1 p.out.pr z) C (at1 a.out.pr z))
    (clean : Clean (at1 p.out.pr z)) (hp : QF P) (rows : Terms C P) :
    let v := at1 p.out.pr z
    let A := at1 a.out.pr z
    let R := lhs v O (at1 i.out.pr z)
    let x := numeral (lscope v) A
    let y := numeral (rscope v) A
    ∃ l r, Provides P x l ∧ Provides P y r ∧
    at1 (p.Matrix_member a i g).out.pr z =
      move R x y (pairTree (readRoof Z R R x y (at1 g.out.pr z))
        l r (at2 (lines p) A z)) := by
  intro v A R x y
  let l := p.View_l.Scope_numeral a
  let m := p.View_r.Scope_numeral a
  let w := p.View_l.Scope_names Rep.SortTy_real i
  let e := Rep.sortNat.E_equality l m
  let ax := w.E_ap l
  let ay := w.E_ap m
  let f := ax.E_arr ay
  let j := ay.E_arr ax
  let k := f.E_conj j
  let B := Rep.sortNat.StockEqSubstRealClass_pairBody w
  let b := l.E_plug (Rep.K 1) B
  let D := (e.E_arr k).Signed_pos.cons (((Rep.K 0).E_all b).Signed_pos.cons g)
  let H := e.StockPALeavesSymbolicThree_leftT k D
  let t := H.NatPair_mk (p.Matrix_plan H a Rep.Bool_false)
    (p.Matrix_plan H a Rep.Bool_true) (p.Matrix_line a)
  let up := f.Tree_andT j (ax.StockPALeavesSymbolicThree_impT ay (w.Tree_clash l) (w.Tree_clash m))
  let o := Rep.K (u:=u) 0
  obtain ⟨d,d',hd,hd',word⟩ := matrix_pair p a a H (p.Matrix_line a) Rep.Bool_false Rep.Bool_true z C h h clean hp rows
  simp only [side,Rep.Bool_true,Rep.Bool_false,Calc_K_M,lit_one,lit_zero,ite_true,ite_eq_right oneNeZero] at hd hd'
  refine ⟨d,d',hd,hd',?_⟩
  change at1 (o.Tree_allT (o.E_all B) l (o.Tree_allT b m
    (e.StockPALeavesSymbolicThree_impT k t.Provider_pair up))).out.pr z = _
  unfold t
  rw [Tree_allT_val,Tree_allT_val,imp_val,word]
  simp only [H,D,up,o,b,B,k,f,j,ax,ay,e,l,m,w,left_val,Tree_andT_val,imp_val,Tree_clash_val,
    Rep_cons_M,Rep_Signed_pos_M,Rep_E_all_M,Rep_E_plug_M,body_val,Rep_E_conj_M,arr_rep,Rep_E_ap_M,
    eq_eval_rep,Rep.sortNat,Calc_K_M,lit_zero,lit_one,Rep_K_M,numeral_eval,left,right,read_eval,real_val,
    lines_eval]
  rfl

theorem member_ok (p : Rep u v) (a : Rep u num) (i : Rep u n) (g : Rep u r) (z : M)
    (h : LowDigits (at1 p.out.pr z) (at1 g.out.pr z) (at1 a.out.pr z))
    (j : Low (at1 p.out.pr z) (at1 g.out.pr z) O (at1 i.out.pr z))
    (clean : Clean (at1 p.out.pr z)) :
    let v := at1 p.out.pr z
    let A := at1 a.out.pr z
    let C := at1 g.out.pr z
    let k := at1 i.out.pr z
    Signed (eApM (lhs v O k) (numeral (lscope v) A))
      (eApM (rhs v O k) (numeral (rscope v) A)) C →
    treeCheckM (at1 (p.Matrix_member a i g).out.pr z) C = O := by
  intro v A C k own
  obtain ⟨same,mem⟩ := (j h.1).2 oneNeZero
  rw [Numeric.guard,condNZ oneNeZero] at mem
  change lhs v O k = rhs v O k at same
  rw [← same] at own
  have l : StableScope (lscope v) := fun s i => stored_read _ s i clean.1
  have r : StableScope (rscope v) := fun s i => stored_read _ s i clean.2
  let R := lhs v O k
  let x := numeral (lscope v) A
  let y := numeral (rscope v) A
  obtain ⟨P,hp,u⟩ := terms C
  obtain ⟨d,d',hd,hd',word⟩ := member_val _ _ _ _ _ _ h clean hp u
  rw [word]
  apply move_ok _ _ _ _ _ (l _ _) (stable_digits _ l _) (stable_digits _ r _) mem own
  have keep : Keeps C (readRoof Z R R x y C) := by
    iterate 4 apply Keeps.push
    exact keeps_self _
  have line := (LowDigits.connection p z h).weaken keep
  apply pair_checked hp u hd.1 hd'.1 keep
  · rw [hd.2,hd'.2]
    unfold readRoof
    dsimp only
    rw [eqAt,eq_nat]
    exact Closing.inside ..
  · exact line.1
  rw [hd.2,hd'.2]
  exact line.2

#print axioms member_val
#print axioms member_ok
end StockSponsor.PRA.Delayed.Covariance
