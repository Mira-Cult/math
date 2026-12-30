import StockSponsorPRADelayedPathOutput
/-!
**Search terms** · EqSubst | historical Relate | natural equality | nonlegacy exposure | term support
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Paths
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRRawRoles (big)
open Aperture.Code (inc)

open Aperture.Code (one two left right constant add chooseZero)
open StockIndexedUnifiedPRBadTest (times)
open Static (period tick)
open RelateCodeModel (rawAsk rawMove)
open ExtDiagonalLink (linkM descriptor)
open ReadDispatch (historical)

open Static (Calc Rep closeBound)
open Static.Relate (Job Link Need clauses D weight ht_le)
open RelateCodeModel (calc_mul calc_scale solve_eval)
variable {X : Type} {u : X → Nat} {l : X → Bool} {s : X → Z3Source.SortTy}
variable {v : X → Link} {a : X → Need} {d : X → D}


open Linked (flag Terms termRow Keeps pairTerm)
open Aperture.Code (pair first second)

variable {P R : M → M → Prop}
variable {C H d e x y z t : M}

open Static (endRules exposureRules)
open Static.Relate (Exposure)
open DRecWire (menu caseList tagAt)

namespace Base
open StockRawAppend (app app_cons app_zero)
open Linked (complete complete_eval bit_eval tree tree_eval)
open Linked.ReadNat (front old old_word old_eval)
open Static.Relate (View Aid)
open RichGentzen (E Br)
variable {a b : X → E} {c : X → Br} {rev : X → Bool}

open Linked (keeps_self keeps_push complete_pair apply_nil apply_cons wrap_andT)
open Closing (inside check_split check_offer)
open Covariance (line_weaken)
variable {T p q : M}

def Supported (P : M → M → Prop) (C x a : M) :=
  (a = aid x Z ∧ memM (sPosM (isNat x)) C = O) ∨
  (G (G a) ≠ Z ∧ P C (Aperture.PRA.P (G (G a))) ∧ fieldM (Aperture.PRA.P (G (G a))) 1 = x)

def Ready (P : M → M → Prop) (C x y v : M) :=
  Supported P C x (F v) ∧ Supported P C y (F (G v)) ∧
  lineCheckM (G (G v)) C = O ∧ lineEndsM (G (G v)) = pairN x y

theorem Supported.weaken (h : Digits P) (u : Supported P C x p) (k : Keeps C H) : Supported P H x p :=
  u.imp (fun a => ⟨a.1,k.mem a.2⟩) (fun a => ⟨a.1,h.weaken k _ a.2.1,a.2.2⟩)

theorem Supported.ok (h : Digits P) (u : Supported P C x p) (k : Keeps C H) (sx : Stable x)
    (neg : memM (sNegM (isNat x)) H = O) : treeCheckM (supply p x H) H = O := by
  rcases u with ⟨rfl,m⟩|⟨nz,w,e⟩
  · rw [supply,aid,sndPair,sndPair,ite_eq_left rfl,fstPair,fstPair]
    exact Linked.ReadNat.old_ok _ _ _ _ sx sx (k.mem m) neg (fun ne => False.elim (ne rfl))
  rw [supply,ite_eq_right nz]
  exact Linked.admitted_tree (h.qf.atRoof _) (h.rows _) w k (by rw [e]; exact neg)

theorem Ready.finish (h : Digits P) (r : Ready P C x y p) (sx : Stable x) (sy : Stable y)
    (neg : memM (sNegM (eqAt Z x y)) C = O) : treeCheckM (tailTree x y C p) C = O := by
  rw [eqAt,eq_nat,natEq] at neg
  unfold tailTree
  apply check_offer neg
  · exact r.1.ok h (keeps_push ..) sx (inside ..)
  apply check_offer (inside ..)
  · exact r.2.1.ok h ((keeps_push ..).push _) sy (inside ..)
  have check := line_weaken ((keeps_push (sNegM (eConjM (isNat y) (eEqM x y))) C).push
    (sNegM (eEqM x y))) _ r.2.2.1
  apply Closing.check_equal check
  rw [r.2.2.2,fstPair,sndPair]
  exact inside ..

def Gives (P : M → M → Prop) (C x y p T : M) :=
  let H := app (G (F p)) C
  Keeps C H ∧ Ready P H x y (G p) ∧
    (treeCheckM T H = O → treeCheckM (complete (F p) T) C = O)

theorem Gives.flip (u : Gives P C x y p T) : Gives P C y x (swap p) T := by
  obtain ⟨k,⟨a,b,c,d⟩,ok⟩ := u
  obtain ⟨l,r⟩ := lineCheck_sym _ _ c
  rw [d,fstPair,sndPair] at r
  simp only [Gives,Ready,swap,fstPair,sndPair]
  exact ⟨k,⟨b,a,l,r⟩,ok⟩

theorem Gives.chain (h : Digits P) (l : Gives P C x y p (complete (F q) T))
    (r : Gives P (app (G (F p)) C) y z q T) : Gives P C x z (combine p q) T := by
  obtain ⟨k,⟨a,_,c,d⟩,ok⟩ := l
  obtain ⟨j,⟨_,b,u,v⟩,done⟩ := r
  obtain ⟨m,n⟩ := lineCheck_trans _ _ _ (line_weaken j _ c) u (by rw [d,v,fstPair,sndPair])
  rw [d,v,fstPair,sndPair] at n
  simp only [Gives,Ready,combine,fstPair,sndPair,app_assoc]
  refine ⟨k.trans j,⟨a.weaken h j,b,m,n⟩,fun e => ?_⟩
  unfold complete
  rw [fstPair,foldrM_app]
  exact ok (done e)

theorem give_read (w : memM (sPosM (eqAt Z x y)) C = O) :
    Gives P C x y (expose (node2M 0 x y)) T := by
  rw [eqAt,eq_nat,natEq] at w
  rw [expose_read]
  simp only [Gives,Ready,front,pairView,fstPair,sndPair,app_cons,app_zero,complete_pair,
    apply_cons,apply_nil,wrap_andT]
  refine ⟨((((keeps_self _).push _).push _).push _).push _,
    ⟨.inl ⟨rfl,memM_cons_tail (memM_cons_tail (inside ..))⟩,.inl ⟨rfl,inside ..⟩,
     lineCheck_hyp (memM_cons_tail (inside ..))⟩,?_⟩
  intro a
  exact check_split w (check_split (memM_cons_tail (inside ..)) a)

theorem give_term (w : P C t) : Gives P C (fieldM t 1) (fieldM t 1) (expose (node1M 2 t)) T := by
  rw [expose_term]
  simp only [Gives,Ready,alone,fstPair,sndPair,app_zero,complete_pair,apply_nil]
  have ok : Supported P C (fieldM t 1) (aid (fieldM t 1) (S t)) := by
    apply Or.inr
    rw [aid,sndPair,sndPair,predS]
    exact ⟨Equations.nz _,w,rfl⟩
  exact ⟨keeps_self _,⟨ok,ok,lineCheck_refl ..⟩,id⟩

#print axioms Ready.finish
#print axioms Gives.chain
#print axioms give_read
#print axioms give_term
end Base
end StockSponsor.PRA.Delayed.Paths
