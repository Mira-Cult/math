import StockSponsorPRADelayedMatrixPaths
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

open Linked (cap_andT)

def aid (x k : M) := pairN x (pairN (lnReflM x) k)
def pairView (x y : M) := pairN (aid x Z) (pairN (aid y Z) (lnHypM x y))
def alone (t : M) :=
  let x := fieldM t 1
  let a := aid x (S t)
  pairN (pairN Z Z) (pairN a (pairN a (lnReflM x)))

theorem exposed (l : Rep u rev) (p : Rep u a) (q : Rep u b) (z : M) (h : at1 l.out.pr z = Z) :
    at1 (l.Relate_exposed p q).out.pr z = pairN
      (front (at1 p.out.pr z) (at1 q.out.pr z)) (pairView (at1 p.out.pr z) (at1 q.out.pr z)) := by
  let n := p.E_number
  let m := q.E_number
  let e := p.E_eq q
  let v := m.E_conj e
  let caps := (n.Cap_andT v).cons ((m.Cap_andT e).cons Rep.nil)
  let C := m.Signed_pos.cons (e.Signed_pos.cons (n.Signed_pos.cons (v.Signed_pos.cons Rep.nil)))
  let r := l.ifBit (p.Relate_old (p.Line_hyp q)) (q.Relate_old q.Line_refl)
  change at1 ((caps.pair C).pair ((p.Relate_old p.Line_refl).pair (r.pair (p.Line_hyp q)))).out.pr z = _
  unfold caps C r v e m n
  simp only [Rep_pair_M,Rep_cons_M,cap_andT,Rep_nil_M,Rep_Signed_pos_M,Rep_E_conj_M,
    Rep_E_eq_M,isNat_eval,bit_eval,h,old_word,Closing.Line_hyp_val]
  rw [Rep.Line_refl,args1_M,Rep.Line_refl,args1_M]
  rfl


theorem expose_read (x y : M) :
    expose (node2M 0 x y) = pairN (front x y) (pairView x y) := by
  apply Numeric.readD
  refine pure_all_M ?_
  erw [exposed]
  · rw [Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fieldM_node2_1,fieldM_node2_2]
  rw [Rep_second_M,Rep_ofInput_M,sndPair]

theorem alone_eval {t : X → Static.Numerals.Term} (p : Rep u t) (z : M) :
    at1 p.Relate_held.Relate_alone.out.pr z = alone (at1 p.out.pr z) := by
  let a := p.Term_value.pair (p.Term_value.Line_refl.pair p.some)
  change at1 (((Rep.nil (u:=u) (A:=Static.Cap)).pair (Rep.nil (A:=RichGentzen.Signed))).pair
    (a.pair (a.pair a.first.Line_refl))).out.pr z = _
  have v : at1 a.out.pr z = aid (fieldM (at1 p.out.pr z) 1) (S (at1 p.out.pr z)) := by
    unfold a
    rw [Rep_pair_M,Rep_pair_M,Rep.Line_refl,args1_M,Rep.some,Calc_succ_M,
      Rep.Term_value,Rep_extract_M]
    rfl
  rw [Rep_pair_M,Rep_pair_M,Rep_nil_M,Rep_nil_M,Rep_pair_M,Rep_pair_M a a.first.Line_refl,
    Rep.Line_refl,args1_M,Rep_first_M,v,aid,fstPair]
  rfl

theorem expose_term (x : M) : expose (node1M 2 x) = alone x := by
  apply drec_finish _ expose_total
  unfold menu caseList
  refine dispatch_hit_all_M (i:=2) ?_ rfl (pure_all_M ?_)
  · rw [tagAt,fstPair,node1M,headCons]
  erw [alone_eval,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fieldM_node1_1]

#print axioms expose_read
#print axioms expose_term
end Base
end StockSponsor.PRA.Delayed.Paths
