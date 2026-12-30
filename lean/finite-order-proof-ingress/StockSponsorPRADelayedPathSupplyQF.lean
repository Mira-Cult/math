import StockSponsorPRADelayedPathSupply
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

open Linked (binaryTerm completeTerm wordTerm secondTerm atTerm)
open StockRawAppend (appPR app_exact)
variable {A B L U V : M → M}

theorem choose_term {p : M → Prop} [DecidablePred p] (hp : QF p) (ha : Term A) (hb : Term B) :
    Term (fun x => if p x then A x else B x) := by
  obtain ⟨f,u,h⟩ := packQF hp
  let test : PR 1 := chooseZero (left (.proj 0)) (left (right (.proj 0))) (right (right (.proj 0)))
  have g : Term (fun w => at2 f w u) := by pra_matrix
  have e := atTerm test (pairTerm g (pairTerm ha hb))
  have eq (x : M) : at1 test (pairN (at2 f x u) (pairN (A x) (B x))) =
      if p x then A x else B x := by
    let z := pairN (at2 f x u) (pairN (A x) (B x))
    have r : (push z Fin.elim0) 0 = z := rfl
    change eval test (push z Fin.elim0) = _
    simp only [test,chooseE,leftE,rightE,Equations.proj,r]
    unfold z
    rw [fstPair,sndPair,fstPair,sndPair]
    split
    · rename_i l; rw [(h x).mpr l,condZ]
    rename_i l; rw [condNZ (mt (h x).mp l)]
  simp only [eq] at e
  exact e

theorem checks (ha : Term A) (hb : Term B) :
    QF (fun w => treeCheckM (A w) (B w) = O) :=
  .eq (binaryTerm treeCheckM (by unfold treeCheckM F G; pra_matrix) ha hb) (.par _)

theorem extends_qf (ha : Term A) (hb : Term B) :
    QF (fun w => Keeps (A w) (B w)) := by
  have r : Test₂ (Keeps (M:=M)) := by unfold Test₂ Keeps LEq size run F G; pra_matrix
  exact r.use ha hb

theorem append_term (ha : Term A) (hb : Term B) : Term (fun w => app (A w) (B w)) := by
  apply binaryTerm app _ ha hb
  simp only [← app_exact]
  unfold F G; pra_matrix

theorem supported_qf (h : Digits P) (hc : Term A) (hx : Term B) (hp : Term L) :
    QF (fun w => Supported P (A w) (B w) (L w)) := by
  have k : Term (fun w => G (G (L w))) := secondTerm (secondTerm hp)
  have m : Term (fun w => Aperture.PRA.P (G (G (L w)))) := termAt (by pra_matrix) k
  refine QF.disj (.conj (.eq hp (termAt (a:=fun x => aid x Z) ?_ hx)) ?_)
    (.conj (qfAt (p:=fun x => x ≠ Z) (by pra_matrix) k)
      (.conj (h.qf.use hc m) (.eq (wordTerm 1 m) hx)))
  · unfold aid lnReflM node1M consN pairN tri; pra_matrix
  have r := Covariance.guarded_qf (.par Z) hx hc
  simp only [Numeric.guard,condZ] at r
  exact r

theorem gives_qf (h : Digits P) (hc : Term A) (hx : Term B) (hy : Term L) (hp : Term U)
    (ht : Term V) : QF (fun w => Gives P (A w) (B w) (L w) (U w) (V w)) := by
  have fst : Term (F (M:=M)) := by unfold F; pra_matrix
  have pref := termAt fst hp
  have dest := append_term (secondTerm pref) hc
  have v := secondTerm hp
  have d := secondTerm (secondTerm v)
  refine QF.conj (extends_qf hc dest) (.conj
    (.conj (supported_qf h dest hx (termAt fst v)) (.conj (supported_qf h dest hy (termAt fst (secondTerm v)))
      (.conj (.eq (binaryTerm lineCheckM (by unfold lineCheckM F G; pra_matrix) d dest) (.par _))
        (.eq (atTerm lineEndsPR d) (pairTerm hx hy)))))
    (.imp (checks ht dest) (checks (completeTerm pref ht) hc)))

#print axioms choose_term
#print axioms gives_qf
end Base
end StockSponsor.PRA.Delayed.Paths
