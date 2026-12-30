import StockSponsorPRADelayedPathUpper
/-!
**Search terms** · EqSubst | historical Relate | quantifier-free induction | simultaneous ASK and MOVE | signed route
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

open Linked (readRoof openPartM readAsk_eval readPart_eval job_left job_right complete Delivers
  keeps_self keeps_push joinPieces join_eval stitch)
open Closing (inside)
open ExtDiagonalMoves (selected read_tag flipWord bothWord)
variable {a b q rev T : M}

namespace Jobs
open Base (checks extends_qf choose_term)
open Linked (binaryTerm completeTerm secondTerm atTerm wordTerm Covers Below)
open Covariance (fst_term)
variable {A B D J K L N U V : M → M}

omit [Model M] in
theorem terminates_qf : QF (Done (M:=M)) := by
  unfold Done Terminates launchM stateM pushM F consN pairN tri run
  pra_matrix

omit [Model M] in
theorem returns (h : Term A) : Term (fun w => answer (A w)) := by
  refine termAt (a:=answer) ?_ h
  unfold answer closeVal launchM stateM pushM G consN pairN tri run; pra_matrix

theorem positive (ha : Term A) (hc : Term B) :
    QF (fun w => memM (sPosM (A w)) (B w) = O) :=
  .eq (binaryTerm (fun x y => memM (sPosM x) y)
    (by unfold memM sPosM node1M consN pairN tri F G; pra_matrix) ha hc) (.par _)

theorem offer (hc : Term A) (hx : Term B) (hp : Term U) (ht : Term V) :
    QF (fun w => Delivers (A w) (B w) (U w) (V w)) :=
  .conj (extends_qf hc (secondTerm hp)) (.conj (positive hx (secondTerm hp))
    (.imp (checks ht (secondTerm hp)) (checks (completeTerm hp ht) hc)))

theorem ask_term (hs : Term A) (hd : Term B) (hc : Term D) :
    Term (fun w => ask (A w) (B w) (D w)) :=
  pairTerm (.par Z) (pairTerm hs (pairTerm (.par Z) (pairTerm hd (pairTerm (.par Z) hc))))

theorem move_term (hs : Term A) (hd : Term B) (ha : Term J) (hb : Term K) (hq : Term L)
    (hr : Term N) (hc : Term D) :
    Term (fun w => move (A w) (B w) (J w) (K w) (L w) (N w) (D w)) :=
  pairTerm (.par O) (pairTerm hd (pairTerm hs (pairTerm (.par Z)
    (pairTerm ha (pairTerm hb (pairTerm hq (pairTerm hr hc)))))))

theorem solve_qf (h : Rules P R) (hs : Term A) (hd : Term B) (hc : Term D) :
    QF (fun w => Solve R (A w) (B w) (D w)) := by
  have j := ask_term hs hd hc
  have t := termAt end_term hd
  refine QF.imp (h.qf.use (pairTerm hs hc) hd) (.imp ?_
    (.conj (qfAt terminates_qf j) (checks (returns j) hc)))
  exact .eq (binaryTerm (fun x y => memM (sNegM x) y)
    (by unfold memM sNegM node1M consN pairN tri F G; pra_matrix)
    (atTerm _ (pairTerm hs (pairTerm (termAt fst_term t) (secondTerm t)))) hc) (.par _)

theorem travel_qf (h : Rules P R) (hs : Term A) (hd : Term B) (ha : Term J)
    (hb : Term K) (hq : Term L) (hr : Term N) (hc : Term D) (ht : Term U) :
    QF (fun w => Travel R (A w) (B w) (J w) (K w) (L w) (N w) (D w) (U w)) := by
  have j := move_term hs hd ha hb hq hr hc
  have t := termAt end_term hd
  have ap : Term (fun x : M => eApM (F x) (G x)) := by unfold eApM node2M consN pairN tri F G; pra_matrix
  have l := binaryTerm eApM ap (termAt fst_term t) ha
  have r := binaryTerm eApM ap (secondTerm t) hb
  have dir := QF.eq hr (.par Z)
  exact .imp (h.qf.use (pairTerm (termAt (a:=S) (by pra_matrix) hs) hc) hd)
    (.imp (.conj (h.qf.use (pairTerm hs hc) hq) (.eq (termAt end_term hq) (pairTerm ha hb)))
      (.imp (positive (choose_term dir l r) hc) (.conj (qfAt terminates_qf j)
        (offer hc (choose_term dir r l) (returns j) ht))))

#print axioms solve_qf
#print axioms travel_qf
end Jobs
end StockSponsor.PRA.Delayed.Paths
