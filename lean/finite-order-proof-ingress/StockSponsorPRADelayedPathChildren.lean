import StockSponsorPRADelayedPathJobs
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

open Upper (source freshA freshB)
open Linked.ReadSet (L lhs rhs)

def up (s d C : M) :=
  let w := source s d C
  let a := freshA w
  let b := freshB w
  let q := node2M 0 a b
  pairN (go s d a b q Z (Linked.ReadSet.L w) (trClashM (rhs w) b))
    (go s d a b q O (Linked.ReadSet.R w) (trClashM (lhs w) a))

def walk (s d e a b q r C T : M) :=
  let H := onward s d a b q r C
  pairN (go s d a b q r C (rest s e b b (both q) r H T)) (go s e b b (both q) r H T)

def back (s d e a b q r C T : M) :=
  let H := onward s e b b (both q) r C
  pairN (go s e b b (both q) r C (rest s d a b q r H T)) (go s d a b q r H T)

noncomputable def down (s d a b q r C T : M) :=
  let x := fieldM d 1
  let y := fieldM d 2
  if fieldM d 0 = lit 0 then pairN (req s q (readRoof s x y a b C)) Z
  else if fieldM d 0 = lit 5 then pairN (go s x b a (node1M 5 q) (toggle r) C T) Z
  else if r = Z then walk s x y a b q r C T else back s x y a b q r C T

noncomputable def children := unpack (M:=M) (fun m s d C a b q r T =>
  if m = Z then up (Aperture.PRA.P s) d C else down s d a b q r C T)

theorem go_term (hs : Term A) (hd : Term B) (ha : Term J) (hb : Term K) (hq : Term L)
    (hr : Term N) (hc : Term D) (ht : Term U) :
    Term (fun w => go (A w) (B w) (J w) (K w) (L w) (N w) (D w) (U w)) :=
  pairTerm (.par O) (pairTerm hs (pairTerm hd (pairTerm hc (pairTerm ha (pairTerm hb
    (pairTerm hq (pairTerm hr ht)))))))

omit [Model M] in
theorem both_term (hq : Term L) : Term (fun w => both (L w)) :=
  termAt (a:=both) (by unfold both node2M node1M consN pairN tri; pra_matrix) hq

theorem chains (hs : Term A) (hd : Term B) (he : Term V) (ha : Term J) (hb : Term K)
    (hq : Term L) (hr : Term N) (hc : Term D) (ht : Term U) :
    Term (fun w => walk (A w) (B w) (V w) (J w) (K w) (L w) (N w) (D w) (U w)) ∧
    Term (fun w => back (A w) (B w) (V w) (J w) (K w) (L w) (N w) (D w) (U w)) := by
  let l := secondTerm (returns (move_term hs hd ha hb hq hr hc))
  let r := secondTerm (returns (move_term hs he hb hb (both_term hq) hr hc))
  exact ⟨pairTerm (go_term hs hd ha hb hq hr hc
    (completeTerm (returns (move_term hs he hb hb (both_term hq) hr l)) ht))
    (go_term hs he hb hb (both_term hq) hr l ht),
    pairTerm (go_term hs he hb hb (both_term hq) hr hc
    (completeTerm (returns (move_term hs hd ha hb hq hr r)) ht))
    (go_term hs hd ha hb hq hr r ht)⟩

theorem read_term (hs : Term A) (hx : Term B) (hy : Term V) (ha : Term J) (hb : Term K)
    (hq : Term L) (hc : Term D) :
    Term (fun w => req (A w) (L w) (readRoof (A w) (B w) (V w) (J w) (K w) (D w))) := by
  let l := pairTerm ha (pairTerm hb (pairTerm hq (pairTerm (.par Z) hc)))
  have v := termAt Linked.ReadSet.target_term (pairTerm hs (pairTerm hx (pairTerm hy l)))
  unfold Linked.ReadSet.targetChild Linked.ReadSet.pack Linked.ReadSet.level Linked.ReadSet.lhs
    Linked.ReadSet.rhs Linked.ReadSet.frame at v
  simp only [fstPair,sndPair] at v
  have c := secondTerm (secondTerm (secondTerm v))
  simp only [sndPair] at c
  exact pairTerm (.par Z) (pairTerm hs (pairTerm hq (pairTerm c (.par _))))

theorem down_term (hs : Term A) (hd : Term B) (ha : Term J) (hb : Term K) (hq : Term L)
    (hr : Term N) (hc : Term D) (ht : Term U) :
    Term (fun w => down (A w) (B w) (J w) (K w) (L w) (N w) (D w) (U w)) := by
  have x := wordTerm 1 hd
  have y := wordTerm 2 hd
  have c := chains hs x y ha hb hq hr hc ht
  have f := termAt (a:=node1M 5) (by unfold node1M consN pairN tri; pra_matrix) hq
  have r := choose_term (.eq hr (.par Z)) (.par O) (.par Z)
  exact choose_term (.eq (wordTerm 0 hd) (.par (lit 0)))
    (pairTerm (read_term hs x y ha hb hq hc) (.par Z))
    (choose_term (.eq (wordTerm 0 hd) (.par (lit 5)))
      (pairTerm (go_term hs x hb ha f r hc ht) (.par Z)) (choose_term (.eq hr (.par Z)) c.1 c.2))

#print axioms down_term
end Jobs
end StockSponsor.PRA.Delayed.Paths
