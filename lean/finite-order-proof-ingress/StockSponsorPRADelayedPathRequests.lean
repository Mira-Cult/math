import StockSponsorPRADelayedPathChildren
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

open StockSetRefutePass (CodeRoof)

theorem up_term (hs : Term A) (hd : Term B) (hc : Term D) :
    Term (fun w => up (A w) (B w) (D w)) := by
  have e := termAt end_term hd
  have u : Term (fun w => source (A w) (B w) (D w)) :=
    pairTerm hs (pairTerm (termAt fst_term e) (pairTerm (secondTerm e) hc))
  let z := Rep.ofInput (id : CodeRoof → _)
  have l := atTerm z.Relate_goLeft.out.pr u
  have r := atTerm z.Relate_goRight.out.pr u
  unfold z at l r
  simp only [Linked.ReadSet.left_eval,Linked.ReadSet.right_eval,Rep_ofInput_M,
    RelateCodeModel.ReadRank.link] at l r
  have f := termAt fst_term l
  have g := termAt fst_term (secondTerm l)
  have q := termAt fst_term (secondTerm (secondTerm l))
  have H := secondTerm (secondTerm (secondTerm (secondTerm l)))
  have K := secondTerm (secondTerm (secondTerm (secondTerm r)))
  simp only [fstPair,sndPair] at f g q H K
  have clash : Term (fun w : M => trClashM (F w) (G w)) := by
    unfold trClashM node2M consN pairN tri F G; pra_matrix
  have a := termAt fst_term (secondTerm u)
  have b := termAt fst_term (secondTerm (secondTerm u))
  exact pairTerm (go_term hs hd f g q (.par Z) H (binaryTerm trClashM clash b g))
    (go_term hs hd f g q (.par O) K (binaryTerm trClashM clash a f))

theorem children_term : Term (children (M:=M)) := by
  unfold children unpack
  refine choose_term (.eq fst_term (.par Z)) (up_term ?_ ?_ ?_)
    (down_term ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals simp only [F,G] <;> pra_matrix

#print axioms children_term
end Jobs
end StockSponsor.PRA.Delayed.Paths
