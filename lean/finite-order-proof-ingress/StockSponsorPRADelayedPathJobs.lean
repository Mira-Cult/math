import StockSponsorPRADelayedPathTests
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

def pack (m s d C a b q r T : M) :=
  pairN m (pairN s (pairN d (pairN C (pairN a (pairN b (pairN q (pairN r T)))))))

abbrev Fn (M B : Type) := M → M → M → M → M → M → M → M → M → B

def unpack {B : Type} (f : Fn M B) (w : M) :=
  f (F w) (F (G w)) (F (G (G w))) (F (G (G (G w)))) (F (G (G (G (G w)))))
    (F (G (G (G (G (G w)))))) (F (G (G (G (G (G (G w)))))))
    (F (G (G (G (G (G (G (G w)))))))) (G (G (G (G (G (G (G (G w))))))))

theorem decode {B : Type} (f : Fn M B) (m s d C a b q r T : M) :
    unpack f (pack m s d C a b q r T) = f m s d C a b q r T := by
  simp only [unpack,pack,fstPair,sndPair]

theorem decompose (w : M) : ∃ m s d C a b q r T, w = pack m s d C a b q r T := by
  have e : w = unpack pack w := by simp only [unpack,pack,StockPairRaw.pair_eta]
  exact ⟨_,_,_,_,_,_,_,_,_,e⟩

def req (s d C : M) := pack Z s d C Z Z Z Z Z
def go (s d a b q r C T : M) := pack O s d C a b q r T
def Valid (R : M → M → Prop) := unpack (fun m s d C a b q r T =>
  (m = Z → Solve R s d C) ∧ (m ≠ Z → Travel R s d a b q r C T))
noncomputable def rank := unpack (M:=M) (fun m s d C a b q r _ =>
  at1 pathRank (if m = Z then ask s d C else move s d a b q r C))

theorem valid_test (h : Rules P R) : QF (Valid R) := by
  refine QF.conj (.imp (by unfold F; pra_matrix) (solve_qf h ?_ ?_ ?_))
    (.imp (by unfold F; pra_matrix) (travel_qf h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  all_goals simp only [F,G] <;> pra_matrix

theorem rank_term : Term (rank (M:=M)) := by
  refine atTerm pathRank (choose_term (.eq fst_term (.par Z))
    (ask_term ?_ ?_ ?_) (move_term ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  all_goals simp only [F,G] <;> pra_matrix

theorem req_valid (s d C : M) : Valid R (req s d C) ↔ Solve R s d C := by
  simp only [Valid,req,decode,ne_eq,not_true_eq_false,false_implies,true_implies,and_true]

theorem go_valid (s d a b q r C T : M) :
    Valid R (go s d a b q r C T) ↔ Travel R s d a b q r C T := by
  simp only [Valid,go,decode,oneNeZero,ne_eq,not_false_eq_true,false_implies,true_implies,true_and]

theorem req_rank (s d C : M) : rank (req s d C) = askRank s d := by
  rw [rank,req,decode,ite_eq_left rfl,rank_ask]

theorem go_rank (s d a b q r C T : M) : rank (go s d a b q r C T) = moveRank s d q := by
  rw [rank,go,decode,ite_eq_right oneNeZero,rank_move]

#print axioms valid_test
#print axioms rank_term
end Jobs
end StockSponsor.PRA.Delayed.Paths
