import StockSponsorPRADelayedPathSupplyQF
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

def Proves (P R : M → M → Prop) (d C T : M) := R (pairN Z C) d →
  Gives P C (F (ends d)) (G (ends d)) (expose d) T

def work (d C T : M) := pairN d (pairN C T)
def holds (P R : M → M → Prop) (w : M) := Proves P R (F w) (F (G w)) (G (G w))
noncomputable def firstJob (w : M) :=
  let d := F w
  let T := G (G w)
  work (fieldM d 1) (F (G w))
    (if fieldM d 0 = lit 5 then T else complete (F (expose (fieldM d 2))) T)
def nextJob (w : M) :=
  let d := F w
  work (fieldM d 2) (roof (fieldM d 1) (F (G w))) (G (G w))

theorem work_iff (d C T : M) : holds P R (work d C T) ↔ Proves P R d C T := by
  rw [holds,work,fstPair,sndPair,fstPair,sndPair]

theorem give_step (h : Rules P R) (d C T : M)
    (l : F (firstJob (work d C T)) <ₚ F (work d C T) → holds P R (firstJob (work d C T)))
    (r : F (nextJob (work d C T)) <ₚ F (work d C T) → holds P R (nextJob (work d C T))) :
    holds P R (work d C T) := by
  rw [work_iff]
  intro input
  obtain ⟨nz,_,_,c⟩ := (h.openAt ..).mp input
  have a := l (by simp only [firstJob,work,fstPair]; exact fieldM_lt_any nz 1)
  have b := r (by simp only [nextJob,work,fstPair]; exact fieldM_lt_any nz 2)
  simp only [holds,firstJob,nextJob,work,fstPair,sndPair] at a b
  rcases c with ⟨eq,m⟩|⟨eq,_,p⟩|⟨eq,u⟩|⟨eq,u,v,k⟩
  · rw [eq,ends,Numeric.ends_read,fstPair,sndPair]
    exact give_read m
  · rw [eq,ends_term,fstPair,sndPair]
    exact give_term p
  · have tag : fieldM d 0 = lit 5 := (congrArg (fun x => fieldM x 0) eq).trans (fieldM_node1_0 ..)
    rw [ite_eq_left tag] at a
    rw [eq,ends_flip,fstPair,sndPair,expose_flip]
    exact (a u).flip
  have tag : fieldM d 0 = lit 6 := (congrArg (fun x => fieldM x 0) eq).trans (fieldM_node2_0 ..)
  rw [tag,ite_eq_right (lit_ne (a:=6) (b:=5) (by decide))] at a
  rw [eq,ends_chain,fstPair,sndPair,expose_chain]
  have A := a u
  have B := b (h.weaken A.1 _ _ v)
  rw [k] at A
  exact A.chain h.digits B

theorem gives (h : Rules P R) (d C T : M) : Proves P R d C T := by
  have f : Term (F (M:=M)) := by unfold F; pra_matrix
  have c : Term (fun w : M => F (G w)) := by unfold F G; pra_matrix
  have t : Term (fun w : M => G (G w)) := by unfold G; pra_matrix
  have e : Term (fun d : M => F (expose d)) := by unfold expose F pairN tri; pra_matrix
  have p := termAt end_term f
  apply (work_iff d C T).mp
  refine binaryQF _ F firstJob nextJob ?_ f ?_ ?_ ?_ _
  · exact .imp (h.qf.use (pairTerm (.par Z) c) f) (gives_qf h.digits c (termAt f p)
      (secondTerm p) (termAt (a:=expose) (by unfold expose pairN tri; pra_matrix) f) t)
  · exact pairTerm (wordTerm 1 f) (pairTerm c (choose_term
      (.eq (wordTerm 0 f) (.par (lit 5))) t (completeTerm (termAt (a:=fun d => F (expose d)) e (wordTerm 2 f)) t)))
  · exact pairTerm (wordTerm 2 f) (pairTerm (append_term
      (secondTerm (termAt (a:=fun d => F (expose d)) e (wordTerm 1 f))) c) t)
  intro w
  have eta : w = work (F w) (F (G w)) (G (G w)) := by rw [work,StockPairRaw.pair_eta,StockPairRaw.pair_eta]
  rw [eta]
  exact give_step h _ _ _

theorem solve_zero (h : Rules P R) (d C : M) : Solve R Z d C := by
  intro ok neg
  obtain ⟨_,x,y,_⟩ := (h.openAt ..).mp ok
  obtain ⟨done,e⟩ := schedule d C
  refine ⟨done,?_⟩
  rw [e,output]
  have a := gives h d C (tailTree (F (ends d)) (G (ends d)) (roof d C) (G (expose d))) ok
  exact a.2.2 (a.2.1.finish h.digits x y (a.1.mem neg))

#print axioms gives
#print axioms solve_zero
end Base
end StockSponsor.PRA.Delayed.Paths
