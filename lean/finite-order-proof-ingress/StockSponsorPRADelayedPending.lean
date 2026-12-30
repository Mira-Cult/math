import StockSponsorPRADelayedJobTerms

/-!
**Search terms** · carry input | nearest pending tester | nested multiplication
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open Static (Rep)
open Static.Numerals (Gauge)
open RichGentzen (Br E Line)
variable {a b c d e : M → M}

open StockIndexedUnifiedPRTable (priorPR appendPR tablePR)
open StockIndexedUnifiedPRArithmetic (field)
open Aperture.Code (chooseZero constant eqIf)
open StockLegacyInitGate (equalEval)

-- Start follows the column to its nearest carry. Advance needs only its
-- current positive argument and creates a fresh carry at multiplication.
def needStep : PR 2 :=
  let p : PR 2 := .proj 0
  let t := field p 0
  chooseZero t (pair p (constant (Static.code E.zero)))
    (eqIf t (constant 3) (pair (field p 4) (field p 3)) (priorPR p (field p 4) (.proj 1)))

def demand (p : M) := at1 (appendPR needStep) p
def Pending (p H : M) := memM (sPosM (view (F (demand p)) (G (demand p)))) H = O

theorem demand_eq (p : M) :
    demand p = if fieldM p 0 = Z then pairN p eZeroM else
      if fieldM p 0 = lit 3 then pairN (fieldM p 4) (fieldM p 3) else demand (fieldM p 4) := by
  unfold demand
  rw [appendPR_eq]
  let g := push p (push (at1 (tablePR needStep) p) Fin.elim0)
  have g0 : g 0 = p := rfl
  have g1 : g 1 = at1 (tablePR needStep) p := rfl
  change eval needStep g = _
  simp only [needStep,chooseE,equalEval,fieldE,Equations.proj,g0,g1,pairE,priorE,constE]
  by_cases h : fieldM p 0 = Z
  · rw [h,condZ,ite_eq_left rfl]
    exact congrArg _ (StockD4OldRootSigned.named_lit (M:=M) E.zero).symm
  have nz : p ≠ Z := fun e => h (by rw [e,fieldM_Z])
  rw [condNZ h,ite_eq_right h,priorM_tableM _ (fieldM_lt_any nz 4)]

theorem pending_ground (w H : M) :
    Pending (gauge w) H ↔ memM (sPosM (eApM w eZeroM)) H = O := by
  unfold Pending
  rw [demand_eq,gauge,fieldM_node2_0,lit_zero,ite_eq_left rfl,fstPair,sndPair,
    view,top,arg,col,fieldM_node2_1,fieldM_node2_2,fold_zero]

theorem pending_layer (i : Nat) (t p H : M) (h : i ≠ 0) (k : i ≠ 3) :
    Pending (layer i t p) H ↔ Pending p H := by
  unfold Pending
  rw [demand_eq,layer,fieldM_node4_0,fieldM_node4_4,ite_eq_right (lit_ne k)]
  erw [ite_eq_right (lit_ne h)]

theorem pending_hold (c p H : M) :
    Pending (hold c p) H ↔ memM (sPosM (view p c)) H = O := by
  unfold Pending
  rw [demand_eq,hold,fieldM_node4_0,fieldM_node4_4,fieldM_node4_3,
    ite_eq_right (lit_ne_zero 2),ite_eq_left rfl,fstPair,sndPair]

theorem Pending.keep {p H K : M} (h : Pending p H) (k : Keeps H K) : Pending p K := k.mem h

theorem pendingQF (ha : Term a) (hb : Term b) : QF (fun x => Pending (a x) (b x)) := by
  have mem : QF (fun x : M => memM (sPosM (F x)) (G x) = O) := by
    unfold memM sPosM node1M consN pairN tri F G; pra_matrix
  have u : Term (fun x : M => F (demand x)) := by unfold demand F; pra_matrix
  have v : Term (fun x : M => G (demand x)) := by unfold demand G; pra_matrix
  simpa only [Pending,fstPair,sndPair] using qfAt mem (pairTerm (viewTerm (termAt u ha) (termAt v ha)) hb)

#print axioms demand_eq
#print axioms pendingQF
end StockSponsor.PRA.Delayed.Linked
