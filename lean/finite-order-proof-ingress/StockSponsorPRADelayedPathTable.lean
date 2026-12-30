import StockSponsorPRADelayedPathTraversal
/-!
**Search terms** · induction | EqSubst | historical Relate | uniform QF tests | recursive predicate with changing context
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

def Test₂ (p : M → M → Prop) := QF (fun x => p (F x) (G x))

theorem Test₂.use {p : M → M → Prop} {a b : M → M} (h : Test₂ p) (ha : Term a) (hb : Term b) :
    QF (fun x => p (a x) (b x)) := by
  have r := qfAt h (pairTerm ha hb)
  simp only [fstPair,sndPair] at r
  exact r

theorem Test₂.atRoof {p : M → M → Prop} (h : Test₂ p) (D : M) : QF (p D) :=
  h.use (.par D) .arg

theorem table (row : M → M → Prop → Prop → Prop → Prop → Prop)
    (h : QF (fun w : M => let x := F w; let t := F x; let b := G x;
      t ≠ Z ∧ row (G w) t (flag t b 1) (flag t b 2) (flag t b 3) (flag t b 4))) :
    ∃ P : M → M → Prop, Test₂ P ∧ ∀ D t, P D t ↔ t ≠ Z ∧
      row D t (P D (fieldM t 1)) (P D (fieldM t 2)) (P D (fieldM t 3)) (P D (fieldM t 4)) := by
  obtain ⟨q,e,eq⟩ := packQF h
  let f : PR 3 := two q (pair (pair (.proj 0) (.proj 1)) (one Aperture.Code.first (.proj 2)))
    (one second (.proj 2))
  refine ⟨fun D t => at2 (appendAt f) t (pairN D e) = Z,
    by unfold Test₂ pairN tri F G; pra_matrix,?_⟩
  intro D t
  let tab := at2 (tableAt f) t (pairN D e)
  have read : at2 (appendAt f) t (pairN D e) = at2 q (pairN (pairN t tab) D) e := by
    rw [appendAt_eq]
    unfold at3 f
    simp only [twoE,pairE,Equations.proj,oneE,fE,gE]
    change at2 q (pairN (pairN t tab) (F (pairN D e))) (G (pairN D e)) = _
    rw [fstPair,sndPair]
  dsimp only
  rw [read,eq]
  simp only [fstPair,sndPair]
  by_cases z : t = Z
  · simp only [z,ne_eq,not_true_eq_false,false_and]
  unfold flag tab
  rw [priorM_tableAtM _ _ (fieldM_lt_any z 1),priorM_tableAtM _ _ (fieldM_lt_any z 2),
    priorM_tableAtM _ _ (fieldM_lt_any z 3),priorM_tableAtM _ _ (fieldM_lt_any z 4)]

structure Digits (P : M → M → Prop) : Prop where
  qf : Test₂ P
  rows : ∀ C, Terms C (P C)

theorem digits : ∃ P : M → M → Prop, Digits P := by
  suffices h : ∃ P : M → M → Prop, Test₂ P ∧ ∀ C, Terms C (P C) by
    obtain ⟨P,t,r⟩ := h
    exact ⟨P,t,r⟩
  apply table (fun D t _ => termRow D t)
  dsimp only [termRow]
  refine QF.conj (by unfold F; pra_matrix) (.conj (by unfold Numeric.Safe wfEM closedEM fieldM F; pra_matrix)
    (.disj (.conj (by unfold fieldM F; pra_matrix) (.conj ?_ ?_)) ?_))
  · apply Covariance.support_qf
    · unfold G; pra_matrix
    all_goals unfold fieldM F; pra_matrix
  · have h := Covariance.guarded_qf (M:=M) (.par Z)
      (show Term (fun w : M => fieldM (F (F w)) 2) by unfold fieldM F; pra_matrix)
      (show Term (G (M:=M)) by unfold G; pra_matrix)
    simp only [Numeric.guard,condZ] at h
    exact h
  unfold flag valAtM run eSuccM eAddM eMulM node1M node2M consN pairN tri F G fieldM
  pra_matrix

variable {P : M → M → Prop} {C H : M}

theorem Digits.weaken (h : Digits P) (k : Keeps C H) : ∀ t, P C t → P H t := by
  apply strongQF
  · exact .imp (h.qf.atRoof _) (h.qf.atRoof _)
  intro t ih ht
  obtain ⟨nz,safe,step⟩ := (h.rows C t).mp ht
  refine (h.rows H t).mpr ⟨nz,safe,?_⟩
  have l := ih _ (fieldM_lt_any nz 2)
  have r := ih _ (fieldM_lt_any nz 3)
  rcases step with ⟨a,b,c⟩|u|⟨a,b,c⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact .inl ⟨a,Covariance.support_keep k b,k.mem c⟩
  · exact .inr (.inl u)
  · exact .inr (.inr (.inl ⟨a,b,l c⟩))
  · exact .inr (.inr (.inr (.inl ⟨a,b,l c,r d⟩)))
  exact .inr (.inr (.inr (.inr ⟨a,b,l c,r d⟩)))

#print axioms table
#print axioms digits
#print axioms Digits.weaken
end StockSponsor.PRA.Delayed.Paths
