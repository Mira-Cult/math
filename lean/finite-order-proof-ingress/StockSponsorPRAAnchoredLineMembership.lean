import StockSponsorPRAAnchoredLine

/-! A signed occurrence at an actual bounded model index entails ordinary
membership. This direction does not reselect any arithmetic input. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta)
open Aperture.PRA.StockWordFields (tail_model)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTableAt (tableAt)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

theorem original_membership {F i : M} (fit : i <ₚ at1 lenPR F) :
    memM (valAtM i F) F = O := by
  let x := valAtM i F
  have hwalk : ∀ k : M, k ≤ₚ i → memM x (run tailPR (i ⊖ₚ k) F) = O := by
    refine Model.induction (fun k => k ≤ₚ i → memM x (run tailPR (i ⊖ₚ k) F) = O)
      (by unfold LEq memM run; pra_matrix) ?_ ?_
    · intro _
      rw [subZ]
      have ne : run tailPR i F ≠ Z := run_tail_ne_zero fit
      conv => lhs; arg 2; rw [← cons_eta (run tailPR i F) ne]
      have hx : Aperture.PRA.head (run tailPR i F) = x := rfl
      rw [memM_cons,ite_eq_left hx]
    · intro k ih hSk
      have hk : k ≤ₚ i := leTrans (leStep k) hSk
      let n := i ⊖ₚ S k
      have hs : i ⊖ₚ k = S n := sub_pred_of_lt hSk
      have hSni : S n ≤ₚ i := by
        rw [← hs]
        conv => rhs; rw [← invSub k i hk]
        exact leParts' k (i ⊖ₚ k)
      have hnl : n <ₚ at1 lenPR F := leTrans hSni (leTrans (leStep i) fit)
      have ne : run tailPR n F ≠ Z := run_tail_ne_zero hnl
      have hPrev := ih hk
      rw [hs,runS,tail_model] at hPrev
      change memM x (run tailPR n F) = O
      conv at hPrev => lhs; arg 2; rw [← cons_eta (run tailPR n F) ne,tailCons]
      conv => lhs; arg 2; rw [← cons_eta (run tailPR n F) ne]
      exact memM_cons_tail hPrev
  have h := hwalk i (leR i)
  rwa [subSelf,runZ] at h

theorem line_membership (d F : M) (h : HypOK d F) :
    memM (sPosM (eEqM (fieldM d 1) (fieldM d 2))) F = O := by
  have e := original_membership h.2.1
  rwa [h.2.2] at e

theorem check_tag0 (d F : M) (tag : fieldM d 0 = lit 0) :
    at2 checkPR d F = O ↔ HypOK d F := by
  let v := push d (push F Fin.elim0)
  change eval (pAnd lineCheckPR (StockIndexedUnifiedPRTableAt.appendAt checkStepPR)) v = O ↔ _
  rw [pAndE,ite_one_iff]
  change lineCheckM d F = O ∧ at2 (StockIndexedUnifiedPRTableAt.appendAt checkStepPR) d F = O ↔ _
  rw [appendAt_eq]
  have hstep : at3 checkStepPR d (at2 (tableAt checkStepPR) d F) F = at2 checkAtPR d F := by
    let a := push d (push (at2 (tableAt checkStepPR) d F) (push F Fin.elim0))
    change eval checkStepPR a = _
    have a0 : eval (.proj 0 : PR 3) a = d := by rw [Equations.proj]; rfl
    have a2 : eval (.proj 2 : PR 3) a = F := by rw [Equations.proj]; rfl
    rw [checkStepPR,pMatchIte,a0,ite_eq_left tag,twoE,a0,a2] <;> rfl
  rw [hstep,checkAt_exact,lineCheckM_rec,ite_eq_left tag]
  exact ⟨fun p => p.2,fun p => ⟨line_membership d F p,p⟩⟩

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.original_membership
#print axioms StockSponsor.PRA.Anchored.check_tag0
