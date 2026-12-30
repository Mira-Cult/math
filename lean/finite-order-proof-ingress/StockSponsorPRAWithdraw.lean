import StockSponsorPRACoding
import StockSponsorSeedDomain

/-!
**Search terms** · arbitrary PRA model | absorbing zero withdrawal |
withdrawPR | unitsPR | FomegaPR | checkPR | mark comparison

Elementary arbitrary-PRA-model equations for the actual Stock withdrawal
engine (`nextPR`, `nextOptPR`, `withdrawPR`), mark producer (`spendPR`,
`unitsPR`, `FomegaPR`, `seedPR`, `closedPR`), and raw comparator (`checkPR`).
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero eqIf ltIf)
open Aperture.PRA
open StockSponsor.Number (nextPR nextOptPR withdrawPR spendPR loadPR unitsPR
  fromSource FomegaPR imagePR closedPR checkPR)
open StockSponsorSeedDomain (seedPR)

variable {M : Type} [Ops M] [Model M] {k : Nat}

def withdrawM (n b : M) : M := at2 withdrawPR n b

theorem withdrawM_eq_iter (n b : M) : withdrawM n b = iterM nextOptPR n (S b) := by
  unfold withdrawM withdrawPR at2
  rw [twoE, Equations.proj, incE, Equations.proj]
  rfl

theorem withdrawM_Z (b : M) : withdrawM Z b = S b := by
  rw [withdrawM_eq_iter, iterM_Z]

theorem withdrawM_S (n b : M) : withdrawM (S n) b = at1 nextOptPR (withdrawM n b) := by
  rw [withdrawM_eq_iter, withdrawM_eq_iter, iterM_S]

theorem nextOptPR_eval (a : M) :
    at1 nextOptPR a = Aperture.PRA.cond a Z (at1 nextPR (Aperture.PRA.P a)) := by
  unfold at1 nextOptPR
  rw [chooseE, Equations.proj, Equations.zero, oneE, oneE, predE, Equations.proj]
  rfl

theorem nextOptPR_Z : at1 nextOptPR (Z : M) = Z := by
  rw [nextOptPR_eval, condZ]

theorem nextOptPR_S (b : M) : at1 nextOptPR (S b) = at1 nextPR b := by
  rw [nextOptPR_eval, condS, predS]

theorem nextPR_Z : at1 nextPR (Z : M) = Z := by
  unfold at1 nextPR
  rw [matchTagMiss]
  · rw [matchTagMiss]
    · rw [matchTagMiss]
      · exact Equations.zero _
      · rw [Equations.proj]; change fieldM (Z : M) 0 ≠ lit 3
        rw [fieldM_Z]; exact Ne.symm (lit_ne_zero 2)
    · rw [Equations.proj]; change fieldM (Z : M) 0 ≠ lit 2
      rw [fieldM_Z]; exact Ne.symm (lit_ne_zero 1)
  · rw [Equations.proj]; change fieldM (Z : M) 0 ≠ lit 1
    rw [fieldM_Z]; exact Ne.symm (lit_ne_zero 0)

theorem withdrawM_one (b : M) : withdrawM O b = at1 nextPR b := by
  rw [O, withdrawM_S, withdrawM_Z, nextOptPR_S]

theorem withdrawM_succ_zero (m : M) : withdrawM (S m) Z = Z := by
  rw [withdrawM_eq_iter, iterM_succ_left, nextOptPR_S, nextPR_Z, iterM_fixed nextOptPR_Z]

theorem withdrawM_zero_absorb {n b : M} (h : withdrawM n b = Z) :
    withdrawM (S n) b = Z := by
  rw [withdrawM_S, h, nextOptPR_Z]

theorem withdrawM_live_prior {n b : M} (h : withdrawM (S n) b ≠ Z) :
    withdrawM n b ≠ Z :=
  fun z => h (withdrawM_zero_absorb z)

theorem withdrawM_add_some {n m b c : M} (h : withdrawM n b = S c) :
    withdrawM (n ⊕ₚ m) b = withdrawM m c := by
  rw [withdrawM_eq_iter, iterM_plus, ← withdrawM_eq_iter, h, ← withdrawM_eq_iter]

theorem withdrawM_add_zero {n m b : M} (h : withdrawM n b = Z) :
    withdrawM (n ⊕ₚ m) b = Z := by
  rw [withdrawM_eq_iter, iterM_plus, ← withdrawM_eq_iter, h, iterM_fixed nextOptPR_Z]

theorem withdrawM_live_le {i j b : M} (le : i ≤ₚ j) (h : withdrawM j b ≠ Z) :
    withdrawM i b ≠ Z := by
  intro z
  apply h
  rw [← invSub i j le]
  exact withdrawM_add_zero z

theorem withdrawM_from_pred (n b : M) :
    withdrawM O (Aperture.PRA.P (withdrawM n b)) = withdrawM (S n) b := by
  rw [withdrawM_one, withdrawM_S]
  by_cases z : withdrawM n b = Z
  · rw [z, predZ, nextPR_Z, nextOptPR_Z]
  · rw [nextOptPR_eval, condNZ z]

theorem spendPRE (b n : PR k) (a : Fin k → M) :
    eval (spendPR b n) a = Aperture.PRA.P (withdrawM (eval n a) (eval b a)) := by
  rw [spendPR, oneE, twoE, predE]; rfl

theorem unitsPR_eval (img n : M) :
    at2 unitsPR img n = node3M 4 (Aperture.PRA.P (withdrawM n (at1 loadPR img))) n Z := by
  unfold at2 unitsPR
  rw [node3E, spendPRE, oneE, Equations.proj, Equations.proj, Equations.zero]
  rfl

theorem fromSource_eval (init : PR 1) (run : PR 2) (w n : M) :
    at2 (fromSource init run) w n = at2 run (at1 init w) n := by
  unfold at2 fromSource
  rw [twoE, oneE, Equations.proj, Equations.proj]; rfl

theorem closedPR_eval (p : M) :
    at1 closedPR p = at1 loadPR (at1 imagePR p) := by
  unfold at1 closedPR
  rw [oneE]; rfl

theorem FomegaPR_eval (p n : M) :
    at2 FomegaPR p n = at2 unitsPR (at1 imagePR p) n :=
  fromSource_eval imagePR unitsPR p n

theorem FomegaPR_raw (p n : M) :
    at2 FomegaPR p n = node3M 4 (Aperture.PRA.P (withdrawM n (at1 closedPR p))) n Z := by
  rw [FomegaPR_eval, unitsPR_eval, closedPR_eval]

theorem seedPR_eval (p : M) : at1 seedPR p = at2 FomegaPR p Z := by
  unfold at1 seedPR
  rw [twoE, Equations.proj, Equations.zero]; rfl

theorem unitsPR_zero (img : M) :
    at2 unitsPR img Z = node3M 4 (at1 loadPR img) Z Z := by
  rw [unitsPR_eval, withdrawM_Z, predS]

theorem seedPR_raw (p : M) :
    at1 seedPR p = node3M 4 (at1 closedPR p) Z Z := by
  rw [seedPR_eval, FomegaPR_raw, withdrawM_Z, predS]

theorem checkPR_node3 (c u d b v e : M) :
    at2 checkPR (node3M 4 c u d) (node3M 4 b v e) =
      Aperture.PRA.cond (v ⊖ₚ u)
        (Aperture.PRA.cond ((withdrawM (u ⊖ₚ v) b ⊖ₚ S c) ⊕ₚ (S c ⊖ₚ withdrawM (u ⊖ₚ v) b))
          (Aperture.PRA.cond (u ⊖ₚ v) (Aperture.PRA.cond (e ⊖ₚ d) Z O) O)
          Z)
        Z := by
  unfold at2 checkPR
  rw [eqIfSame]
  · have p0 : push (node3M 4 c u d) (push (node3M 4 b v e) Fin.elim0) 0 = node3M 4 c u d := rfl
    have p1 : push (node3M 4 c u d) (push (node3M 4 b v e) Fin.elim0) 1 = node3M 4 b v e := rfl
    rw [ltIfE, eqIf, chooseE, addE, subE, subE, twoE, subE, incE, ltIfE, ltIfE, incE,
      fieldE, fieldE, fieldE, fieldE, fieldE, fieldE, Equations.proj, Equations.proj,
      Equations.zero]
    simp only [p0, p1, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
    rfl
  · rw [node3E, fieldE, fieldE, fieldE, Equations.proj]
    simp only [push, Fin.cases_zero, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]

theorem checkPR_node3_iff {c u d b v e : M} :
    at2 checkPR (node3M 4 c u d) (node3M 4 b v e) = O ↔
      v ≤ₚ u ∧ withdrawM (u ⊖ₚ v) b = S c ∧ (v <ₚ u ∨ d <ₚ e) := by
  rw [checkPR_node3]
  constructor
  · intro h
    rcases leOrLt v u with hle | hgt
    · rw [show v ⊖ₚ u = Z from hle, condZ] at h
      have paid : withdrawM (u ⊖ₚ v) b = S c := by
        refine Classical.byContradiction (fun hne => ?_)
        have nz : (withdrawM (u ⊖ₚ v) b ⊖ₚ S c) ⊕ₚ (S c ⊖ₚ withdrawM (u ⊖ₚ v) b) ≠ Z := by
          intro ez
          have h1 : withdrawM (u ⊖ₚ v) b ≤ₚ S c := by
            have t := leParts (withdrawM (u ⊖ₚ v) b ⊖ₚ S c) (S c ⊖ₚ withdrawM (u ⊖ₚ v) b)
            rw [ez, LEq, subZ] at t; exact t
          have h2 : S c ⊖ₚ withdrawM (u ⊖ₚ v) b = Z := by
            have t := leParts' (withdrawM (u ⊖ₚ v) b ⊖ₚ S c) (S c ⊖ₚ withdrawM (u ⊖ₚ v) b)
            rw [ez, LEq, subZ] at t; exact t
          have w := invSub _ _ h1
          rw [h2, addZ] at w
          exact hne w
        rw [condNZ nz] at h
        exact zeroNeOne h
      rw [paid, subSelf, addZ, condZ] at h
      rcases ltOrEq hle with hlt | heq
      · exact ⟨hle, paid, .inl hlt⟩
      · rw [heq, subSelf, condZ] at h
        rcases leOrLt e d with hed | hde
        · rw [show e ⊖ₚ d = Z from hed, condZ] at h
          exact False.elim (zeroNeOne h)
        · exact ⟨hle, paid, .inr hde⟩
    · rw [ltDiff hgt, condS] at h
      exact False.elim (zeroNeOne h)
  · rintro ⟨hle, paid, hstrict⟩
    rw [show v ⊖ₚ u = Z from hle, condZ, paid, subSelf, addZ, condZ]
    rcases hstrict with hlt | hde
    · rw [ltDiff hlt, condS]
    · rcases ltOrEq hle with hlt | heq
      · rw [ltDiff hlt, condS]
      · rw [heq, subSelf, condZ, ltDiff hde, condS]

theorem checkPR_step_raw (c b n : M) :
    at2 checkPR (node3M 4 c (S n) Z) (node3M 4 b n Z) = O ↔ withdrawM O b = S c := by
  rw [checkPR_node3_iff, succSubSelf]
  exact ⟨fun h => h.2.1, fun h => ⟨leStep n, h, .inl (leR (S n))⟩⟩

theorem checkPR_units_step (img n : M) :
    at2 checkPR (at2 unitsPR img (S n)) (at2 unitsPR img n) = O ↔
      withdrawM (S n) (at1 loadPR img) ≠ Z := by
  rw [unitsPR_eval, unitsPR_eval, checkPR_step_raw, withdrawM_from_pred]
  constructor
  · intro h z
    rw [z] at h
    exact Equations.nz _ h.symm
  · intro h
    exact (pos h).symm

theorem checkPR_Fomega_step (p n : M) :
    at2 checkPR (at2 FomegaPR p (S n)) (at2 FomegaPR p n) = O ↔
      withdrawM (S n) (at1 closedPR p) ≠ Z := by
  rw [FomegaPR_eval, FomegaPR_eval, checkPR_units_step, closedPR_eval]

theorem checkPR_units_seed (img n : M) :
    at2 checkPR (at2 unitsPR img (S n)) (at2 unitsPR img Z) = O ↔
      withdrawM (S n) (at1 loadPR img) ≠ Z := by
  rw [unitsPR_eval, unitsPR_zero, checkPR_node3_iff, subZ]
  constructor
  · intro h z
    rw [z] at h
    exact Equations.nz _ h.2.1.symm
  · intro h
    exact ⟨leZ (S n), (pos h).symm, .inl (leSucc (leZ n))⟩

theorem checkPR_Fomega_seed (p n : M) :
    at2 checkPR (at2 FomegaPR p (S n)) (at1 seedPR p) = O ↔
      withdrawM (S n) (at1 closedPR p) ≠ Z := by
  rw [seedPR_eval, FomegaPR_eval, FomegaPR_eval, checkPR_units_seed, closedPR_eval]

theorem checkPR_Fomega_order (p i j : M) :
    at2 checkPR (at2 FomegaPR p j) (at2 FomegaPR p i) = O ↔
      i <ₚ j ∧ withdrawM j (at1 closedPR p) ≠ Z := by
  rw [FomegaPR_raw, FomegaPR_raw, checkPR_node3_iff]
  constructor
  · rintro ⟨hle, paid, hstrict⟩
    have hlt : i <ₚ j := by
      rcases hstrict with hlt | hzz
      · exact hlt
      · exact False.elim (notLT Z hzz)
    have hlive : withdrawM j (at1 closedPR p) ≠ Z := by
      intro zj
      by_cases zi : withdrawM i (at1 closedPR p) = Z
      · rw [zi, predZ, ltDiff hlt, withdrawM_succ_zero] at paid
        exact Equations.nz _ paid.symm
      · have step := withdrawM_add_some (n := i) (m := j ⊖ₚ i)
          (b := at1 closedPR p) (c := Aperture.PRA.P (withdrawM i (at1 closedPR p))) (pos zi).symm
        rw [invSub i j hle] at step
        rw [← step, zj] at paid
        exact Equations.nz _ paid.symm
    exact ⟨hlt, hlive⟩
  · rintro ⟨hlt, hlive⟩
    have hle : i ≤ₚ j := leTrans (leStep i) hlt
    have hi : withdrawM i (at1 closedPR p) ≠ Z := withdrawM_live_le hle hlive
    have paid : withdrawM (j ⊖ₚ i) (Aperture.PRA.P (withdrawM i (at1 closedPR p))) =
        S (Aperture.PRA.P (withdrawM j (at1 closedPR p))) := by
      have step := withdrawM_add_some (n := i) (m := j ⊖ₚ i)
        (b := at1 closedPR p) (c := Aperture.PRA.P (withdrawM i (at1 closedPR p))) (pos hi).symm
      rw [invSub i j hle] at step
      rw [← step, pos hlive]
    exact ⟨hle, paid, .inl hlt⟩

#print axioms withdrawM_add_some
#print axioms checkPR_Fomega_step
#print axioms checkPR_Fomega_seed
#print axioms checkPR_Fomega_order

end StockSponsor.PRA
