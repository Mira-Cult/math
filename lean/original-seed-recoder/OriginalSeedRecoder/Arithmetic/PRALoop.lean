import OriginalSeedRecoder.Arithmetic.PRAPair
namespace Aperture.PRA
open Bridge Code

variable {M : Type} [Ops M] [Model M] {k : Nat}

def run (u : PR 1) (n s : M) := at2 (iterate u) n s

omit [Model M] in
@[pra_eval] theorem iterE (u : PR 1) (n z : M) : at2 (iterate u) n z = run u n z := rfl

@[pra_eval] theorem runZ (u : PR 1) (s : M) : run u Z s = s := by
  unfold run at2 iterate
  rw [Equations.recZ,Equations.proj]; rfl

@[pra_eval] theorem runS (u : PR 1) (i s : M) : run u (S i) s = at1 u (run u i s) := by
  unfold run at2 iterate
  rw [Equations.recS,oneE,Equations.proj]; rfl

theorem runPlus (u : PR 1) (i j s : M) :
    run u (i ⊕ₚ j) s = run u j (run u i s) := by
  refine Model.induction (fun n => run u (i ⊕ₚ n) s = run u n (run u i s)) (by pra_matrix) ?_ ?_ j
  · rw [addZ,runZ]
  · intro n ih; rw [addS,runS,ih,runS u n]

theorem runStable {u : PR 1} {s : M} (h : at1 u s = s) (n : M) : run u n s = s := by
  refine Model.induction (fun i => run u i s = s) (by pra_matrix) (runZ _ _) ?_ n
  intro i ih; rw [runS,ih,h]

theorem pad {u : PR 1} {s t n m : M} (h : run u n s = t)
    (frozen : at1 u t = t) (more : n ≤ₚ m) : run u m s = t := by
  have e := runPlus u n (m ⊖ₚ n) s
  rw [invSub _ _ more,h,runStable frozen] at e
  exact e

theorem skipEq (a u v : M) :
    at1 skip (pairN (consN a u) (consN a v)) = pairN u v := by
  unfold at1 skip
  rw [chooseE,oneE,Equations.proj]
  simp only [push,Fin.cases_zero,pra_eval,consN]
  rw [eqIfSame]
  · simp only [push,Fin.cases_zero,pra_eval,tail]
  · simp only [push,Fin.cases_zero,pra_eval,head]

theorem skipStop (a u : M) :
    at1 skip (pairN (consN a u) Z) = pairN (consN a u) Z := by
  unfold at1 skip
  simp only [push,Fin.cases_zero,pra_eval,consN]

theorem finalStop (a u : M) :
    at1 finalTest (pairN (consN a u) Z) = O := by
  unfold at1 finalTest O
  simp only [push,Fin.cases_zero,pra_eval,consN]

theorem skipSuccess {v w a u i : M}
    (h : run skip i (pairN v w) = pairN (consN a u) Z) (fuel : i ≤ₚ v) :
    at2 compareWords v w = O := by
  unfold at2 compareWords
  simp only [pra_eval,push,Fin.cases_zero]
  change at1 finalTest (run skip v (pairN v w)) = O
  rw [pad h (skipStop _ _) fuel,finalStop]

theorem live (w s : M) : at1 liveTest (pairN w (S s)) = O := by
  unfold at1 liveTest O
  simp only [push,Fin.cases_zero,pra_eval]

theorem advanceLive (f : PR 2) (a w s : M) :
    at1 (advance f) (pairN (consN a w) (S s)) =
    pairN w (at2 f s a) := by
  unfold at1 advance
  simp only [push,Fin.cases_zero,pra_eval,consN,head,tail]

theorem advanceStop (f : PR 2) (s : M) :
    at1 (advance f) (pairN Z s) = pairN Z s := by
  unfold at1 advance
  simp only [push,Fin.cases_zero,pra_eval]

def reverseStep : PR 1 := revStep (.proj 0)

theorem reverseOne (a w t : M) :
    at1 reverseStep (pairN (consN a w) t) = pairN w (consN a t) := by
  unfold at1 reverseStep revStep consN
  simp only [push,Fin.cases_zero,pra_eval,head,tail]
  unfold at1; rw [Equations.proj]; rfl

def roll (n w : M) := run reverseStep n (pairN w Z)

theorem reverseMany (n w : M) :
    at2 (revMap (.proj 0)) n w = G (roll n w) := by
  unfold at2 revMap roll reverseStep
  simp only [push, Fin.cases_zero,pra_eval]; rfl

end Aperture.PRA
