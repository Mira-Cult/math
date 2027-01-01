import OriginalSeedRecoder.Arithmetic.PRAPair
namespace Aperture.PRA
open Bridge Code

variable {M : Type} [Ops M] [Model M] {k : Nat}

/-! The primitive-recursive iteration interface is shared with every
PRA model. In particular only the canonical Packed.iterE rewrite is
registered; duplicate iteration definitions interfere with the
pra_eval normal form. -/
export Packed (run iterE runZ runS runPlus runStable pad)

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
