import PRALogic.Completeness
import OriginalSeedRecoder.Arithmetic.PRAHistory

/-! Representation-level append correctness for the public literal forward
history comparator. A state stores a natural-number reverse word and its
length. Appending a digit is exactly cons on the reverse word and a
successor of the length. The proof works for every model number, so does
not require a standard finite meta-level list or an externally proved WF
order. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.AppendWords
open Bridge Code Object
variable {M : Type} [Ops M] [Model M]

def reverse (n r acc : M) := run reverseStep n (pairN r acc)

theorem reverseAny (c : M) :
    at1 reverseStep c = pairN (tail (F c)) (consN (head (F c)) (G c)) := by
  unfold reverseStep revStep at1
  simp only [pra_eval,consN,tail,head,push,Fin.cases_zero]
  simp [at1,Equations.proj,push]

theorem reverseZero (r a : M) : reverse Z r a = pairN r a := by
  unfold reverse
  rw [runZ]

theorem reverseSucc (n r a : M) :
    reverse (S n) r a =
      pairN (tail (F (reverse n r a)))
        (consN (head (F (reverse n r a))) (G (reverse n r a))) := by
  unfold reverse
  rw [runS]
  exact reverseAny _


/-- The two reversals process exactly the same digits. The accumulator
in the larger word starts with the new final digit. At each step we
prepend the same next digit to both, preserving the exact skip result. -/
theorem scans (r a : M) : ∀ n,
    F (reverse n r (consN a Z)) = F (reverse n r Z) ∧
    run skip n (pairN (G (reverse n r (consN a Z))) (G (reverse n r Z))) =
      pairN (consN a Z) Z ∧
    n ≤ₚ G (reverse n r (consN a Z)) := by
  refine Model.induction (fun n =>
    F (reverse n r (consN a Z)) = F (reverse n r Z) ∧
    run skip n (pairN (G (reverse n r (consN a Z))) (G (reverse n r Z))) =
      pairN (consN a Z) Z ∧ n ≤ₚ G (reverse n r (consN a Z))) ?_ ?_ ?_
  · unfold reverse F G
    pra_matrix
  · rw [reverseZero,reverseZero,fstPair,fstPair,sndPair,sndPair,runZ]
    exact ⟨rfl,rfl,leZ _⟩
  · intro n h
    obtain ⟨same,sk,le⟩ := h
    rw [reverseSucc,reverseSucc,fstPair,fstPair,sndPair,sndPair,same]
    refine ⟨rfl,?_,?_⟩
    · rw [History.runFirst,skipEq,sk]
    · exact leTrans (leSucc le) (consGrows _ _)

theorem rollAppend (r a n : M) :
    roll (S n) (consN a r) = reverse n r (consN a Z) := by
  unfold roll reverse
  rw [History.runFirst,reverseOne]

theorem directScan (r a n : M) :
    run skip n (pairN (G (roll (S n) (consN a r))) (G (roll n r))) =
      pairN (consN a Z) Z ∧ n ≤ₚ G (roll (S n) (consN a r)) := by
  rw [rollAppend]
  exact (scans r a n).2

/-- The literal numerical comparison of recovered chronological histories.
No assumption on the raw reverse code or the length counter is needed. -/
theorem directDescent (r a n : M) :
    at2 compareWords (at2 (revMap (.proj 0)) (S n) (consN a r))
      (at2 (revMap (.proj 0)) n r) = O := by
  rw [reverseMany,reverseMany]
  exact skipSuccess (directScan r a n).1 (directScan r a n).2

def pairTerm (x y : Tm) : Tm := .two (Code.pair (.proj 0) (.proj 1)) x y
def consTerm (a r : Tm) : Tm := (pairTerm a r).succ
def matrix : Fm :=
  .eq (.two compareWords
    (.two (revMap (.proj 0)) (Tm.var 1).succ (consTerm (.var 2) (.var 0)))
    (.two (revMap (.proj 0)) (.var 1) (.var 0))) (.succ .zero)

theorem literal : Derives plain [] matrix := by
  apply complete
  intro M o m _ ν _
  simp only [matrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,consTerm,pairTerm]
  have pairEq : at2 (Code.pair (.proj 0) (.proj 1)) (ν 2) (ν 0) =
      pairN (ν 2) (ν 0) := by
    unfold at2
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  rw [pairEq]
  exact directDescent (ν 0) (ν 2) (ν 1)

#print axioms scans
#print axioms directDescent
#print axioms literal
end Aperture.PRA.AppendWords
