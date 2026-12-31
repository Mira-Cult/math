import PRALogic.Completeness
import OriginalSeedRecoder.Arithmetic.PRAHistory

/-! Every numerical digit generator determines a genuine primitive-recursive
history append trajectory. An initial prefix may have any PR-produced
length. This module proves the scan equation and literal comparison in
all PRA models, not just the standard naturals. The histories are not
assumed legal for a machine. Legality is a separate protocol invariant. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.GeneratedWords
open Bridge Code Object

/-- Reverse accumulator for the initial segment of a PR digit sequence.
The generator takes stage first, then the input. -/
def backwards (digit : PR 2) : PR 2 := .recN .zero
  (inc (pair (two digit (.proj 1) (.proj 2)) (.proj 0)))

/-- Forward word, evaluated by reversing precisely the generated length. -/
def forward (digit : PR 2) : PR 2 :=
  two (revMap (.proj 0)) (.proj 0) (backwards digit)

def stageWord (digit : PR 2) (offset : PR 1) : PR 2 :=
  two (forward digit) (add (.proj 0) (one offset (.proj 1))) (.proj 1)

section Model
variable {M : Type} [Ops M] [Model M]

theorem backZero (d : PR 2) (x : M) : at2 (backwards d) Z x = Z := by
  unfold backwards at2
  rw [Equations.recZ,Equations.zero]

theorem backSucc (d : PR 2) (x n : M) :
    at2 (backwards d) (S n) x =
      consN (at2 d n x) (at2 (backwards d) n x) := by
  unfold backwards at2
  rw [Equations.recS]
  simp only [pra_eval,consN,push,Fin.cases_zero]
  rfl

theorem eventEq (d : PR 2) (x n : M) :
    History.event (backwards d) x n = at2 d n x := by
  rw [History.event,backSucc,headCons]

theorem trace (d : PR 2) (x : M) : History.Trace (backwards d) x :=
  ⟨backZero d x, fun n => by rw [backSucc,eventEq]⟩

theorem forwardEq (d : PR 2) (x n : M) :
    at2 (forward d) n x = History.word (backwards d) x n := by
  unfold forward at2
  rw [twoE,Equations.proj,reverseMany]
  rfl

theorem stageEq (d : PR 2) (offset : PR 1) (x n : M) :
    at2 (stageWord d offset) n x = History.word (backwards d) x (n ⊕ₚ at1 offset x) := by
  unfold stageWord at2
  simp only [pra_eval]
  rw [forwardEq]
  rfl

theorem prefixScan (d : PR 2) (offset : PR 1) (x n : M) :
    let i := n ⊕ₚ at1 offset x
    run skip i (pairN (at2 (stageWord d offset) (S n) x)
      (at2 (stageWord d offset) n x)) = pairN (consN (at2 d i x) Z) Z := by
  rw [stageEq,stageEq,addSucc]
  simpa only [eventEq] using History.skipTrace (trace d x) (n ⊕ₚ at1 offset x)

theorem compare (d : PR 2) (offset : PR 1) (x n : M) :
    at2 compareWords (at2 (stageWord d offset) (S n) x)
      (at2 (stageWord d offset) n x) = O := by
  apply skipSuccess (h := prefixScan d offset x n)
  rw [stageEq,addSucc]
  exact leTrans (leStep _) (History.enough (trace d x) _)
end Model

def matrix (d : PR 2) (offset : PR 1) : Fm :=
  .eq (.two compareWords
    (.two (stageWord d offset) (Tm.var 1).succ (.var 0))
    (.two (stageWord d offset) (.var 1) (.var 0))) (.succ .zero)

/-- Actual literal object-PRA derivation of one-step proper-extension
descent for any specified numerical digit generator and PR prefix length. -/
theorem descent (d : PR 2) (offset : PR 1) :
    Derives plain [] (matrix d offset) := by
  apply complete
  intro M ops model _ ν _
  simp only [matrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  exact compare d offset (ν 0) (ν 1)

#print axioms prefixScan
#print axioms descent
end Aperture.PRA.GeneratedWords
