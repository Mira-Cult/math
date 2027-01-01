import GradedClockArithmetic.ClosedOpening.Lexical
import GradedClockArithmetic.ClosedOpening.ProgramLaws
import GradedClockArithmetic.ClosedOpening.ConeForm
import L2Logic.ConeUnion

/-!
# Fixed-width closed sentence for the all-choice order

Search terms · Π¹₁ comprehension | WO | extension-first comparator |
constituent minima | exact padding | transfinite induction

The sentence has no free variables. Its truth in the standard structure
and its derivability in the proof system are separate questions. The
derivation below still requires the active constituent root arguments.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ObjectOrder
open Aperture.Code Aperture.Bridge
open L2Logic L2Logic.Arithmetized L2Logic.Arithmetized.Cone
open L2Logic.ACA0.PRWellFoundedness L2Logic.Indexed
open PALogic.Spec.PA

def sentence (n d : Nat) : L2.Form := wfF (orderPR n d)

theorem closed (n d : Nat) :
    (sentence n d).freeNumVars = [] ∧ (sentence n d).freeSetVars = [] := by
  refine ⟨wfClosed _, ?_⟩
  simp only [sentence, wfF, L2.Form.freeSetVars, progF, allMemF, Relation.compileSetNames]
  rfl

theorem sameOrder (n d : Nat) :
    (fun y x => test (orderPR n d) y x = 1) = (K n d).lt := by
  funext y x
  apply propext
  rw [orderPR_exact]
  split <;> simp_all

theorem standard (n d : Nat) (a : PALogic.Spec.PA.Env) (s : L2.IndexEnv (Nat → Prop)) :
    (sentence n d).holdsIndexed standardMember a s := by
  apply (wfFStandardExact _ a s).mpr
  rw [sameOrder]
  exact (K n d).wf

def root (p : PR 1) := rootGood 1 (.check p) (.check compareWords)

/-- A conditional reduction to object sequents at fixed external n,d.
The arrow branch alone suffices at zero. The set variable is arbitrary. -/
theorem fromRoots {Θ : L2.Form → Prop} (n d : Nat)
    (arrow : ACA0.Derives Θ (root (arrowWordPR d)))
    (decorated : 0 < n → ACA0.Derives Θ (root (decoratedPR n d))) :
    ACA0.Derives Θ (sentence n d) := by
  apply woFromConstituents (orderPR n d) Lexical.comparator (ProgramLaws.padLaws n d) arrow
  unfold ProgramLaws.other
  split
  · exact arrow
  · exact decorated (by omega)

theorem certificate (n d : Nat)
    (arrow : Pi11CA0.Derives (root (arrowWordPR d)))
    (decorated : 0 < n → Pi11CA0.Derives (root (decoratedPR n d))) :
    ∃ c, Pi11CA0.check c (sentence n d) = true :=
  (Pi11CA0.derivesIffCheck _).mp (fromRoots n d arrow decorated)

theorem root_scope (p : PR 1) :
    (root p).freeNumVars = [] ∧ (root p).freeSetVars = [1,1,1] := by
  refine ⟨Relation.closedNumerical, ?_⟩
  unfold root rootGood
  rw [Relation.compileSetNames]
  rfl

theorem certificate_zero (d : Nat)
    (arrow : Pi11CA0.Derives (root (arrowWordPR d))) :
    ∃ c, Pi11CA0.check c (sentence 0 d) = true :=
  certificate 0 d arrow (fun h => False.elim ((Nat.lt_irrefl _) h))

end Aperture.Graded.Port.Numerical.ObjectOrder
