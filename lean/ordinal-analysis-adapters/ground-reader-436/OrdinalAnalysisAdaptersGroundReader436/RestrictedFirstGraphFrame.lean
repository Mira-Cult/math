import L2Logic.RCA0NumberRenaming
import PALogic.PRStableSubstitution
import OrdinalAnalysisAdaptersGroundReader436.RestrictedFirstStep
import L2Logic.PRCompilerRenaming
import PALogic.PRPositiveComposition
import PALogic.PRParameterSafety
import L2Logic.PAEmbedding
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTriangleGraph
/-! Checked bounded induction through the original first-coordinate
projection's actual primitive recursion trace. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.FirstGraphFrame
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (safe obtainEx assumeF unique slotIntro modulus residue lastSlotAt)
open FirstInvariant (Has base unpack)
variable {Γ : List Form}
def firstStep := graph FirstStep.firstStepProgram (pairTerms (v 18) (v 17)) (v 19)
def firstInitial := beginAt 15 (.eq .zero (v 18))
def firstMoves := advance 15 (v 14) firstStep
def firstBlock := block 15 (v 14) (v 12) (.eq .zero (v 18)) firstStep

private def swap (a b n : Nat) := if n=a then b else if n=b then a else n
private theorem swapInv (a b n : Nat) : swap a b (swap a b n) = n := by
  by_cases h : a=b
  · subst b; simp [swap]; split <;> simp_all
  · by_cases j : n=a <;> by_cases k : n=b <;> simp [swap,j,k,h,Ne.symm h] at *
private theorem swapInject (a b : Nat) : Function.Injective (swap a b) :=
  fun x y e => by simpa only [swapInv] using congrArg (swap a b) e
private def stepFrame (x : Nat) := swap 2 18 (swap 1 17 x)
private theorem stepFrameInject : Function.Injective stepFrame :=
  (swapInject 2 18).comp (swapInject 1 17)

private theorem positive : PALogic.PRRepresentation.PositiveComp FirstStep.firstStepProgram :=
  (PALogic.PRRepresentation.positiveCheckExact _).mp (by decide)
private theorem fLow (x : Nat) (h : x<19) : stepFrame x<19 := by
  by_cases a : x=1 <;> by_cases b : x=17 <;> by_cases c : x=2 <;> by_cases d : x=18 <;>
    simp [stepFrame,swap,a,b,c,d] at *; omega
private theorem fHigh (x : Nat) (h : 19≤x) : stepFrame x=x := by
  by_cases a : x=1 <;> by_cases b : x=17 <;> by_cases c : x=2 <;> by_cases d : x=18 <;>
    simp [stepFrame,swap,a,b,c,d] at *
private theorem graphRename : L2Logic.NumberRenaming.form stepFrame
    (value FirstStep.firstStepProgram 19) = firstStep := by
  unfold value firstStep graph
  rw [PALogic.PRRepresentation.ofPARename,
    PALogic.PRRepresentation.compileRenameAbove _ positive _ _ 19 stepFrame
      fLow fHigh (by decide) (by decide) (by decide)]
  have args : (fun i=>L2Logic.NumberRenaming.term stepFrame (pairTerms (v 2) (v 1) i)) =
      pairTerms (v 18) (v 17) := by
    funext i
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl <;> rfl
  rw [args]
  rfl

theorem frameLaw : Derives false
    (.imp (Has (v 17) (v 18)) (.imp firstStep (Has (.succ (v 17)) (v 19)))) := by
  have h := L2Logic.RCA0.Rename.derives stepFrame stepFrameInject FirstStep.firstStepCanonical
  change Derives false (L2Logic.NumberRenaming.form stepFrame
    (.imp (Has (v 1) (v 2)) (.imp (value FirstStep.firstStepProgram 19) (Has (.succ (v 1)) (v 19))))) at h
  simp only [L2Logic.NumberRenaming.form,graphRename] at h
  exact h

theorem stepSafe : SafeSubst0 17 (v 4) firstStep :=
  (L2Logic.ofPA_safeSubst0 _ _ _).mpr
    (PALogic.PRRepresentation.compileSafeBelow _ positive _ _ 17 4 (by decide) (by decide))

theorem stepAtFour :
    D [] (.imp (Has (v 4) (v 18))
      (.imp (firstStep.subst0 17 (v 4)) (Has (.succ (v 4)) (v 19)))) := by
  have safeAll : SafeSubst0 17 (v 4)
      (.imp (Has (v 17) (v 18)) (.imp firstStep (Has (.succ (v 17)) (v 19)))) :=
    ⟨safe rfl,stepSafe,safe rfl⟩
  exact all0Elim (lift (Derives.gen0 17 frameLaw)) (v 4) safeAll

#print axioms frameLaw
#print axioms stepAtFour
end Ground.Tuple.Edge.FirstGraphFrame
