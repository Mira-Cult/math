import OrdinalAnalysisAdaptersGroundReader436.RestrictedFirstInvariant
/-! Actual first-decoder selector graph preserves the bounded paired
invariant in the literal restricted calculus. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.FirstStep
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.CodedOmega (pairFormula)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx safe)
open FirstInvariant (Has unpack)
open FirstStepRead (test yes no testRead yesRead noRead)
def firstStepProgram : PR 2 := chooseZero test yes no
private def selectorArgs : Fin 3 → Term :=
  Fin.cases (v 20) (Fin.cases (v 21) (fun _=>v 22))
private def selectorGraph := graph SelectorGraph.selector selectorArgs (v 19)
private def shift6 (x : Nat) := if 12≤x then x+6 else x
private theorem shift6Inject : Function.Injective shift6 := by
  intro x y e
  by_cases a : 12≤x <;> by_cases b : 12≤y <;> simp [shift6,a,b] at e <;> omega
private theorem selectorRead : Derives false (.imp selectorGraph FirstInvariant.sel) :=
  L2Logic.RCA0.Rename.derives shift6 shift6Inject SelectorGraph.actualSelectorLaw

/-- Every checked first decoder step preserves the actual first-coordinate
invariant, using all the literal second-decoder reads and source selector. -/
theorem firstStepCanonical : Derives false (.imp (Has (v 1) (v 2))
    (.imp (value firstStepProgram 19) (Has (.succ (v 1)) (v 19)))) := by
  change D [] _
  apply assumeF
  intro old
  apply assumeF
  intro g
  have pairOld := unpack (more (value firstStepProgram 19) old)
  apply obtainEx pairOld (by decide) (by decide)
  intro ow
  apply obtainEx (more _ g) (by decide) (by decide)
  intro a
  apply obtainEx a (by decide) (by decide)
  intro b
  apply obtainEx b (by decide) (by decide)
  intro row
  have checkNew := mp (lift testRead) (left (left row))
  apply obtainEx checkNew (by decide) (by decide)
  intro new
  let N := pairFormula (v 10) (v 20) (.succ (v 1))
  have readYes := mp (mp (lift yesRead) (more _ (more _ (more _ (more _ (right ow))))))
    (more N (left (right (left row))))
  have readNo := mp (lift noRead) (more N (right (right (left row))))
  have chose := mp (lift selectorRead) (more N (right row))
  exact FirstInvariant.stepArithmetic
    (left (more _ (more _ (more _ (more _ (more _ (more _ old)))))))
    (more _ (more _ (more _ (more _ (left ow)))))
    (more _ (more _ (more _ (more _ (right ow))))) new readYes readNo chose

#print axioms firstStepCanonical
end Ground.Tuple.Edge.FirstStep
