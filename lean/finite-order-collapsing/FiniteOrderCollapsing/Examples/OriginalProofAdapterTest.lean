import FiniteOrderCollapsing.Structural.OriginalProofAdapter
import ArithmeticCalculus.Builder

namespace FiniteTrace.OriginalProofAdapterTest
open Aperture.LK (N R D z s mem allN someN thenF both eq no realI given save fst atN exE exI pair pa closed)
open Aperture Aperture.Tier.Source
open Z3Source
open FiniteTrace.OriginalProofAdapter

-- Existing ordinary zero-order Stock proof from the source admission test.
-- Its proof-builder result is checked by the original literal infer.
def pairCode (i x : N) : N :=
  fun g => .add (.mul (.add (i g) (x g)) (.add (i g) (x g))) (i g)
def value (g : R) (i x : N) := mem (pairCode i x) g
def total (g : R) := allN fun i => someN (value g i)
def unique (g : R) := allN fun i => allN fun x => allN fun y =>
  thenF (both (value g i x) (value g i y)) (eq x y)
def bad (g : R) (i x y : N) :=
  both (value g i x) (both (value g (s i) y) (no (eq (s z) z)))
def proofBuilder : D :=
  realI fun g => given (both (total g) (unique g)) fun h =>
    save (fst h) fun t =>
      exE (atN t z) fun x hx =>
        exE (atN t (s z)) fun y hy =>
          exI (fun i => someN fun w0 => someN fun v => bad g i w0 v) z
            (exI (fun w0 => someN fun v => bad g z w0 v) x
              (exI (bad g z x) y (pair hx (pair hy (atN (pa .succNeZero) z)))))

def zeroCode : Bridge.PR 2 := .zero
def zeroProof : Pf := closed proofBuilder
theorem zeroChecked : infer (Ctx.empty 2) zeroProof =
    some ⟨[], [Bridge.WO (Formula.formula zeroCode)]⟩ := by decide
def zeroInput : Target.Input 2 := ⟨zeroCode,zeroProof,zeroChecked⟩

theorem literalBound : proofBound? 2 zeroCode zeroProof = some (proofBound zeroInput) :=
  accepted zeroInput
theorem zeroBoundLegal : StagedBH.legal StagedOperatorBound.spec 0 (proofBound zeroInput) = true :=
  proofBoundLegal zeroInput
theorem zeroExactRuns :
    Pure.Runs (Pure.start (readerTerm zeroInput)) (Target.tree zeroInput false) :=
  originalRuns zeroInput

#eval (proofBound? 2 zeroCode zeroProof).map StagedBH.Term.stage
#eval (proofBound? 2 zeroCode zeroProof).map fun t => t.supports.length
#print axioms zeroChecked
#print axioms literalBound
#print axioms zeroBoundLegal
#print axioms zeroExactRuns
end FiniteTrace.OriginalProofAdapterTest
