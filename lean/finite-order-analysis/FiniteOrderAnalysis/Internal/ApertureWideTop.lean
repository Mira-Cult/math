import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import GradedClocks.Internal.ApertureNumeric
import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureGradedLinkCode
import GradedClocks.Internal.ApertureGradedBoxCode
import GradedClocks.Internal.ApertureGradedStateCode
import GradedClocks.Internal.ApertureGradedFaces
import GradedClocks.Internal.ApertureGradedWireCode
import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import GradedClocks.Internal.ApertureWideMap
import GradedClocks.Internal.ApertureWideStep
import GradedClocks.Internal.ApertureWideKernel
import GradedClocks.Internal.ApertureWideProgram
import GradedClocks.Internal.ApertureWideDual
import GradedClocks.Internal.ApertureWideDualKernel
import GradedClocks.Internal.ApertureWideOmega
import GradedClocks.Internal.ApertureWideLiteral

/-! Sanity check: adding the root back to the *linear order* adds
exactly one, even though the game's own tree already contains it. -/
namespace Aperture.Graded.Wide
open Aperture.KB Aperture.Descent Aperture.Tree

noncomputable def rooted := KB.order (capOmega true)

theorem last (n : Nat) : rooted.lt (n+1) 0 := by
  change earlier (capOmega true) (n+1) 0 = true
  simp [earlier,unpack,valid,before]

theorem noFirst (n : Nat) : ¬rooted.lt 0 n := by
  cases n with
  | zero => exact rooted.irrefl _
  | succ n => exact fun h => rooted.irrefl _ (rooted.trans h (last n))

theorem kept (n : Nat) : Same (check literalOrder n) (check rooted (n+1)) := by
  induction n using literalOrder.wf.induction with
  | h n ih =>
    rw [checkEq literalOrder, checkEq rooted]
    constructor
    · intro x
      refine ⟨x+1,?_⟩
      dsimp only
      by_cases e : literalOrder.lt x n
      · rw [ite_eq_left e,ite_eq_left (show rooted.lt (x+1) (n+1) from e)]
        exact (ih x e).1
      · rw [ite_eq_right e]; trivial
    · intro y
      cases y with
      | zero =>
        refine ⟨0,?_⟩
        dsimp only
        rw [ite_eq_right (noFirst _)]; trivial
      | succ x =>
        refine ⟨x,?_⟩
        dsimp only
        by_cases e : rooted.lt (x+1) (n+1)
        · rw [ite_eq_left e,ite_eq_left (show literalOrder.lt x n from e)]
          exact (ih x e).2
        · rw [ite_eq_right e]; trivial

theorem topCut : Same (descent literalOrder) (check rooted 0) := by
  rw [checkEq rooted]
  constructor
  · intro x
    refine ⟨x+1,?_⟩
    dsimp only
    rw [ite_eq_left (last x)]
    exact (kept x).1
  · intro y
    cases y with
    | zero =>
      refine ⟨0,?_⟩
      dsimp only
      rw [ite_eq_right (noFirst _)]; trivial
    | succ x =>
      refine ⟨x,?_⟩
      dsimp only
      rw [ite_eq_left (last x)]
      exact (kept x).2

theorem oneMoreRoot :
    Same (descent rooted) (Tree.node fun _ => descent literalOrder) := by
  constructor
  · intro i
    refine ⟨0,?_⟩
    dsimp only
    cases i with
    | zero => exact topCut.2
    | succ n => exact Tree.trans (kept n).2 (child (check literalOrder) n)
  · exact fun _ => ⟨0,topCut.1⟩

theorem extraRoot : Earlier (descent literalOrder) (descent rooted) :=
  fun h => Tree.strict (fun _ : Nat => descent literalOrder) 0 (Tree.trans oneMoreRoot.2 h)

#print axioms oneMoreRoot
#print axioms extraRoot
end Aperture.Graded.Wide
