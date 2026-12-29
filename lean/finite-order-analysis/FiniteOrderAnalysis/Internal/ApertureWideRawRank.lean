import FiniteOrderAnalysis.Internal.ApertureWideRawBlocks
import FiniteOrderAnalysis.Internal.ApertureOmegaHorizon
import FiniteOrderAnalysis.Internal.ApertureWideSlices
import FiniteOrderAnalysis.Internal.ApertureWideTop

/-! Removing the single terminal root of the KB order is essential.
In contrast, the *tree* uses its actual grade selector as a move. -/
namespace Aperture.Graded.Wide
open Aperture.KB Aperture.Bridge Aperture.Descent Aperture.Tree

def subLabel (p : Word) := label p - 1

theorem recoverLabel {p : Word} (h : p ≠ []) : subLabel p + 1 = label p := by
  have q : label p ≠ 0 := by
    intro e
    have t := congrArg unpack e
    rw [label,unpack_pack,unpack] at t
    exact h (by simpa using congrArg List.reverse t)
  unfold subLabel
  omega

theorem stripLabels {t : Tree Nat} {p : Word} (h : p ≠ [])
    (l : Labels (order (capOmega true)) label t p) :
    Labels literalOrder subLabel t p := by
  induction t generalizing p with
  | leaf => trivial
  | node k ih =>
    intro i
    refine ⟨?_,ih i (by simp) (l i).2⟩
    change (order (capOmega true)).lt (subLabel (i::p) + 1) (subLabel p + 1)
    rw [recoverLabel (p := i::p) (by simp),recoverLabel h]
    exact (l i).1

theorem belowLiteral : capOmega true ≼ descent literalOrder := by
  refine compareRanks literalOrder ?_ (rootCovers literalOrder)
  intro g
  have h := ((labels (capOmega true)) g).2
  exact ⟨_,True.intro,labelBound (stripLabels (p := [g]) (by simp) h)⟩

open Aperture.Levels
theorem belowBlocks : descent literalOrder ≼ descent Omega.rootless :=
  Omega.descends inject fun h => (character Omega.agrees _ _).mp (orderedInject h)

theorem exactLiteral (full : Bool) : Same (descent literalOrder) (horizon full) := by
  refine ⟨Tree.trans belowBlocks (Omega.exactRootless full).1,?_⟩
  refine Tree.trans ?_ belowLiteral
  apply (horizonSpec full _).mpr
  intro k kg
  apply (levelSpec k full _).mpr
  exact fun d => Tree.trans (Graded.fullBound _ _ _) (capToOmega _ d true).1

theorem literalLaunch (full : Bool) : Same (descent literalOrder) (capOmega full) :=
  ⟨Tree.trans (exactLiteral full).1 (allLaunches full).1,
   Tree.trans (allLaunches full).2 (exactLiteral full).2⟩

theorem literalCuts (full : Bool) (t : Tree Nat) :
    Earlier t (horizon full) ↔ ∃ i, Same t (position literalOrder i) := by
  rw [← initial]
  exact ⟨fun h e => h (Tree.trans (exactLiteral full).2 e),
    fun h e => h (Tree.trans (exactLiteral full).1 e)⟩

theorem escapes (q : Z3Source.Pf) : ¬ InUnion literal q :=
  fun h => (within true h literalSpec).2.2.2.2 (exactLiteral true).2

theorem proofImage {k : Nat} (kg : 3 ≤ k) (i : Present k) :
    let m := i.toInput
    let d := (Tier.Source.Target.budget m).2
    ∃ f, Graded.Raw.Lifted (Tier.Source.Target.program m) (Tier.Source.Target.fits m) (Levels.order i) (k-2) f ∧
      ∀ y x, test literal (seat (k-2) d (pack (f y))) (seat (k-2) d (pack (f x))) =
        test i.code y x := by
  obtain ⟨f,h,r⟩ := Levels.embed kg i
  exact ⟨f,h,fun y x => (fullSlice _ _ _ _).trans (r y x)⟩

#print axioms literalLaunch
#print axioms literalCuts
#print axioms escapes
#print axioms proofImage
#print axioms belowLiteral
#print axioms belowBlocks
#print axioms exactLiteral
end Aperture.Graded.Wide
