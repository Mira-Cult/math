import FiniteOrderAnalysis.Internal.ApertureTelescopeJump
import FiniteOrderAnalysis.Internal.ApertureHeightLaunchGap

/-! Strict increase at each ceiling, and the literal selector game has
exactly the calibrated union height. All source proofs are literal
objects; the completeness argument does not select them effectively. -/
namespace Aperture.Levels
open Tree Bridge Descent Tier.Source
open Names.Mixed.Numerics.Telescope (jump)

theorem jumps (r : Nat) :
    ∃ i : Target.Input (r+4), i.code = Graded.Wide.program (r+1) ∧
      Target.tree i false = descent (Graded.Wide.historyOrder (r+1)) ∧
      ∀ old paid, Earlier (level (r+3) old) (Graded.cap (r+2) (Target.budget i).2 paid) := by
  obtain ⟨q,h⟩ := jump r
  let i : Target.Input (r+4) := ⟨_,q,h⟩
  have g (paid) := upper (by omega) i _ (Graded.Wide.decides _) paid
  refine ⟨i,rfl,(g false).1,?_⟩
  intro old paid rev
  have e := Tree.trans (g paid).2 rev
  exact (Graded.Wide.historyStrict (r+1)).2 (Tree.trans e
    (Tree.trans (fullVisible (k:=r+3) (by omega) old true).1 (launchWidth r true).2))

theorem growth (r : Nat) (old new : Bool) :
    Earlier (level (r+3) old) (level (r+4) new) := by
  obtain ⟨i,_,_,p⟩ := jumps r
  intro h
  exact p old true (Tree.trans (Earlier.le (properCap (k:=r+4) (by omega)
    (Target.budget i).2 new)) h)

theorem strictGrowth {k : Nat} (kg : 3 ≤ k) (old new : Bool) :
    Earlier (level k old) (level (k+1) new) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le kg
  rw [Nat.add_comm 3 r]; exact growth r old new

theorem allLaunches (full : Bool) : Same (horizon full) (Graded.capOmega full) :=
  (noLast full).mpr fun r => ⟨r+1,growth r full full⟩

theorem levelStrictUnion {k} (kg : 3 ≤ k) (old new : Bool) :
    Earlier (level k old) (horizon new) :=
  fun h => strictGrowth kg old new (Tree.trans (atLevel (k:=k+1) (by omega) _) h)

end Aperture.Levels
