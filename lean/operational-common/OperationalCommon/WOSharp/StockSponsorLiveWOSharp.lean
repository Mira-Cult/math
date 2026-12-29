import OperationalCommon.WOForced.StockSponsorLiveWOForced
import FiniteOrderAnalysis.Internal.ApertureBasalEnvelope
import FiniteOrderAnalysis.Internal.ApertureHeightHorizon


/-!
**Search terms** · exact intrinsic adaptive round complexity of source witness
extraction at each finite order and Zω. Works for any solution to each
problem instance. No uniform solver, shared strategy, minimum, or
effective selection of strategies assumed.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Rounds
open Tree Levels Tier.Source

variable {k : Nat}

/-- This is a property of the sequent's binary formula, independent of
how a proof was compiled or which admissible proof of it was used. -/
def Forces (p : PR 2) (t : Tree Nat) :=
  ∀ {A : Type} (s : Tree A), Wins (test p) (fun _ => True) s → ¬ s ≼ t

theorem pays (i : Target.Input k) : Wins (test i.code) (fun _ => True) (Target.tree i false) :=
  exactWins (Target.first i)

theorem bounded (g : 2 ≤ k) (i : Target.Input k) (pulse full : Bool) :
    Earlier (Target.tree i pulse) (level k full) := by
  intro h
  exact Zero.properCap g _ full (Tree.trans h (Tree.trans
    (Tier.Native.Ask.Static.fixedAll i pulse) (Graded.fullBound _ _ pulse)))

theorem demands (g : 2 ≤ k) (t : Tree Nat) (full : Bool) :
    Earlier t (level k full) ↔ ∃ i : Target.Input k, Forces i.code t := by
  constructor
  · intro h
    have a : ¬ ∀ d, Graded.cap (k-2) d full ≼ t := fun v => h ((levelSpec _ _ _).mpr v)
    obtain ⟨d,b⟩ := Classical.not_forall.mp a
    obtain ⟨p,hp,_⟩ := Zero.interleave g d
    refine ⟨Zero.input d p hp,?_⟩
    intro A s w u
    exact b (Tree.trans (Graded.fullBound _ _ _) (Tree.trans (forced w) u))
  · rintro ⟨i,h⟩ r
    exact h _ (pays i) (Tree.trans (bounded g i false full).le r)

theorem inside (k : Nat) (full : Bool) : level k full ≼ horizon full := by
  apply (levelSpec k full _).mpr
  intro d
  have l : k-2 ≤ (k+3)-2 := by omega
  exact Tree.trans (Graded.gradeMono l d full)
    ((levelSpec (k+3) full _).mp (atLevel (by omega : 3 ≤ k+3) full) d)

theorem union (t : Tree Nat) (full : Bool) :
    Earlier t (horizon full) ↔ ∃ k, 2 ≤ k ∧ ∃ i : Target.Input k, Forces i.code t := by
  constructor
  · intro h
    have a : ¬ ∀ k, 3 ≤ k → level k full ≼ t := fun v => h ((horizonSpec _ _).mpr v)
    obtain ⟨k,b⟩ := Classical.not_forall.mp a
    have g : 2 ≤ k := by
      apply Classical.byContradiction
      intro hs
      exact b (fun _ => by omega)
    exact ⟨k,g,(demands g t full).mp fun r => b (fun _ => r)⟩
  · rintro ⟨k,g,a⟩ v
    exact (demands g _ _).mpr a (Tree.trans (inside k full) v)

#print axioms demands
#print axioms union

end Rounds

end StockSponsor.Live.WOEditor
