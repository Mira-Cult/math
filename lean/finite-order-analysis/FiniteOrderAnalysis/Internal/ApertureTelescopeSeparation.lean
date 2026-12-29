import FiniteOrderAnalysis.Internal.ApertureTelescopeGrowth

/-! This is a separation of actual stock assertions, not a scan of
the sorts mentioned in one derivation. All proof codes are allowed. -/
namespace Aperture.Levels
open Z3Source Tree Bridge Descent Tier.Source
open Names.Mixed.Numerics.Telescope (jump)

def AtCeiling (r n : Nat) :=
  ∃ q : Pf, infer (Ctx.empty n) q =
    some ⟨[],[WO (Formula.formula (Graded.Wide.program (r+1)))]⟩

theorem notEarlier (r : Nat) : ¬ AtCeiling r (r+3) := by
  rintro ⟨q,h⟩
  let i : Target.Input (r+3) := ⟨_,q,h⟩
  have g : 3 ≤ r+3 := by omega
  have u := (upper g i _ (Graded.Wide.decides _) true).2
  have p := (levelSpec (r+3) true _).mp (Tree.refl _) (Target.budget i).2
  exact (Graded.Wide.historyStrict (r+1)).2
    (Tree.trans (Tree.trans u p) (launchWidth r true).2)

theorem sharp (r n : Nat) : AtCeiling r n ↔ r+4 ≤ n := by
  constructor
  · rintro ⟨q,h⟩
    apply Classical.byContradiction
    intro e
    exact notEarlier r ⟨q,Support.liftCheck h (by omega)⟩
  · intro e
    obtain ⟨q,h⟩ := jump r
    exact ⟨q,Support.liftCheck h e⟩

theorem minimalProof {r n : Nat} {q : Pf} (h : infer (Ctx.empty n) q =
    some ⟨[],[WO (Formula.formula (Graded.Wide.program (r+1)))]⟩) :
    r+4 ≤ Support.proof q := by
  have t : AtCeiling r (Support.level q) :=
    ⟨q,(Support.finiteSupport q _).mpr ⟨n,h⟩⟩
  have e := (sharp r _).mp t
  unfold Support.level at e
  omega

end Aperture.Levels
