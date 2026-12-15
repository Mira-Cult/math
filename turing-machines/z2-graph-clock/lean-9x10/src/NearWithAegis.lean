import NearPayload
import MatrixBridge619Subset
import Z2BM4.Converse.MatrixWellOrder

namespace NearWithAegis
open Z2LexicalBM4Shadow
open Z2LexicalClosedBookBM4
open YesMetaZFC.BMS.StabilityFrame

theorem tracksPath {a b : Matrix} {w : List Nat} (p : Path a w b) :
    ∀ x : GeneratedArray, LegacySeed.tracks x a → ∃ y, LegacySeed.tracks y b := by
  induction p with
  | nil _ =>
      intro x hx
      exact ⟨x,hx⟩
  | @step a n ns b ok changed tail ih =>
      intro x hx
      have edge : LegacySeed.One (expand a n) a :=
        ⟨n, .step ok changed (.nil (LegacySeed.starts tail))⟩
      obtain ⟨y, _, hy⟩ := LegacySeed.oneArray hx edge
      exact ih y hy

theorem registeredNear (h : Nat) :
    ∃ y : GeneratedArray, LegacySeed.tracks y (NearGeneratedRoute.near (h+2)) := by
  obtain ⟨x,hx⟩ := LegacySeed.baseArray h
  exact tracksPath (replay_sound (NearPayload.allHeightReplay h)) x hx

/-- Unconditional in the external Lean metatheory, using the exact public
    matrix theorem imported by Aegis #619's PublishedMatrix. -/
theorem nearAccessible (h : Nat) :
    Acc Strict (NearGeneratedRoute.near (h+2)) := by
  obtain ⟨x,hx⟩ := registeredNear h
  apply LegacySeed.strictOfOne
  exact LegacySeed.pull LegacySeed.oneArray
    (Z2BM4.RowReflection.matrixWellOrder.wellFounded.apply x) hx

#print axioms registeredNear
#print axioms nearAccessible
end NearWithAegis
