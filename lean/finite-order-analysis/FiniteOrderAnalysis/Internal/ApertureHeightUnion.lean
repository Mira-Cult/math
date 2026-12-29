import FiniteOrderAnalysis.Internal.ApertureHeightHorizon

/-! The upper claim is about the actual observed tree and the lower about
the first failing edge, not an unspecified existential witness. -/
namespace Aperture.Levels
open Tree Bridge Descent Tier.Source Batch

def Served (t : Tree Nat) (C : Codec) :=
  Strategy.Exact (path C (Batch.bit C) t 0 0) t ∧
  Strategy.Exact (path C (receipt C) t 0 0) t

theorem served (t : Tree Nat) (C : Codec) : Served t C :=
  ⟨Strategy.exactService (bitSep _) _,Strategy.exactService (receiptSep _) _⟩

theorem onProof {k : Nat} (kg : 3 ≤ k) (i : Present k) (C : Codec) :
    let m := i.toInput
    let t := Target.tree m false
    t = descent (order i) ∧ bounded (order i) t whole ∧ covers (order i) t whole ∧
      t ≼ Graded.cap (k-2) (Target.budget m).2 false ∧ Served t C := by
  obtain ⟨e,h⟩ := upper kg i.toInput _ (represents i) false
  dsimp only
  rw [e]
  exact ⟨rfl,rootBound _,rootCovers _,h,served _ C⟩

theorem proofSup {k : Nat} (kg : 3 ≤ k) (full : Bool) (u : Tree Nat) :
    level k full ≼ u ↔ ∀ i : Present k, Target.tree i.toInput false ≼ u := by
  rw [strict kg]
  exact forall_congr' fun i => by rw [(onProof kg i diagonal).1]

theorem strictUnion (full : Bool) (u : Tree Nat) :
    horizon full ≼ u ↔ ∀ k, 3 ≤ k → ∀ i : Present k, Target.tree i.toInput false ≼ u := by
  rw [horizonSpec]
  exact ⟨fun h k kg => (proofSup kg full u).mp (h k kg),
    fun h k kg => (proofSup kg full u).mpr (h k kg)⟩

end Aperture.Levels
