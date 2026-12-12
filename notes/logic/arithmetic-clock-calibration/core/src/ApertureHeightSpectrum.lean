import ApertureHeightUnion
import ApertureTierSame

/-! The optional closed-seed interpretation uses a separate theorem.
All stock-order comparisons are already proved in HeightUnion and its
predecessors, without invoking any seed-rank surjectivity assumption. -/
namespace Aperture.Levels
open Tree Bridge Descent Tier.Source
open Tier.Prune (Spectrum)
variable {k : Nat} (kg : 3 ≤ k)

section Finite
include kg

theorem programmed (d : Nat) : Spectrum (k-2) (descent (Graded.Code.historyOrder (k-2) d)) := by
  obtain ⟨p,hp⟩ := Names.Mixed.Numerics.Colours.Machine.each k kg d
  exact Tier.Prune.fixedOrder (input d p hp) kg _ (character (Graded.Code.decides _ _))

theorem seedEarlier {t : Tree Nat} (h : Spectrum (k-2) t) (full : Bool) :
    Earlier t (level k full) := by
  obtain ⟨d,b⟩ := Tier.Prune.paid h
  exact fun r => properCap kg d full (Tree.trans (Tree.trans r b) (Graded.fullBound _ _ _))

theorem rank (full : Bool) (t : Tree Nat) :
    Earlier t (level k full) ↔ ∃ v, Spectrum (k-2) v ∧ Same t v := by
  constructor
  · intro below
    obtain ⟨d,x,eq⟩ := (cuts kg full t).mp below
    exact (programmed kg d).down (((initial _ _).mpr ⟨x,eq⟩).le)
  · rintro ⟨v,h,s⟩ b
    exact seedEarlier kg h full (Tree.trans b s.1)

theorem numerical (full : Bool) (u : Tree Nat) :
    level k full ≼ u ↔ ∀ t, Spectrum (k-2) t → Tree.node (fun _ => t) ≼ u := by
  constructor
  · intro h t p
    exact Tree.trans (Tier.Prune.treeBelow (seedEarlier kg p full)) h
  · intro h
    apply (history kg full _).mpr
    intro d
    exact Tree.trans (Tree.child (fun _ => _) 0) (h _ (programmed kg d))

end Finite

theorem recoverThree (full : Bool) : Same (level 3 full) (limit full) := by
  have kg : 3 ≤ 3 := Nat.le_refl _
  exact ⟨(numerical kg _ _).mpr ((Tier.Prune.numerical _ _).mp (Tree.refl _)),
    (Tier.Prune.numerical _ _).mpr ((numerical kg _ _).mp (Tree.refl _))⟩

theorem rankUnion (full : Bool) (t : Tree Nat) :
    Earlier t (horizon full) ↔ ∃ k, 3 ≤ k ∧ ∃ v, Spectrum (k-2) v ∧ Same t v := by
  rw [allCuts]
  constructor
  · rintro ⟨k,g,h⟩
    exact ⟨k,g,(rank g full _).mp ((cuts g full _).mpr h)⟩
  · rintro ⟨k,g,h⟩
    exact ⟨k,g,(cuts g full _).mp ((rank g full _).mpr h)⟩

theorem numericalUnion (full : Bool) (u : Tree Nat) :
    horizon full ≼ u ↔ ∀ k, 3 ≤ k → ∀ t, Spectrum (k-2) t → Tree.node (fun _ => t) ≼ u := by
  rw [horizonSpec]
  exact ⟨fun h k g => (numerical g full _).mp (h k g),
    fun h k g => (numerical g full _).mpr (h k g)⟩

end Aperture.Levels
