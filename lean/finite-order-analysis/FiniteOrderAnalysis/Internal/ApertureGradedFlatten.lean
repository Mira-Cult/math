import GradedClocks.Internal.ApertureTierBudget
import GradedClocks.Internal.ApertureSupremum
import GradedClocks.Internal.ApertureOrder

/-! The flattened union and the two genuine launch questions.
There is exactly one additional condition for their rank equality:
the family of grade suprema must have no last rank. -/
namespace Aperture.Graded.Flatten
open Aperture.Tree
noncomputable section

def level (g : Nat) (pulse : Bool) := sup (fun d => cap g d pulse)
def flat (pulse : Bool) := sup (fun r => level (r+1) pulse)
def choices (g : Nat) (pulse : Bool) := Tree.node (fun d => cap g d pulse)
def next (u : Tree Nat) := Tree.node (fun _ => u)

theorem nonzero (g : Nat) (pulse : Bool) : cap g 0 pulse ≠ .leaf := by
  unfold cap
  change branch (fun op => pulse || prompt op) (.run .dot [.launch])
    (Graded.accessible (clockStops g 0)) ≠ Tree.leaf
  rw [unfoldBranch]
  cases pulse <;> simp [prompt]

theorem levelSpec (g : Nat) (pulse : Bool) (u : Tree Nat) :
    level g pulse ≼ u ↔ ∀ d, cap g d pulse ≼ u :=
  ⟨fun h d => Tree.trans (member (fun n => cap g n pulse) d) h, least (f := fun n => cap g n pulse) (nonzero g pulse)⟩

theorem flatSpec (pulse : Bool) (u : Tree Nat) :
    flat pulse ≼ u ↔ ∀ r, level (r+1) pulse ≼ u :=
  ⟨fun h d => Tree.trans (member (fun n => level (n+1) pulse) d) h, least (f := fun n => level (n+1) pulse) (by intro h; cases h)⟩

theorem levelFlat (g : Nat) (pulse : Bool) : level g pulse ≼ flat pulse := by
  apply (levelSpec _ _ _).mpr
  intro d
  exact Tree.trans (gradeMono (Nat.le_succ g) d pulse)
    (Tree.trans (member (fun n => cap (g+1) n pulse) d)
      (member (fun r => level (r+1) pulse) g))

theorem nodeLe {f : Nat → Tree Nat} {u : Tree Nat}
    (h : ∀ d, Earlier (f d) u) : Tree.node f ≼ u := by
  cases u with
  | leaf => exact False.elim (h 0 True.intro)
  | node k => exact fun d => predecessor.mp (h d)

theorem levelChoices (g : Nat) (pulse : Bool) : level g pulse ≼ choices g pulse :=
  (levelSpec _ _ _).mpr fun d => child (fun i => cap g i pulse) d

theorem forward (pulse : Bool) : flat pulse ≼ capOmega pulse :=
  (flatSpec _ _).mpr fun r => Tree.trans (levelChoices (r+1) pulse)
    (child (fun i => choices i pulse) (r+1))

theorem ceiling (pulse : Bool) : capOmega pulse ≼ next (next (flat pulse)) := by
  intro g
  refine ⟨0, ?_⟩
  intro d
  exact ⟨0,Tree.trans (member (fun i => cap g i pulse) d) (levelFlat g pulse)⟩

/-- Examples witnessing this must be for different **grades**, not merely
larger guard widths. The next witnessing grade need not be the adjacent one. -/
def NoLast (pulse : Bool) :=
  ∀ r, ∃ s, Earlier (level (r+1) pulse) (level (s+1) pulse)

theorem grow (pulse : Bool) (h : NoLast pulse) (g : Nat) :
    Earlier (level g pulse) (flat pulse) := by
  obtain ⟨s,up⟩ := h g
  have weak : level g pulse ≼ level (g+1) pulse := by
    apply (levelSpec _ _ _).mpr
    intro d
    exact Tree.trans (gradeMono (Nat.le_succ g) d pulse) (member (fun n => cap (g+1) n pulse) d)
  exact fun rev => up (Tree.trans (levelFlat (s+1) pulse) (Tree.trans rev weak))

theorem criterion (pulse : Bool) : Same (flat pulse) (capOmega pulse) ↔ NoLast pulse := by
  constructor
  · rintro ⟨_,rev⟩ r
    have impossible : ¬ (flat pulse ≼ level (r+1) pulse) := fun h =>
      strict (fun i => choices i pulse) (r+1)
        (Tree.trans rev (Tree.trans h (levelChoices (r+1) pulse)))
    exact Classical.not_forall.mp (fun h => impossible ((flatSpec _ _).mpr h))
  · intro h
    refine ⟨forward pulse,nodeLe ?_⟩
    intro g
    obtain ⟨s,hs⟩ := Classical.not_forall.mp (fun a =>
      grow pulse h g ((flatSpec _ _).mpr a))
    have bound : choices g pulse ≼ level (s+1) pulse := by
      apply nodeLe
      intro d rev
      exact hs (Tree.trans rev (member (fun i => cap g i pulse) d))
    exact fun rev => grow pulse h (s+1) (Tree.trans rev bound)

/-- A uniform upper for one whole level by one concrete cap,
plus strict escape at the next level, suffices. -/
theorem byDriver (pulse : Bool)
    (driver : ∀ g, ∃ r d, level (g+1) pulse ≼ cap (r+1) d pulse)
    (escape : ∀ r d, Earlier (cap (r+1) d pulse) (level (r+1) pulse)) :
    Same (flat pulse) (capOmega pulse) := by
  apply (criterion pulse).mpr
  intro g
  obtain ⟨r,d,h⟩ := driver g
  exact ⟨r,fun rev => escape r d (Tree.trans rev h)⟩

def ProperWidths (pulse : Bool) :=
  ∀ r d, Earlier (cap (r+1) d pulse) (level (r+1) pulse)

theorem widthNode (pulse : Bool) (p : ProperWidths pulse) (r : Nat) :
    Same (choices (r+1) pulse) (level (r+1) pulse) :=
  ⟨nodeLe (p r), levelChoices _ _⟩

theorem oneBound (pulse : Bool) (p : ProperWidths pulse) :
    capOmega pulse ≼ next (flat pulse) := by
  intro g
  refine ⟨0,?_⟩
  have weak : choices g pulse ≼ choices (g+1) pulse :=
    fun d => ⟨d,gradeMono (Nat.le_succ g) d pulse⟩
  exact Tree.trans weak
    (Tree.trans (widthNode pulse p g).1 (levelFlat (g+1) pulse))

theorem finalCase (pulse : Bool) (p : ProperWidths pulse) (last : ¬NoLast pulse) :
    Same (capOmega pulse) (next (flat pulse)) := by
  have e : Earlier (flat pulse) (capOmega pulse) := fun h =>
    last ((criterion pulse).mp ⟨forward pulse,h⟩)
  exact ⟨oneBound pulse p,nodeLe (fun _ => e)⟩

#print axioms widthNode
#print axioms oneBound
#print axioms finalCase
#print axioms criterion
#print axioms byDriver
end
end Aperture.Graded.Flatten
