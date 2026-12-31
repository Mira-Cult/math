import GradedClocks.Internal.ApertureOrder

namespace NativeQuery.ReaderRankUpper
open Aperture Aperture.Tree Aperture.Descent
noncomputable section
open scoped Classical

/-- The genuine history tree (children indexed by their numerical
codes); unavailable indices alias a real child and empty branching is
a leaf. Its rank is therefore the supremum of genuine child ranks + 1. -/
def historyTree (E : Order) (R : Nat → Nat → Prop)
    (lower : ∀ w v, R w v → E.lt v w) : Nat → Tree Nat := by
  classical
  exact E.wf.fix fun w rec =>
    if h : ∃ v, R w v then .node fun v =>
      if hv : R w v then rec v (lower w v hv)
      else rec h.choose (lower w _ h.choose_spec)
    else .leaf

theorem historyTreeSpec (E : Order) (R : Nat → Nat → Prop)
    (lower : ∀ w v, R w v → E.lt v w) (w : Nat) :
    (if h : ∃ v, R w v then
      historyTree E R lower w = .node (fun v =>
        if R w v then historyTree E R lower v
        else historyTree E R lower h.choose)
     else historyTree E R lower w = .leaf) := by
  classical
  unfold historyTree
  rw [WellFounded.fix_eq]
  split <;> simp_all

theorem historyTreeBound (E : Order) (R : Nat → Nat → Prop)
    (lower : ∀ w v, R w v → E.lt v w) (w : Nat) :
    bounded E (historyTree E R lower w) (below E w) := by
  classical
  induction w using E.wf.induction with
  | h w ih =>
    unfold historyTree
    rw [WellFounded.fix_eq]
    split
    next h =>
      intro v
      dsimp only
      split
      next hv => exact ⟨v,lower w v hv, ih v (lower w v hv)⟩
      next _ => exact ⟨h.choose,lower w _ h.choose_spec,ih _ (lower w _ h.choose_spec)⟩
    next _ => trivial

theorem historyTreeBelow (E : Order) (R : Nat → Nat → Prop)
    (lower : ∀ w v, R w v → E.lt v w) (w : Nat) :
    historyTree E R lower w ≼ descent E := by
  have h := historyTreeBound E R lower w
  apply compareRanks E _ (rootCovers E)
  cases eq : historyTree E R lower w with
  | leaf => trivial
  | node f =>
    rw [eq] at h
    intro j
    obtain ⟨a,_,ha⟩ := h j
    exact ⟨a,True.intro,ha⟩

end
#print axioms historyTreeSpec
#print axioms historyTreeBound
#print axioms historyTreeBelow
end NativeQuery.ReaderRankUpper
