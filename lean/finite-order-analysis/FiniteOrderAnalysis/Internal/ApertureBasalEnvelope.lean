import FiniteOrderAnalysis.Internal.ApertureBasalComparison

/-! The staged control join contributes a successor at each width.
It does not change the calibrated supremum: every finite join can be
paid for by a later *rank*, without presuming monotonicity in width. -/
namespace Aperture.Levels.Zero
open Tree Bridge Descent Tier.Source
variable {k : Nat}

theorem covered {t : Tree Nat} (full : Bool)
    (lt : Earlier t (level k full)) : ∃ d, t ≼ Graded.cap (k-2) d full := by
  have failure : ¬ ∀ d, Graded.cap (k-2) d full ≼ t := fun h => lt ((levelSpec _ _ _).mpr h)
  obtain ⟨d,hd⟩ := Classical.not_forall.mp failure
  exact ⟨d,Earlier.le hd⟩

variable (kg : 2 ≤ k)
include kg

theorem properCap (d : Nat) (full : Bool) : Earlier (Graded.cap (k-2) d true) (level k full) :=
  fun h => (Graded.Code.historyStrict (k-2) d).2 ((history kg full _).mp h d)

theorem proper (i : Present k) (full : Bool) : Earlier (descent (order i)) (level k full) :=
  fun h => properCap kg _ full (Tree.trans h (upper i.toInput _ (represents i) true).2)

theorem properHistory (d : Nat) (full : Bool) :
    Earlier (descent (Graded.Code.historyOrder (k-2) d)) (level k full) := by
  obtain ⟨p,hp⟩ := Names.Mixed.Numerics.BasalColours.Machine.each k kg d
  rw [← exampleOrder d p hp]
  exact proper kg _ _

theorem joinEarlier (t u : Tree Nat) (full : Bool)
    (lt : Earlier t (level k full)) (lu : Earlier u (level k full)) :
    Earlier (join t u) (level k full) := by
  obtain ⟨d,h⟩ : ∃ d, t ≼ Graded.cap (k-2) d true ∧ u ≼ Graded.cap (k-2) d true := by
    rcases Tree.total t u with le|le
    · obtain ⟨d,hd⟩ := covered full lu
      have b := Tree.trans hd (Graded.fullBound _ _ full)
      exact ⟨d,Tree.trans le b,b⟩
    · obtain ⟨d,hd⟩ := covered full lt
      have b := Tree.trans hd (Graded.fullBound _ _ full)
      exact ⟨d,b,Tree.trans le b⟩
  have a := (Graded.Code.historyStrict (k-2) d).2
  intro rev
  apply properHistory kg d full
  apply Tree.trans rev
  cases e : descent (Graded.Code.historyOrder (k-2) d) with
  | leaf => rw [e] at a; exact False.elim (a True.intro)
  | node f =>
    rw [e] at a
    obtain ⟨j,hj⟩ := predecessor.mp a
    intro m
    refine ⟨j,?_⟩
    change (if m = 0 then t else u) ≼ f j
    split
    · exact Tree.trans h.1 hj
    · exact Tree.trans h.2 hj

theorem properStage (d : Nat) (pulse full : Bool) :
    Earlier (Graded.Q (k-2) pulse d) (level k full) := by
  have a (m : Nat) : Earlier (Graded.cap (k-2) m pulse) (level k full) :=
    fun r => properCap kg _ _ (Tree.trans r (Graded.fullBound _ _ _))
  induction d with
  | zero => exact a 0
  | succ d ih => exact joinEarlier kg _ _ _ ih (a _)

theorem stages (pulse full : Bool) (u : Tree Nat) :
    level k full ≼ u ↔ ∀ d, Graded.Q (k-2) pulse d ≼ u := by
  constructor
  · exact fun h d => Tree.trans (properStage kg d pulse full).le h
  · intro h
    apply (history kg full u).mpr
    intro d
    obtain ⟨p,hp⟩ := Names.Mixed.Numerics.BasalColours.Machine.each k kg d
    have c := (upper (input d p hp) _ (Graded.Code.decides _ _) pulse).2
    exact Tree.trans c (Tree.trans (Graded.capQ _ _ _) (h _))

theorem fullVisible (a b : Bool) : Same (level k a) (level k b) :=
  ⟨(history kg a _).mpr (fun d => (properHistory kg d b).le),
   (history kg b _).mpr (fun d => (properHistory kg d a).le)⟩

end Aperture.Levels.Zero
