import FiniteOrderAnalysis.Internal.ApertureGlassJump
import FiniteOrderAnalysis.Internal.ApertureWidePrefix
import FiniteOrderAnalysis.Internal.ApertureBasalResult

/-! One comparator handles all widths at a fixed grade. A proof at the
next ceiling is possible; a proof at the current ceiling is not. No
proof selection algorithm is assumed. -/
namespace Aperture.Levels.Zero
open Z3Source Tree Bridge Descent Tier.Source
open Names.Mixed.Numerics.Glass (jump)

/-- The paid width launch and the flat supremum agree because *each*
physical width lies strictly below the supremum, not by monotonicity. -/
theorem boards (g : Nat) (full : Bool) :
    Same (Graded.Wide.board g) (level (g+2) full) := by
  constructor
  · have h (d) : Earlier (Graded.cap g d true) (level (g+2) full) :=
      properCap (k:=g+2) (by omega) d full
    cases e : level (g+2) full with
    | leaf =>
      have r := h 0
      rw [e] at r
      exact False.elim (r True.intro)
    | node f =>
      intro d
      have r := h d
      rw [e] at r
      exact predecessor.mp r
  · exact (levelSpec _ _ _).mpr fun d => Tree.trans (Graded.fullBound g d full)
      (child (fun j => Graded.cap g j true) d)

def AcceptedAt (g n : Nat) :=
  ∃ q : Pf, infer (Ctx.empty n) q =
    some ⟨[],[WO (Formula.formula (Graded.Wide.program g))]⟩

theorem allWidths (g : Nat) : AcceptedAt g (g+3) := jump g

theorem impossibleHere (g : Nat) : ¬ AcceptedAt g (g+2) := by
  rintro ⟨q,h⟩
  let i : Target.Input (g+2) := ⟨_,q,h⟩
  have u := (upper i _ (Graded.Wide.decides _) true).2
  exact (Graded.Wide.historyStrict g).2 (Tree.trans u
    (child (fun d => Graded.cap g d true) (Target.budget i).2))

theorem sharp (g n : Nat) : AcceptedAt g n ↔ g+3 ≤ n := by
  constructor
  · rintro ⟨q,h⟩
    apply Classical.byContradiction
    intro e
    exact impossibleHere g ⟨q,Support.liftCheck h (by omega)⟩
  · intro e
    obtain ⟨q,h⟩ := allWidths g
    exact ⟨q,Support.liftCheck h e⟩

/-- The same checked sentence fails at two sorts and succeeds at three. -/
theorem separates : AcceptedAt 0 3 ∧ ¬ AcceptedAt 0 2 :=
  ⟨allWidths 0,impossibleHere 0⟩

/-- The proof itself must refer to a high enough sort. Use actual
agreement, not the level scanner's administrative floor of three. -/
theorem needs {g n : Nat} {q : Pf} (h : infer (Ctx.empty n) q =
    some ⟨[],[WO (Formula.formula (Graded.Wide.program g))]⟩) :
    g+3 ≤ Support.proof q := by
  apply Classical.byContradiction
  intro e
  have u : Support.proof q ≤ g+2 := by omega
  have v : Support.proof q ≤ Support.level q := Nat.le_max_right _ _
  have t : infer (Ctx.empty (g+2)) q = Support.inferOmega q := by
    apply Support.sameCheck (k:=Support.proof q) _ (Nat.le_refl _)
    exact ⟨by simpa [Ctx.empty] using u,by simpa [Ctx.empty] using v,
      by simp [Ctx.empty,List.take_replicate,Nat.min_eq_left u,Nat.min_eq_left v]⟩
  exact impossibleHere g ⟨q,t.trans ((Support.finiteSupport q _).mpr ⟨n,h⟩)⟩

theorem jumps (g : Nat) :
    ∃ i : Target.Input (g+3), i.code = Graded.Wide.program g ∧
      Target.tree i false = descent (Graded.Wide.historyOrder g) ∧
      ∀ old paid, Earlier (level (g+2) old) (Graded.cap (g+1) (Target.budget i).2 paid) := by
  obtain ⟨q,h⟩ := allWidths g
  let i : Target.Input (g+3) := ⟨_,q,h⟩
  have b (paid) := upper i _ (Graded.Wide.decides _) paid
  refine ⟨i,rfl,(b false).1,?_⟩
  intro old paid rev
  exact (Graded.Wide.historyStrict g).2 (Tree.trans (b paid).2
    (Tree.trans rev (boards g old).2))

theorem growth (g : Nat) (old new : Bool) :
    Earlier (level (g+2) old) (level (g+3) new) := by
  obtain ⟨i,_,_,p⟩ := jumps g
  intro h
  exact p old true (Tree.trans (Earlier.le (properCap (k:=g+3) (by omega)
    (Target.budget i).2 new)) h)

theorem strictGrowth {k : Nat} (kg : 2 ≤ k) (old new : Bool) :
    Earlier (level k old) (level (k+1) new) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le kg
  rw [Nat.add_comm 2 g]; exact growth g old new

theorem strictTwo (old new : Bool) : Earlier (level 2 old) (level 3 new) :=
  growth 0 old new

end Aperture.Levels.Zero
