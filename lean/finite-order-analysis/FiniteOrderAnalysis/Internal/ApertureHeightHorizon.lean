import FiniteOrderAnalysis.Internal.ApertureHeightEnvelope

/-! Zω means the union of stock finite proofs. The headline is the
flattened least upper bound. A single literal two-launch tree is a
different construction: whether *levels* are attained matters there. -/
namespace Aperture.Levels
open Tree Bridge Descent Tier.Source Z3Source

noncomputable def horizon (full : Bool) := sup fun r => level (r+3) full

theorem atLevel {k} (kg : 3 ≤ k) (full : Bool) : level k full ≼ horizon full := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le kg
  rw [Nat.add_comm 3 r]
  exact member (fun s => level (s+3) full) r

theorem horizonSpec (full : Bool) (u : Tree Nat) :
    horizon full ≼ u ↔ ∀ k, 3 ≤ k → level k full ≼ u := by
  constructor
  · exact fun h _ kg => Tree.trans (atLevel kg full) h
  · intro h
    exact least (f := fun r => level (r+3) full) (by intro e; cases e)
      (fun r => h _ (Nat.le_add_left 3 r))

theorem allHistory (full : Bool) (u : Tree Nat) :
    horizon full ≼ u ↔ ∀ k, 3 ≤ k → ∀ d, descent (Graded.Code.historyOrder (k-2) d) ≼ u := by
  rw [horizonSpec]
  exact ⟨fun h k kg => (history kg full u).mp (h k kg),
    fun h k kg => (history kg full u).mpr (h k kg)⟩

theorem allStrict (full : Bool) (u : Tree Nat) :
    horizon full ≼ u ↔ ∀ k, 3 ≤ k → ∀ i : Present k, descent (order i) ≼ u := by
  rw [horizonSpec]
  exact ⟨fun h k kg => (strict kg full u).mp (h k kg),
    fun h k kg => (strict kg full u).mpr (h k kg)⟩

theorem allStages (pulse full : Bool) (u : Tree Nat) :
    horizon full ≼ u ↔ ∀ k, 3 ≤ k → ∀ d, Graded.Q (k-2) pulse d ≼ u := by
  rw [horizonSpec]
  exact ⟨fun h k kg => (stages kg pulse full u).mp (h k kg),
    fun h k kg => (stages kg pulse full u).mpr (h k kg)⟩

theorem allCuts (full : Bool) (t : Tree Nat) :
    Earlier t (horizon full) ↔ ∃ k, 3 ≤ k ∧
      ∃ d x, Same t (position (Graded.Code.historyOrder (k-2) d) x) := by
  change ¬(horizon full ≼ t) ↔ _
  rw [horizonSpec]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Classical.not_forall.mp h
    obtain ⟨g,u⟩ := Classical.not_forall.mp hk
    exact ⟨k,g,(cuts g full t).mp u⟩
  · rintro ⟨k,g,e⟩ h
    exact (cuts g full t).mpr e (h _ g)

def InUnion (p : PR 2) (q : Pf) : Prop :=
  ∃ k, infer (Ctx.empty k) q = some ⟨[],[Bridge.WO (Formula.formula p)]⟩

def supported (p : PR 2) (q : Pf) (h : InUnion p q) : Target.Input (Support.level q) :=
  ⟨p,q,(Support.finiteSupport q _).mpr h⟩

theorem within (full : Bool) {p q} (h : InUnion p q) {E} (e : Represents p E) :
    let i := supported p q h
    Target.omega? p q = some (Target.budget i) ∧
    Target.tree i false = descent E ∧
    descent E ≼ Graded.cap (Support.level q-2) (Target.budget i).2 false ∧
    Earlier (descent E) (level (Support.level q) full) ∧
    Earlier (descent E) (horizon full) := by
  have kg : 3 ≤ Support.level q := Nat.le_max_left _ _
  let i := supported p q h
  obtain ⟨eq,b⟩ := upper kg i E e false
  have a : Earlier (descent E) (level (Support.level q) full) :=
    fun r => properCap kg _ full (Tree.trans (Tree.trans r b) (Graded.fullBound _ _ _))
  exact ⟨Target.accepted i,eq,b,a,fun r => a (Tree.trans (atLevel kg full) r)⟩

theorem union (full : Bool) (u : Tree Nat) :
    horizon full ≼ u ↔ ∀ p q, InUnion p q → ∀ E, Represents p E → descent E ≼ u := by
  constructor
  · intro h p q w E e
    exact Tree.trans (within full w e).2.2.2.2.le h
  · intro h
    apply (allStrict full _).mpr
    intro k _ i
    exact h i.code i.proof ⟨k,i.checked⟩ (order i) (represents i)

end Aperture.Levels
