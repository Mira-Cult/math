import FiniteOrderAnalysis.Internal.ApertureHeightSup
import FiniteOrderAnalysis.Internal.ApertureBasalCalibration
import FiniteOrderAnalysis.Internal.ApertureTierZeroGrade

/-! Stock proof and ordinal are tied by the very same binary PR expression.
A proof of well-foundedness alone need not certify linearity; the latter
is requested externally and separately. -/
namespace Aperture.Levels.Zero
open Tree Bridge Descent Tier.Source Batch
variable {k : Nat} (kg : 2 ≤ k)

def Accepted (k d : Nat) (p : Z3Source.Pf) :=
  Z3Source.infer (Z3Source.Ctx.empty k) p =
    some ⟨[],[Bridge.WO (Formula.formula (Graded.Code.program (k-2) d))]⟩

def input (d : Nat) (p : Z3Source.Pf) (h : Accepted k d p) : Target.Input k :=
  ⟨Graded.Code.program (k-2) d,p,h⟩

noncomputable def historyInput (d : Nat) (p : Z3Source.Pf) (h : Accepted k d p) : Present k :=
  present (input d p h) (Graded.Code.historyOrder (k-2) d) (Graded.Code.decides _ _)

theorem exampleOrder (d : Nat) (p : Z3Source.Pf) (h : Accepted k d p) :
    order (historyInput d p h) = Graded.Code.historyOrder (k-2) d :=
  presentOrder (input d p h) _ (Graded.Code.decides _ _)

include kg

omit kg in
theorem upper (i : Target.Input k) (E : Order) (e : Represents i.code E) (full : Bool) :
    Target.tree i false = descent E ∧
    descent E ≼ Graded.cap (k-2) (Target.budget i).2 full := by
  have q := (Target.orderCap i E (character e)).1
  have b := Tier.Native.Ask.Static.fixedAll i false
  rw [q] at b
  exact ⟨q,Tree.trans b (Graded.prompts _ _ _)⟩

theorem interleave (d : Nat) :
    ∃ p : Z3Source.Pf, ∃ h : Accepted k d p,
      let i := input d p h
      let t := descent (Graded.Code.historyOrder (k-2) d)
      Earlier (Graded.cap (k-2) d true) t ∧ t ≼ Graded.cap (k-2) (Target.budget i).2 false ∧
        d ≠ (Target.budget i).2 ∧ Target.tree i false = t ∧
        Strategy.Exact (path diagonal (Batch.bit diagonal) t 0 0) t ∧
        Strategy.Exact (path diagonal (receipt diagonal) t 0 0) t := by
  obtain ⟨p,h⟩ := Names.Mixed.Numerics.BasalColours.Machine.each k kg d
  have a := (Graded.Code.historyStrict (k-2) d).2
  obtain ⟨q,b⟩ := upper (input d p h) _ (Graded.Code.decides _ _) false
  refine ⟨p,h,a,b,?_,q,Strategy.exactService (bitSep _) _,Strategy.exactService (receiptSep _) _⟩
  intro rev
  apply a
  apply Tree.trans b
  rw [← rev]
  exact Graded.fullBound _ _ false

theorem history (full : Bool) (u : Tree Nat) :
    level k full ≼ u ↔ ∀ d, descent (Graded.Code.historyOrder (k-2) d) ≼ u := by
  rw [levelSpec]
  constructor
  · intro h d
    obtain ⟨p,hp⟩ := Names.Mixed.Numerics.BasalColours.Machine.each k kg d
    exact Tree.trans (upper (input d p hp) _ (Graded.Code.decides _ _) full).2 (h _)
  · intro h d
    exact Tree.trans (Graded.fullBound _ _ full)
      (Tree.trans (Graded.Code.historyStrict _ _).1 (h d))

theorem strict (full : Bool) (u : Tree Nat) :
    level k full ≼ u ↔ ∀ i : Present k, descent (order i) ≼ u := by
  constructor
  · intro h i
    exact Tree.trans (upper i.toInput _ (represents i) full).2 ((levelSpec _ _ _).mp h _)
  · intro h
    apply (history kg full u).mpr
    intro d
    obtain ⟨p,hp⟩ := Names.Mixed.Numerics.BasalColours.Machine.each k kg d
    rw [← exampleOrder d p hp]
    exact h _

theorem cuts (full : Bool) (t : Tree Nat) :
    Earlier t (level k full) ↔
      ∃ d x, Same t (position (Graded.Code.historyOrder (k-2) d) x) := by
  change ¬(level k full ≼ t) ↔ _
  rw [history kg]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := Classical.not_forall.mp h
    exact ⟨d,(initial _ t).mp hd⟩
  · rintro ⟨d,hd⟩ h
    exact (initial _ t).mpr hd (h d)

end Aperture.Levels.Zero
