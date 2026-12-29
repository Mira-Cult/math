import FiniteOrderAnalysis.Internal.ApertureBasalEnvelope
import FiniteOrderAnalysis.Internal.ApertureGradedLift

/-! The same raw machine, same strict binary order relation and same
proof checker all the way down to two sorts. Neither a different coding
nor an upper cap at grade one is used. -/
namespace Aperture.Levels.Zero
open Tree Bridge Descent Tier.Source Z3Source Batch
open Names.Mixed.Numerics.BasalColours.Machine (checked)

theorem two (d : Nat) :
    ∃ p : Pf, infer (Ctx.empty 2) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program 0 d))]⟩ :=
  checked 0 d

/-- Setting the largest colour to s+1 recovers the earlier conclusion
definitionally, including the spelling of the PR program. -/
theorem original (s d : Nat) :
    ∃ p : Pf, infer (Ctx.empty (s+3)) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program (s+1) d))]⟩ :=
  checked (s+1) d

theorem charge (i : Target.Input 2) (full : Bool) :
    (Target.budget i).1 = 0 ∧ Target.tree i full ≼ Graded.cap 0 (Target.budget i).2 full :=
  ⟨Nat.eq_zero_of_le_zero (Tier.Native.Ask.Static.gradeLimit i),
    Tier.Native.Ask.Static.fixedAll i full⟩

theorem observation {k : Nat} (i : Present k) (C : Codec) :
    let m := i.toInput
    let t := Target.tree m false
    t = descent (order i) ∧ bounded (order i) t whole ∧ covers (order i) t whole ∧
      t ≼ Graded.cap (k-2) (Target.budget m).2 false ∧
      Strategy.Exact (path C (Batch.bit C) t 0 0) t ∧
      Strategy.Exact (path C (receipt C) t 0 0) t := by
  obtain ⟨e,h⟩ := upper i.toInput _ (represents i) false
  dsimp only
  rw [e]
  exact ⟨rfl,rootBound _,rootCovers _,h,Strategy.exactService (bitSep _) _,
    Strategy.exactService (receiptSep _) _⟩

theorem proofSup {k : Nat} (kg : 2 ≤ k) (full : Bool) (u : Tree Nat) :
    level k full ≼ u ↔ ∀ i : Present k, Target.tree i.toInput false ≼ u := by
  rw [strict kg]
  exact forall_congr' fun i => by rw [(observation i diagonal).1]

theorem sameMeasure (full pulse : Bool) (u : Tree Nat) :
    (level 2 full ≼ u ↔ ∀ d, Graded.cap 0 d pulse ≼ u) ∧
    (level 2 full ≼ u ↔ ∀ d, Graded.Q 0 pulse d ≼ u) ∧
    (level 2 full ≼ u ↔ ∀ d, descent (Graded.Code.historyOrder 0 d) ≼ u) ∧
    (level 2 full ≼ u ↔ ∀ i : Present 2, descent (order i) ≼ u) ∧
    (level 2 full ≼ u ↔ ∀ i : Present 2, Target.tree i.toInput false ≼ u) := by
  have e := fullVisible (k:=2) (by decide) full pulse
  refine ⟨?_,stages (k:=2) (by decide) pulse full u,history (k:=2) (by decide) full u,
    strict (k:=2) (by decide) full u,proofSup (k:=2) (by decide) full u⟩
  change level 2 full ≼ u ↔ ∀ d, Graded.cap (2-2) d pulse ≼ u
  rw [← levelSpec]
  exact ⟨Tree.trans e.2,Tree.trans e.1⟩

/-- The image is in the *computed* width at grade zero. Every private
instruction gets its own digit; Lifted only bounds the expansion by
its actual finite length, not by a uniform natural compiled in advance. -/
theorem embeds (i : Present 2) :
    let m := i.toInput
    ∃ f, Graded.Raw.Lifted (Target.program m) (Target.fits m) (order i) 0 f ∧
      ∀ y x, test (Graded.Code.program 0 (Target.budget m).2)
        (KB.pack (f y)) (KB.pack (f x)) = test i.code y x := by
  obtain ⟨f,h⟩ := Target.embeds i.toInput (order i) (character (represents i))
    (Tier.Native.Ask.Static.gradeLimit i.toInput)
  exact ⟨f,h,fun y x => (h.checked y x).trans (represents i y x).symm⟩

end Aperture.Levels.Zero
