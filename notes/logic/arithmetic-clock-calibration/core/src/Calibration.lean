import ApertureGlassAudit
import ApertureOmegaAudit
import AperturePortAudit
import AperturePortExact
import AperturePortReaders

/-!
# Calibration of the finite arithmetic clocks and their countable union

Here `Same` means two tree-rank inequalities, not literal tree equality.
The order hypotheses in `Levels.Present` are external. Well-foundedness
is a conclusion. Proof lengths, grades, and tree ranks are distinct.
-/

namespace Aperture.Calibration
open Tree Descent Levels Tier.Source Z3Source Bridge

/-- Exact least upper bound for every static ceiling, including grade zero. -/
theorem finite {k : Nat} (hk : 2 ≤ k) (full : Bool) (u : Tree Nat) :
    (level k full ≼ u ↔ ∀ i : Present k, descent (order i) ≼ u) ∧
    (level k full ≼ u ↔ ∀ i : Present k, Target.tree i.toInput false ≼ u) ∧
    (level k full ≼ u ↔ ∀ d, descent (Graded.Code.historyOrder (k-2) d) ≼ u) :=
  ⟨Levels.Zero.strict hk full u, Levels.Zero.proofSup hk full u,
   Levels.Zero.history hk full u⟩

/-- The rooted all-width checker at grade g needs exactly g+3 sorts. -/
theorem rooted (g n : Nat) :
    (∃ q : Pf, infer (Ctx.empty n) q =
      some ⟨[],[WO (Formula.formula (Graded.Wide.program g))]⟩) ↔ g+3 ≤ n :=
  Levels.Zero.sharp g n

/-- A single binary PR expression on ℕ realizes the limit, escaping
every finite stock proof. The sum has no added terminal root. -/
theorem omegaLimit (full : Bool) :
    Represents Graded.Wide.rootless Levels.Omega.rootless ∧
    Same (descent Levels.Omega.rootless) (Graded.capOmega full) ∧
    (∀ u : Tree Nat, descent Levels.Omega.rootless ≼ u ↔
      ∀ p q, InUnion p q → ∀ E, Represents p E → descent E ≼ u) ∧
    ¬∃ q, InUnion Graded.Wide.rootless q := by
  refine ⟨Levels.Omega.agrees, Levels.Omega.exactLaunch full, ?_, Levels.Omega.outside⟩
  intro u
  rw [← Levels.union full]
  exact ⟨Tree.trans (Levels.Omega.exactRootless full).2,
         Tree.trans (Levels.Omega.exactRootless full).1⟩

end Aperture.Calibration

namespace Aperture.PositivePort.Interval
open Descent Tree Segment

/-- Combine initial-segment realization with the grade-zero calibration.
The carrier is all of ℕ, so the interval starts at ω, not zero. -/
theorem allFiniteRanks {k : Nat} (kg : 2 ≤ k) (full : Bool) (t : T) :
    descent nat ≼ t ∧ Earlier t (Levels.level k full) ↔
      ∃ i : Levels.Present k, Same t (descent (Levels.order i)) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨i,r⟩ := Classical.not_forall.mp (mt (Levels.Zero.strict kg full _).mpr h)
    obtain ⟨x,s⟩ := (initial (Levels.order i) _).mp r
    obtain ⟨A,e⟩ := chart x (Tree.trans v s.1)
    obtain ⟨j,⟨m⟩⟩ := initialStock kg i x e
    have l : Same (descent A) (descent (Levels.order j)) :=
      ⟨Segment.fits (f := m.go) (fun {_ _} z => (m.rel _ _).mpr z),
       Segment.fits (f := m.back) (by intro a b z;rw [← m.rel,m.right,m.right];exact z)⟩
    exact ⟨j,Tree.trans s.1 (Tree.trans e.2 l.1),Tree.trans l.2 (Tree.trans e.1 s.2)⟩
  · rintro ⟨i,s⟩
    exact ⟨Tree.trans (infinite _) s.2,fun h => Levels.Zero.proper kg i full (Tree.trans h s.1)⟩

end Aperture.PositivePort.Interval

#print axioms Aperture.Tier.Source.Target.delivered
#print axioms Aperture.Tier.Source.Target.wellFounded
#print axioms Aperture.Tier.Native.Ask.Static.gradeLimit
#print axioms Aperture.Levels.Zero.sameMeasure
#print axioms Aperture.Calibration.finite
#print axioms Aperture.Calibration.rooted
#print axioms Aperture.Levels.Zero.strictGrowth
#print axioms Aperture.Levels.Omega.prefixSharp
#print axioms Aperture.Calibration.omegaLimit
#print axioms Aperture.Graded.Wide.exactLiteral
#print axioms Aperture.Graded.Wide.escapes
#print axioms Aperture.PositivePort.Interval.allFiniteRanks
#print axioms Aperture.PositivePort.Interval.unionRanks
#print axioms Aperture.PositivePort.Interval.unionCertificates
