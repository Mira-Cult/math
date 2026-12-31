import OrdinalAnalysis.Families
import OrdinalAnalysis.Operational
import OrdinalAnalysis.EffectiveComparison

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w x

/-! Canonical calibration capability contracts. The individual obligations are independently instantiable. -/

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Calibration.SupremumCalibration := @OrdinalAnalysis.SupremumCalibration

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Calibration.RankEquivalence := @OrdinalAnalysis.RankEquivalence

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Calibration.CutExhaustion := @OrdinalAnalysis.CutExhaustion

abbrev Capability.Calibration.CalibratedUpperBound {S : Signature} {Code A : Type} (O : Order Code) (K : CalibrationTarget (S := S) A) (denote : Code → A) : Prop :=
  ∀ a, O.legal a → K.lt (denote a) K.ceiling

theorem Capability.Calibration.below_ofUpperCalibration {S : Signature} {Code A : Type} {O : Order Code} {K : CalibrationTarget (S := S) A} (U : UpperCalibration O K) : Capability.Calibration.CalibratedUpperBound O K U.denote :=
  U.below

abbrev Capability.Calibration.CalibratedStrictMap {S : Signature} {Code A : Type} (O : Order Code) (K : CalibrationTarget (S := S) A) (denote : Code → A) : Prop :=
  ∀ a b, O.legal a → O.legal b → O.before a b → K.lt (denote a) (denote b)

theorem Capability.Calibration.preserves_ofUpperCalibration {S : Signature} {Code A : Type} {O : Order Code} {K : CalibrationTarget (S := S) A} (U : UpperCalibration O K) : Capability.Calibration.CalibratedStrictMap O K U.denote :=
  U.preserves

abbrev Capability.Calibration.NoLargerAttainment {S : Signature} {A : Type} (T : Target S) (K : CalibrationTarget (S := S) A) : Prop :=
  ∀ a p, T.source p → K.attainedBy a p → K.lt a K.ceiling

theorem Capability.Calibration.excludes_ofExactCalibration {S : Signature} {Code A : Type} {T : Target S} {O : Order Code} {K : CalibrationTarget (S := S) A} (X : ExactCalibration T O K) : Capability.Calibration.NoLargerAttainment T K :=
  X.excludesLarger

abbrev Capability.Calibration.CofinalAttainment {S : Signature} {A : Type} (T : Target S) (K : CalibrationTarget (S := S) A) : Prop :=
  ∀ a, K.lt a K.ceiling → ∃ b p, T.source p ∧ K.attainedBy b p ∧ (a = b ∨ K.lt a b)

theorem Capability.Calibration.cofinal_ofExactCalibration {S : Signature} {Code A : Type} {T : Target S} {O : Order Code} {K : CalibrationTarget (S := S) A} (X : ExactCalibration T O K) : Capability.Calibration.CofinalAttainment T K :=
  X.cofinal

abbrev Capability.Calibration.PointwiseRankUpper {A : Type u} {B : Type v} {Rank : Type w}
    (le : Rank → Rank → Prop) (left : A → Rank) (right : B → Rank) (map : A → B) :=
  ∀ a, le (left a) (right (map a))

abbrev Capability.Calibration.PointwiseRankLower {A : Type u} {B : Type v} {Rank : Type w}
    (le : Rank → Rank → Prop) (left : A → Rank) (right : B → Rank) (map : A → B) :=
  ∀ a, le (right (map a)) (left a)

theorem Capability.Calibration.upper_ofExactRankMap {A : Type u} {B : Type v} {Rank : Type w}
    {le : Rank → Rank → Prop} {left : A → Rank} {right : B → Rank} {map : A → B}
    (H : Capability.Calibration.ExactRankMap le left right map) : Capability.Calibration.PointwiseRankUpper le left right map :=
  fun a => (H.exact a).forward

theorem Capability.Calibration.lower_ofExactRankMap {A : Type u} {B : Type v} {Rank : Type w}
    {le : Rank → Rank → Prop} {left : A → Rank} {right : B → Rank} {map : A → B}
    (H : Capability.Calibration.ExactRankMap le left right map) : Capability.Calibration.PointwiseRankLower le left right map :=
  fun a => (H.exact a).backward

abbrev Capability.Calibration.SupremumUpperBound {Index : Type u} {Rank : Type v}
    (le : Rank → Rank → Prop) (family : Index → Rank) (sup : Rank) :=
  ∀ i, le (family i) sup

abbrev Capability.Calibration.SupremumLeast {Index : Type u} {Rank : Type v}
    (le : Rank → Rank → Prop) (family : Index → Rank) (sup : Rank) :=
  ∀ upper, (∀ i, le (family i) upper) → le sup upper

theorem Capability.Calibration.upper_ofSupremumCalibration {Index : Type u} {Rank : Type v}
    {le : Rank → Rank → Prop} {family : Index → Rank} {sup : Rank}
    (H : SupremumCalibration le family sup) (reflexive : le sup sup) :
    Capability.Calibration.SupremumUpperBound le family sup :=
  (H.exact sup).mp reflexive

theorem Capability.Calibration.least_ofSupremumCalibration {Index : Type u} {Rank : Type v}
    {le : Rank → Rank → Prop} {family : Index → Rank} {sup : Rank}
    (H : SupremumCalibration le family sup) : Capability.Calibration.SupremumLeast le family sup :=
  fun a => (H.exact a).mpr

/-- Exact rank selection on independently specified typed name and
program domains. The realization family specifies the evidence demanded
of the chosen map: host data, concrete interpreted code, or stronger
certification. A legal-name subtype and an admitted-program subtype can
delimit actual domains. Unlike CutExhaustion this supplies a selector
map, not just existential witnesses. Neither a sparse name domain nor
host data implies cofinality or effective realization. -/
structure Capability.Calibration.ExactRankSelector {Name : Type u} {Program : Type v}
    {Rank : Type w} (Realizes : (Name → Program) → Sort x)
    (nameRank : Name → Rank) (programRank : Program → Rank)
    (equivalent : Rank → Rank → Prop) where
  select : Name → Program
  realization : Realizes select
  exact : ∀ n, equivalent (nameRank n) (programRank (select n))

/-- For a deterministic computation backend, the actual evaluated output
on a legal typed input has the selected rank. This theorem does not apply
to the host-only evidence family. -/
theorem Capability.Calibration.ExactRankSelector.runExact {Name : Type u} {Program : Type v}
    {Rank : Type w} {C : ComputationPresentation}
    {input : CodeEncoding Name} {output : CodeEncoding Program}
    {nameRank : Name → Rank} {programRank : Program → Rank}
    {equivalent : Rank → Rank → Prop}
    (R : Capability.Calibration.ExactRankSelector
      (RealizationBackend.recursive C input output) nameRank programRank equivalent)
    (n : Name) (p : Program)
    (h : C.evaluates R.realization.1.index (input.encode n) (output.encode p)) :
    equivalent (nameRank n) (programRank p) := by
  have e := R.realization.2.down R.realization.1.index (input.encode n)
    (output.encode p) (output.encode (R.select n)) h (R.realization.1.computes n)
  have e' := congrArg output.decode e
  rw [output.decodeEncode, output.decodeEncode] at e'
  rw [Option.some.inj e']
  exact R.exact n

end OrdinalAnalysis
