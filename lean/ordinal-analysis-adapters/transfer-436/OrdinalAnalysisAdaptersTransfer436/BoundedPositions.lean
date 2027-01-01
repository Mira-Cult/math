import OrdinalAnalysisAdaptersTransfer436.PositionTransport
import OrdinalAnalysisAdaptersBuchholzMathlib436.UnionInterpretation
import OrdinalAnalysisAdaptersPAMathlib436.Notation

/-!
# Ordinal position bounds in a small value type
Search terms · initial ordinal interval | calibrated strict map | order type |
legal positions | strict upper bound | exact range | supremum of successors

Use the independent ordinal intervals below ε₀, ω^ω and Γ₀ for the full
CNF grammar, the tower-2 cut and Veblen terms respectively. The Buchholz
cuts use the ordinary ψ benchmarks for the finite-index union and the
Bachmann–Howard interval. For physical histories and their markers, take
the order types of the companion presentations in `Positions.pair`.
These are bounds for legal names. No proof has been assigned a
rank, and no object theory is being asked to prove the bound.

The small carrier is the successor interval, as in the block coordinates
of OrdinalAnalysisMathlib/ReadingRanks.lean, blockIndex. Assigning the
ceiling to a rejected code makes legality exactly recoverable.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysis.Positions.Bounded
open Operational
open OrdinalAnalysisAdaptersVeblen436 OrdinalAnalysisAdaptersPAMathlib436
open OrdinalAnalysisAdaptersBuchholzMathlib436
open ClassicalBuchholz (unionBenchmark bachmannHoward)
open scoped Ordinal

def leftType (e : Comparison) : Ordinal := @Ordinal.type _ e.r e.well
def rightType (e : Comparison) : Ordinal :=
  let := e.well
  @Ordinal.type _ e.s e.e.symm.toRelEmbedding.isWellOrder

theorem sameType (e : Comparison) : leftType e = rightType e := by
  let := e.well
  let := e.e.symm.toRelEmbedding.isWellOrder
  exact e.e.ordinalType_congr

/-- Transport an external ordinal interval through the small order type. -/
theorem intervalType {C : Type} (O : OrdinalAnalysis.Order C) [IsWellOrder O.Carrier O.lt]
    (β : Ordinal.{0}) (e : Capability.Notation.OrderIsomorphism O (interval β)) :
    Ordinal.type O.lt = β := by
  let i : RelIso O.lt (fun a b : Set.Iio β => a < b) :=
    ⟨⟨e.forward.embed, e.inverse, e.leftInverse, e.rightInverse⟩, e.forward.exact _ _⟩
  exact (i.trans Ordinal.ToType.mk.toRelIsoLT).ordinalType_congr.trans (Ordinal.type_toType _)

/-- The comparison order is always taken on the other side of the
isomorphism from the selected names. -/
def bound : Presentation → Ordinal.{0}
  | .cnf => ε₀
  | .powers => ω ^ ω
  | .veblen => Γ₀
  | .union => unionBenchmark
  | .bh => bachmannHoward
  | .history => leftType (pair .history)
  | .marker => leftType (pair .marker)
  | .collapse g d => leftType (pair (.collapse g d))

variable (p : Presentation)
local instance : IsWellOrder p.names.order.Carrier p.names.order.lt := wo p.verified

theorem exactBound : Ordinal.type p.names.order.lt = bound p := by
  cases p with
  | cnf => exact intervalType Presentation.cnf.names.order ε₀ e0Iso
  | powers => exact intervalType Presentation.powers.names.order (ω ^ ω) omegaOmegaIso
  | union => exact intervalType Presentation.union.names.order unionBenchmark countableOrdinaryIso
  | bh =>
    exact intervalType Presentation.bh.names.order bachmannHoward
      (freshNumericOrdinalIso 1 (by decide))
  | history => exact (sameType (pair .history)).symm
  | marker => exact (sameType (pair .marker)).symm
  | collapse g d => exact (sameType (pair (.collapse g d))).symm
  | veblen => exact intervalType Presentation.veblen.names.order Γ₀ gammaIso

/-- Each legal name contributes the successor of its ordinal position.
Any smaller candidate bound fails at a name for that candidate. -/
theorem successorSupremum : Capability.Calibration.SupremumCalibration (· ≤ ·)
    (fun a => Order.succ (position p.names a)) (bound p) where
  exact u := by
    constructor
    · intro hu a
      apply Order.succ_le_iff.mpr
      exact (Ordinal.typein_lt_type p.names.order.lt a).trans_le ((exactBound p).le.trans hu)
    · intro h
      apply le_of_not_gt
      intro hu
      obtain ⟨a,e⟩ := Ordinal.typein_surj p.names.order.lt (hu.trans_eq (exactBound p).symm)
      exact (Order.succ_le_iff.mp (h a)).ne e

theorem successorUpper : Capability.Calibration.SupremumUpperBound (· ≤ ·)
    (fun a => Order.succ (position p.names a)) (bound p) :=
  Capability.Calibration.upper_ofSupremumCalibration (successorSupremum p) le_rfl

theorem successorLeast : Capability.Calibration.SupremumLeast (· ≤ ·)
    (fun a => Order.succ (position p.names a)) (bound p) :=
  Capability.Calibration.least_ofSupremumCalibration (successorSupremum p)

abbrev Value := (Order.succ (bound p)).ToType

def point (x : Ordinal.{0}) (h : x ≤ bound p) : Value p :=
  Ordinal.ToType.mk ⟨x,Order.lt_succ_iff.mpr h⟩

def top : Value p := point p (bound p) le_rfl

def denote (a : p.names.Code) : Value p := by
  classical
  exact if h : p.names.order.legal a then
    point p (position p.names ⟨a,h⟩)
      ((Ordinal.typein_lt_type p.names.order.lt ⟨a,h⟩).le.trans_eq (exactBound p))
  else top p

theorem point_lt {x y : Ordinal.{0}} {hx : x ≤ bound p} {hy : y ≤ bound p} :
    point p x hx < point p y hy ↔ x < y :=
  Ordinal.ToType.mk.lt_iff_lt

theorem legal_iff (a : p.names.Code) : denote p a < top p ↔ p.names.order.legal a := by
  unfold denote
  split
  · rename_i h
    exact iff_of_true ((point_lt p).mpr
      ((Ordinal.typein_lt_type p.names.order.lt ⟨a,h⟩).trans_eq (exactBound p))) h
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

theorem compare_iff (a b : p.names.Code) (ha : p.names.order.legal a)
    (hb : p.names.order.legal b) :
    denote p a < denote p b ↔ p.names.order.before a b := by
  rw [denote, dite_eq_left ha, denote, dite_eq_left hb]
  exact (point_lt p).trans (Ordinal.typein_lt_typein p.names.order.lt
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩))

/-- Every value strictly below the ceiling is the image of a legal name.
There is no source-program quantifier here. -/
theorem range : Capability.Calibration.CutExhaustion (· < ·) Eq
    (fun a : p.names.order.Carrier => denote p a.val) (top p) where
  exact x := by
    constructor
    · obtain ⟨⟨o,ho⟩,rfl⟩ := Ordinal.ToType.mk.surjective x
      intro h
      have lt : o < bound p := (point_lt p (hx := Order.lt_succ_iff.mp ho)
        (hy := le_rfl)).mp h
      rw [← exactBound p] at lt
      obtain ⟨a,e⟩ := Ordinal.typein_surj p.names.order.lt lt
      refine ⟨a,?_⟩
      rw [denote, dite_eq_left a.property]
      apply congrArg Ordinal.ToType.mk
      exact Subtype.ext e.symm
    · rintro ⟨a,rfl⟩
      exact (legal_iff p _).mpr a.property

/- The two laws are uniform in the source signature and in the *given*
attainment predicate. Neither places a restriction on that predicate. -/
variable {S : Signature} (attained : Value p → S.Source → Prop)

def target : CalibrationTarget (S := S) (Value p) := ⟨(· < ·),top p,attained⟩

theorem below :
    Capability.Calibration.CalibratedUpperBound p.names.order
      (target p (S := S) attained) (denote p) :=
  fun a => (legal_iff p a).mpr

theorem strict :
    Capability.Calibration.CalibratedStrictMap p.names.order
      (target p (S := S) attained) (denote p) :=
  fun a b ha hb => (compare_iff p a b ha hb).mpr

def upper : UpperCalibration p.names.order (target p (S := S) attained) :=
  ⟨denote p, below p (S := S) attained, strict p (S := S) attained⟩

end OrdinalAnalysis.Positions.Bounded
