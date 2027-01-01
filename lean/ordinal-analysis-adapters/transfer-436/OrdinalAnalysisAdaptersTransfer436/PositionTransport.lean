import OrdinalAnalysisAdaptersTransfer436.OrderPositions
import OrdinalAnalysisAdaptersTransfer436.VeblenTransfer
import OrdinalAnalysisAdaptersTransfer436.BuchholzTransfer
import OrdinalAnalysisAdaptersTransfer436.ClockTransfer

/-!
Search terms · order positions | exact ranks | serialized comparisons | legal-code isomorphism

Transport the order type of each predecessor segment. The numerical order
uses the serialized comparator on the designated pair. Rejecting all
illegal names is essential for the inverse. These are host positions.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysis.Positions
open OrdinalAnalysisAdapters436.VerifiedClocks
open OrdinalAnalysisAdaptersParameterFree436
open OrdinalAnalysisAdaptersVeblen436 OrdinalAnalysisAdaptersPA436
open FiniteTrace.ClockNative

variable {N : OrdinalNotation.{0}} {abi : NumericABI}

def numeric (D : EffectiveWellOrderedNotation N abi) : Order Nat where
  legal n := abi.denote D.decision.legalIndex n = 1
  before a b := abi.denote D.decision.compareIndex (abi.pairInput a b) = 1

def numericalIso (D : EffectiveWellOrderedNotation N abi) :
    Capability.Notation.OrderIsomorphism N.order (numeric D) where
  forward :=
    { embed := fun x => ⟨D.encoding.encode x.val,
        (D.decision.toArithmeticDecision.legalPR.2 _).mpr x.property⟩
      injective := by
        intro a b e
        apply Subtype.ext
        exact Option.some.inj ((D.encoding.decodeEncode a.val).symm.trans
          ((congrArg D.encoding.decode (congrArg Subtype.val e)).trans (D.encoding.decodeEncode b.val)))
      exact := fun a b => D.decision.toArithmeticDecision.comparePR.2 _ _ a.property b.property }
  inverse x := ⟨((D.decision.legalExact x.val).mp x.property).choose,
    ((D.decision.legalExact x.val).mp x.property).choose_spec.2⟩
  leftInverse a := by
    apply Subtype.ext
    apply Option.some.inj
    exact (Exists.choose_spec ((D.decision.legalExact (D.encoding.encode a.val)).mp
      ((D.decision.toArithmeticDecision.legalPR.2 _).mpr a.property))).1.symm.trans
        (D.encoding.decodeEncode _)
  rightInverse x := Subtype.ext (D.encoding.canonical _ _
    ((D.decision.legalExact x.val).mp x.property).choose_spec.1)

open ParameterFreeReaders.Buchholz in
def freshIso (m : Nat) :
    Capability.Notation.OrderIsomorphism (Tower.notationAt m).order
      (⟨fun t => Legal t ∧ LT t (D 0 (B (m+1) 1)), LT⟩ : Order Term) where
  forward :=
    { embed := fun a => ⟨uncode a.val,(cutValidPRExact _ _ _).mp a.property⟩
      injective := by
        intro a b e
        exact Subtype.ext ((code_uncode _).symm.trans
          ((congrArg ParameterFreeReaders.Buchholz.code (congrArg Subtype.val e)).trans (code_uncode _)))
      exact := fun a b => (cutBefore a.val b.val).symm }
  inverse a := ⟨ParameterFreeReaders.Buchholz.code a.val, (cutValidPRExact _ _ _).mpr (by rw [uncode_code]; exact a.property)⟩
  leftInverse a := Subtype.ext (code_uncode a.val)
  rightInverse a := Subtype.ext (uncode_code a.val)

structure Comparison where
  A : Type
  B : Type
  r : A → A → Prop
  s : B → B → Prop
  e : RelIso r s
  well : IsWellOrder A r

def toRel {A B : Type} {O : Order A} {P : Order B}
    (I : Capability.Notation.OrderIsomorphism O P) : RelIso O.lt P.lt :=
  ⟨⟨I.forward.embed, I.inverse, I.leftInverse, I.rightInverse⟩, I.forward.exact _ _⟩

def comparison {B : Type} {P : Order B} (W : WellOrderedNotation N)
    (I : Capability.Notation.OrderIsomorphism N.order P) : Comparison :=
  ⟨_,_,_,_,toRel I, wo W⟩

open OrdinalAnalysisAdapters.LaverTransfer in
def diagonalIso : Capability.Notation.OrderIsomorphism historyNotation.order diagonal.order where
  forward :=
    { embed := fun x => ⟨address x, x, rfl⟩
      injective := fun x y h => embedding.injective x y (congrArg Subtype.val h)
      exact := embedding.exact }
  inverse := fun h => Classical.choose h.property
  leftInverse := fun h => embedding.injective _ _ (Classical.choose_spec
    (show ∃ x, address x = address h from ⟨h,rfl⟩))
  rightInverse := fun h => Subtype.ext (Classical.choose_spec h.property)

def pair : Presentation → Comparison
  | .cnf => comparison e0WellOrdered (numericalIso e0Effective)
  | .powers => comparison rca0ProvidesWO.witness (numericalIso rca0ProvidesEffective.witness)
  | .veblen => comparison gammaWellOrdered (numericalIso gammaEffective)
  | .union => comparison countableWellOrdered countableIso
  | .bh => comparison (OrdinalAnalysisAdaptersParameterFree436.cutWellOrdered 2 1
      (Nat.zero_lt_succ _)) (freshIso 1)
  | .history =>
    let e := toRel OrdinalAnalysisAdapters436.ClockTransfer.iso
    letI : IsWellOrder OrdinalAnalysisAdapters.GradedClocks.literalHistories.Carrier
      OrdinalAnalysisAdapters.GradedClocks.literalHistories.lt := wo historyWellOrdered
    ⟨_,_,_,_,e,e.toRelEmbedding.isWellOrder⟩
  | .marker => comparison historyWellOrdered diagonalIso
  | .collapse g d => comparison (fixedHistoryWellOrdered g d) (fixedMarkerIso g d)

variable (p : Presentation)

def left := @Ordinal.typein _ (pair p).r (pair p).well
def right :=
  let := (pair p).well
  @Ordinal.typein _ (pair p).s (pair p).e.symm.toRelEmbedding.isWellOrder

theorem exactMap :
    Capability.Calibration.ExactRankMap (· ≤ ·) (left p) (right p) (pair p).e := by
  let := (pair p).well
  let := (pair p).e.symm.toRelEmbedding.isWellOrder
  constructor
  intro a
  have e := Ordinal.typein_apply (pair p).e.toInitialSeg a
  exact ⟨le_of_eq e.symm, le_of_eq e⟩

theorem upper :
    Capability.Calibration.PointwiseRankUpper (· ≤ ·) (left p) (right p) (pair p).e :=
  Capability.Calibration.upper_ofExactRankMap (exactMap p)

theorem lower :
    Capability.Calibration.PointwiseRankLower (· ≤ ·) (left p) (right p) (pair p).e :=
  Capability.Calibration.lower_ofExactRankMap (exactMap p)

theorem equivalence (a : (pair p).A) :
    Capability.Calibration.RankEquivalence (· ≤ ·) (left p a) (right p ((pair p).e a)) :=
  (exactMap p).exact a

end OrdinalAnalysis.Positions
