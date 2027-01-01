import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardHistoryType
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBetaFixed
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Tree NativeQuery.TreeOrdinalInterpretation Ordinal
open ParameterFreeReaders.Buchholz

/-- All actual canonical accepted histories, including the arrow-only
    constituent at level zero and the decorated constituent at positive
    levels, have strict rank below the ordinary countable boundary. -/
theorem actualHistoryConventionalStrict (m d : Nat) :
    rank (histories m d true [])<countableBuchholzOrdinal :=
  directHistoryRankStrict m d epsilonZeroLeCountable

/-- The exact padded all-natural comparator K has ordinary order type
    strictly below the finite-index Buchholz countable boundary. -/
theorem actualHistoryTypeConventionalStrict (m d : Nat) :
    Ordinal.type (K m d).lt<countableBuchholzOrdinal :=
  directHistoryTypeStrict m d epsilonZeroLeCountable countableEpsilon

theorem actualHistoryTypePsiStrict (m d : Nat) :
    Ordinal.type (K m d).lt<ClassicalBuchholz.Full.psi (some 0) ClassicalBuchholz.Full.omegaMarker :=
  countableOrdinaryBoundary ▸ actualHistoryTypeConventionalStrict m d

#print axioms actualHistoryConventionalStrict
#print axioms actualHistoryTypeConventionalStrict
#print axioms actualHistoryTypePsiStrict
end Aperture.Graded.Port.Numerical

namespace Aperture.Graded.Port.DirectReader
open Aperture.Tree NativeQuery.TreeOrdinalInterpretation Ordinal
open ParameterFreeReaders.Buchholz

theorem actualBoardPsiStrict (m d : Nat) :
    rank (branch (fun _=>true) (start : Position) (accessible (boardStops m d))) <
      ClassicalBuchholz.Full.psi (some 0) ClassicalBuchholz.Full.omegaMarker :=
  countableOrdinaryBoundary ▸ actualBoardConventionalStrict m d

#print axioms actualBoardPsiStrict
end Aperture.Graded.Port.DirectReader
