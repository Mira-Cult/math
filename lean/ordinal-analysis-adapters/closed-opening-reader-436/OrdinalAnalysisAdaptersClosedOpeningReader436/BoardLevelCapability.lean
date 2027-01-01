import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelUpper
import OrdinalAnalysis.Adapters
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open OrdinalAnalysis OrdinalAnalysis.Adapters ParameterFreeReaders ParameterFreeReaders.VeblenWitness ParameterFreeReaders.Numeric
open NativeQuery.TreeOrdinalInterpretation Ordinal

noncomputable def sourceBoardRank (i : Nat×Nat) : Ordinal :=
  rank (branch (fun _=>true) (start : Position) (accessible (boardStops i.1 i.2)))
noncomputable def targetReaderRank (x : Checked [] .nat) : Ordinal :=
  rank (actualQueryTree (dispatch directOp) (closedReader_accessible x.typed (dispatch directOp)))

def directBoardReaderMap (i : Nat×Nat) : Checked [] .nat := boardReaderDir i.1 i.2

theorem directBoardPointwiseRank : Capability.Calibration.PointwiseRankUpper (·≤·) sourceBoardRank targetReaderRank directBoardReaderMap :=
  fun i => mono (actualBoardPublishedQueryUpper i.1 i.2 (dispatch directOp))

def directBoardReaderKey : AdapterKey := ⟨"parameter-free positive openings","actual direct board to typed reader",none⟩
def directBoardReaderProfile : Profile directBoardReaderKey (Nat×Nat→Checked [] .nat) := ⟨directBoardReaderMap⟩
scoped instance directBoardReaderProvides : Provides directBoardReaderProfile
    (Capability.Calibration.PointwiseRankUpper (·≤·) sourceBoardRank targetReaderRank) :=
  provide _ _ directBoardPointwiseRank

theorem directBoardFiniteUpperCapability (m : Nat) : Capability.Calibration.SupremumUpperBound (·≤·)
    (fun d : Nat => sourceBoardRank (m,d)) (Buchholz.finiteLevelOrdinal (m+2)) :=
  fun d => (actualBoardFiniteLevelStrict m d).le

#print axioms directBoardPointwiseRank
#print axioms directBoardReaderProvides
#print axioms directBoardFiniteUpperCapability
end Aperture.Graded.Port.DirectReader
