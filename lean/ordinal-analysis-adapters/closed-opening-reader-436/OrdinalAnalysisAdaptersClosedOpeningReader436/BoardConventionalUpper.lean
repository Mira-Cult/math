import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderOrdinal
import ParameterFreeReadersRank.AnalyticUpper
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree
open Aperture.Bridge NativeQuery.TreeOrdinalInterpretation Ordinal
open ParameterFreeReaders.VeblenWitness ParameterFreeReaders.Numeric

/-- The direct compiler uses no numerical primitives at all. Fix the
zero primitive operation as one actual primitive-recursive dispatch
for application of the existing reader conventional-label theorem. -/
def directOp : PR 3 := .zero

theorem directReaderQueryStrict (m d : Nat) :
    rank (actualQueryTree (dispatch directOp)
      (closedReader_accessible (boardReaderDirTyped m d) (dispatch directOp))) <
        Buchholz.countableBuchholzOrdinal := by
  let t := (boardReaderDir m d).term
  let h := boardReaderDirTyped m d
  let w := fullStepWF h (dispatch directOp)
  let F : LegalHistory (dispatch directOp) t→Ordinal :=
    @WellFounded.rank _ (fullStep (dispatch directOp) t) w
  have hs : ∀ u v : LegalHistory (dispatch directOp) t,
      (∃ a,u.val=v.val++[a])→F u<F v := by
    intro u v hu
    let : WellFounded (fullStep (dispatch directOp) t) := w
    exact WellFounded.rank_lt_of_rel (show fullStep (dispatch directOp) t u v from hu)
  have hr := readerTreeRankBound F hs (closedReader_accessible h (dispatch directOp)) [] rfl
  rw [readerTreeExact] at hr
  exact hr.trans_lt (h.analyticFullRankUpper directOp)

/-- Direct strict conventional upper, obtained by one closed reader
compiled from the actual board. No external theorem identifying the
proof-theoretic ordinal of Π¹₁-CA₀ is assumed. -/
theorem actualBoardConventionalStrict (m d : Nat) :
    rank (branch (fun _=>true) (start : Position) (accessible (boardStops m d))) <
      Buchholz.countableBuchholzOrdinal :=
  (mono (actualBoardPublishedQueryUpper m d (dispatch directOp))).trans_lt
    (directReaderQueryStrict m d)

#print axioms actualBoardConventionalStrict
end Aperture.Graded.Port.DirectReader
