import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelRoot
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardFiniteEpsilon
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardHistoryType
import ParameterFreeReadersRank.GroupedRank
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree
open Aperture.Bridge NativeQuery.TreeOrdinalInterpretation Ordinal
open ParameterFreeReaders.VeblenWitness ParameterFreeReaders.Numeric

theorem directReaderQueryLevelStrict (m d : Nat) :
    rank (actualQueryTree (dispatch directOp)
      (closedReader_accessible (boardReaderDirTyped m d) (dispatch directOp))) <
        Buchholz.finiteLevelOrdinal (m+2) := by
  let t := (boardReaderDir m d).term
  let h := boardReaderDirLevelTyped m d
  let w := fullStepWF h.typed (dispatch directOp)
  let F : LegalHistory (dispatch directOp) t→Ordinal := @WellFounded.rank _ (fullStep (dispatch directOp) t) w
  have hs : ∀ u v : LegalHistory (dispatch directOp) t,
      (∃ a,u.val=v.val++[a])→F u<F v := by
    intro u v hu
    let : WellFounded (fullStep (dispatch directOp) t) := w
    exact WellFounded.rank_lt_of_rel (show fullStep (dispatch directOp) t u v from hu)
  have hr := readerTreeRankBound F hs (closedReader_accessible h.typed (dispatch directOp)) [] rfl
  rw [readerTreeExact] at hr
  exact hr.trans_lt (h.groupedFullRankUpper directOp)

theorem actualBoardFiniteLevelStrict (m d : Nat) :
    rank (branch (fun _=>true) (start : Position) (accessible (boardStops m d))) <
      Buchholz.finiteLevelOrdinal (m+2) :=
  (mono (actualBoardPublishedQueryUpper m d (dispatch directOp))).trans_lt
    (directReaderQueryLevelStrict m d)

#print axioms actualBoardFiniteLevelStrict
end Aperture.Graded.Port.DirectReader

namespace Aperture.Graded.Port.Numerical
open Aperture.Tree NativeQuery.TreeOrdinalInterpretation Ordinal ParameterFreeReaders.Buchholz
open scoped Ordinal

theorem actualHistoryFiniteLevelStrict (m d : Nat) :
    rank (histories m d true [])<finiteLevelOrdinal (m+2) := by
  have he : (ε₀:Ordinal.{0})≤finiteLevelOrdinal (m+2) := epsilonZeroLeFiniteLevel (by omega)
  by_cases hm : m=0
  · subst m
    exact (mono (bottomSame d true).1).trans_lt ((directArrowRankStrict d true).trans_le he)
  · rcases (Controls.bundled m d true (Nat.pos_of_ne_zero hm)).1 with a|b
    · exact (mono a.1).trans_lt ((directArrowRankStrict d true).trans_le he)
    · exact (mono b.1).trans_lt (DirectReader.actualBoardFiniteLevelStrict m d)

theorem actualHistoryTypeFiniteLevelStrict (m d : Nat) :
    Ordinal.type (K m d).lt<finiteLevelOrdinal (m+2) :=
  directOrderStrictOfRank m d _ (finiteLevelEpsilon (by omega))
    ((omega0_lt_epsilon 0).trans_le (epsilonZeroLeFiniteLevel (by omega))) (actualHistoryFiniteLevelStrict m d)

theorem actualHistoryTypeFinitePsiStrict (m d : Nat) :
    Ordinal.type (K m d).lt<ClassicalBuchholz.Full.psi (some 0) (ClassicalBuchholz.marker (m+3)) :=
  finiteLevelOrdinaryPsi (m+2) (by omega) ▸ actualHistoryTypeFiniteLevelStrict m d

#print axioms actualHistoryFiniteLevelStrict
#print axioms actualHistoryTypeFinitePsiStrict
end Aperture.Graded.Port.Numerical
