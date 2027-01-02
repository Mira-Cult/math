import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderSimulation
import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderSpectrum
namespace ParameterFreeReaders.ZeroReader
open Aperture Aperture.Tree Aperture.Bridge Ordinal
open ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Buchholz ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.PhysicalPlacement
open Aperture.KB.OrdinalUpper NativeQuery.TreeOrdinalInterpretation
open scoped Ordinal
set_option autoImplicit false
noncomputable section

/-- The exact original query tree of every level-zero admitted reader
(including arbitrary PR dispatchers and arbitrary arrow-result Rec). -/
theorem zeroQueryStrict {t : ParameterFreeReaders.Term} (h : LevelTyped 0 [] t .nat) (op : Op) :
    ordinalRank (actualQueryTree op (closedReader_accessible h.typed op))<ε₀ := by
  obtain ⟨d⟩:=levelZeroSimple h
  rw [←nativeRankRead]
  exact (mono (actualSourceCover d op (closedReader_accessible h.typed op))).trans_lt (rootBound d)

theorem zeroMeasureStrict {t : ParameterFreeReaders.Term} (h : LevelTyped 0 [] t .nat) (op : Op) :
    executionMeasure op (closedReader_accessible h.typed op)<ε₀ := by
  have hq:=zeroQueryStrict h op
  exact (executionMeasureBudget _ _).trans
    (epsilonMul (omega0_lt_epsilon 0) (epsilonAdd hq (one_lt_omega0.trans (omega0_lt_epsilon 0))))

theorem zeroFullStrict {t : ParameterFreeReaders.Term} (h : LevelTyped 0 [] t .nat) (op : Op) :
    fullRootRank h.typed op<ε₀ :=
  (fullRankMeasure h.typed op).trans_lt (zeroMeasureStrict h op)

theorem zeroHistoryStrict {t : ParameterFreeReaders.Term} (h : LevelTyped 0 [] t .nat) (p : PR 3) :
    Ordinal.type (readerOrder h.typed p).lt<ε₀ := by
  let u:=fullCover (Numeric.dispatch p) (closedReader_accessible h.typed (Numeric.dispatch p))
  have hR : rank u<ε₀ := by
    rw [nativeRankRead]
    exact (fullCoverRank _ _).trans_lt (zeroMeasureStrict h _)
  exact (typeBound _ _ (readerHistoryLabelStrict h.typed p) _ (readerHistoryLabelBound h.typed p)).trans_lt
    (epsilonAdd (omega0_lt_epsilon 0) (weightBelow u hR))

theorem zeroQueryUpper :
    (⨆ r : LevelReader 0,r.queryRank)≤ε₀ :=
  Ordinal.iSup_le (fun r=>(zeroQueryStrict r.level _).le)

theorem zeroFullUpper :
    (⨆ r : LevelReader 0,r.fullRank)≤ε₀ :=
  Ordinal.iSup_le (fun r=>(zeroFullStrict r.level _).le)

theorem zeroHistoryUpper :
    (⨆ r : LevelReader 0,r.historyType)≤ε₀ :=
  Ordinal.iSup_le (fun r=>(zeroHistoryStrict r.level _).le)

#print axioms zeroQueryStrict
#print axioms zeroFullStrict
#print axioms zeroHistoryStrict
#print axioms zeroQueryUpper
#print axioms zeroFullUpper
#print axioms zeroHistoryUpper
end
end ParameterFreeReaders.ZeroReader
