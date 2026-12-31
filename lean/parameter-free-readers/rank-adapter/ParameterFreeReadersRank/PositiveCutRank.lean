import ParameterFreeReadersRank.ChronologicalReaderRank
import ParameterFreeReadersCoding.PositiveCutReader

namespace ParameterFreeReaders.Buchholz
open OrdinalAnalysis

/-- Literal positive finite Buchholz program, with the ordinary
presentation and the actual chronological state machine. -/
def positiveCutReader (m k : Nat) (hm : 0<m) (hk : 0<k) :
    ChronologicalReader (presentationPR m k) m :=
  ⟨positiveReader m k hm,positiveReaderOp m k,positiveReaderLevel m k hm,
    positiveReaderCorrect m k hm hk⟩

theorem positiveCutDraws (m k : Nat) (hm : 0<m) (hk : 0<k) (xs : List Nat) :
    (positiveCutReader m k hm hk).DrawPrefix xs ↔ validCutPrefix m k xs :=
  (positiveCutReader m k hm hk).drawPrefixExact xs

/-- Exact actual query rank, not a comparison of abstract ordinal labels
or a rank assumption in the realization certificate. -/
theorem positiveCutActualRank (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let d := positiveCutReader m k hm hk
    let := presentationWellOrder m k hm hk
    let : WellFounded d.cutActualStep := d.cutActualRelation ▸
      OrdinalAnalysis.ReadingAdversary.correct_wf
        (OrdinalAnalysis.Chronological.correct (CutLT m k) (presentationWF m k hm hk))
    WellFounded.rank d.cutActualStep [] = Ordinal.type (presentationRelation m k) :=
  (positiveCutReader m k hm hk).cutActualQueryRank hm hk

#print axioms positiveCutReader
#print axioms positiveCutDraws
#print axioms positiveCutActualRank

end ParameterFreeReaders.Buchholz
