import ParameterFreeReadersRank.PositiveRankCofinality
import ParameterFreeReadersRank.FullHistoryRank

namespace ParameterFreeReaders.Buchholz
open OrdinalAnalysis

noncomputable def positiveFullRank (m k : Nat) (hm : 0<m) (hk : 0<k) : Ordinal :=
  let d := positiveCutReader m k hm hk
  fullRootRank d.level.typed d.op

noncomputable def positiveHistoryType (m k : Nat) (hm : 0<m) (hk : 0<k) : Ordinal :=
  let d := positiveCutReader m k hm hk
  let := historyKBWellOrder d.level.typed d.op
  Ordinal.type (historyKB d.op d.term)

theorem positiveQueryLeFull (m k : Nat) (hm : 0<m) (hk : 0<k) :
    positiveRankValue m k hm hk ≤ positiveFullRank m k hm hk := by
  let d := positiveCutReader m k hm hk
  let wf : WellFounded d.cutActualStep := d.cutActualRelation ▸
    ReadingAdversary.correct_wf (Chronological.correct (CutLT m k) (presentationWF m k hm hk))
  exact d.queryLeFull wf

theorem positiveFullLtHistory (m k : Nat) (hm : 0<m) (hk : 0<k) :
    positiveFullRank m k hm hk < positiveHistoryType m k hm hk := by
  let d := positiveCutReader m k hm hk
  exact fullRankBelowKB d.level.typed d.op

/-- The same materialized reader family supplies cofinal lower bounds in
all three actual measures, at every fixed finite level. -/
theorem positiveAllMeasuresLevelCofinal (m : Nat) (hm : 0<m) (a : Ordinal)
    (ha : a<finiteLevelOrdinal m) :
    ∃ k : Nat, ∃ hk : 0<k, a<positiveRankValue m k hm hk ∧
      a<positiveFullRank m k hm hk ∧ a<positiveHistoryType m k hm hk := by
  obtain ⟨k,hk,hc⟩ := cutTypesLevelCofinal m hm a ha
  let := presentationWellOrder m k hm hk
  have hq : a<positiveRankValue m k hm hk := by rw [positiveRankValueExact m k hm hk]; exact hc
  have hf := hq.trans_le (positiveQueryLeFull m k hm hk)
  exact ⟨k,hk,hq,hf,hf.trans (positiveFullLtHistory m k hm hk)⟩

theorem positiveAllMeasuresCofinal (a : Ordinal) (ha : a<countableBuchholzOrdinal) :
    ∃ m k : Nat, ∃ hm : 0<m, ∃ hk : 0<k, a<positiveRankValue m k hm hk ∧
      a<positiveFullRank m k hm hk ∧ a<positiveHistoryType m k hm hk := by
  obtain ⟨m,k,hm,hk,hc⟩ := cutTypesCofinal a ha
  let := presentationWellOrder m k hm hk
  have hq : a<positiveRankValue m k hm hk := by rw [positiveRankValueExact m k hm hk]; exact hc
  have hf := hq.trans_le (positiveQueryLeFull m k hm hk)
  exact ⟨m,k,hm,hk,hq,hf,hf.trans (positiveFullLtHistory m k hm hk)⟩

#print axioms positiveQueryLeFull
#print axioms positiveFullLtHistory
#print axioms positiveAllMeasuresLevelCofinal
#print axioms positiveAllMeasuresCofinal

end ParameterFreeReaders.Buchholz
