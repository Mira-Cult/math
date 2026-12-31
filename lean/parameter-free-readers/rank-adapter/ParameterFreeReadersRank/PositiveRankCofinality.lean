import ParameterFreeReadersRank.PositiveCutRank
import ParameterFreeReadersRank.FiniteCutCofinality

namespace ParameterFreeReaders.Buchholz
open OrdinalAnalysis

/-- Actual rank at the empty reply transcript of a concrete positive
finite cut reader. -/
noncomputable def positiveRankValue (m k : Nat) (hm : 0<m) (hk : 0<k) : Ordinal :=
  let d := positiveCutReader m k hm hk
  let wf : WellFounded d.cutActualStep := d.cutActualRelation ▸
    ReadingAdversary.correct_wf (Chronological.correct (CutLT m k) (presentationWF m k hm hk))
  @WellFounded.rank _ d.cutActualStep wf []

theorem positiveRankValueExact (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    positiveRankValue m k hm hk = Ordinal.type (presentationRelation m k) :=
  positiveCutActualRank m k hm hk

def positiveLevelRanks (m : Nat) (hm : 0<m) : Set Ordinal :=
  {a | ∃ k : Nat, ∃ hk : 0<k, a=positiveRankValue m k hm hk}

def positiveRanks : Set Ordinal :=
  {a | ∃ m k : Nat, ∃ hm : 0<m, ∃ hk : 0<k, a=positiveRankValue m k hm hk}

/-- At every fixed positive polymorphism level the generated actual
query ranks have exactly the conventional finite-index marker's
countable order type as their supremum. -/
theorem positiveLevelRanksSup (m : Nat) (hm : 0<m) :
    IsLUB (positiveLevelRanks m hm) (finiteLevelOrdinal m) := by
  constructor
  · rintro a ⟨k,hk,rfl⟩
    let := presentationWellOrder m k hm hk
    rw [positiveRankValueExact m k hm hk]
    exact (cutLevelStrictBound m k hm hk).le
  · intro b hb
    apply le_of_not_gt
    intro h
    obtain ⟨k,hk,hcut⟩ := cutTypesLevelCofinal m hm b h
    let := presentationWellOrder m k hm hk
    exact (not_lt_of_ge (hb (show positiveRankValue m k hm hk∈positiveLevelRanks m hm from ⟨k,hk,rfl⟩)))
      (by rw [positiveRankValueExact m k hm hk]; exact hcut)

/-- The cofinal family consists of compiled readers, not merely abstract
orders: the exact union is the supremum of their actual query ranks. -/
theorem positiveRanksSup : IsLUB positiveRanks countableBuchholzOrdinal := by
  constructor
  · rintro a ⟨m,k,hm,hk,rfl⟩
    let := presentationWellOrder m k hm hk
    rw [positiveRankValueExact m k hm hk]
    exact (cutStrictBound m k hm hk).le
  · intro b hb
    apply le_of_not_gt
    intro h
    obtain ⟨m,k,hm,hk,hcut⟩ := cutTypesCofinal b h
    let := presentationWellOrder m k hm hk
    exact (not_lt_of_ge (hb (show positiveRankValue m k hm hk∈positiveRanks from ⟨m,k,hm,hk,rfl⟩)))
      (by rw [positiveRankValueExact m k hm hk]; exact hcut)

#print axioms positiveLevelRanksSup
#print axioms positiveRanksSup

end ParameterFreeReaders.Buchholz
