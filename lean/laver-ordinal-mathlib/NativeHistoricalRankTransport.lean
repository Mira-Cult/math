import NativeHistoricalQuietGraph
import NativeChronologicalCoverage

namespace NativeLongAsk
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeCalibration
noncomputable section

def forgetProgress (q : QuietGraph.QuietState) : HistoricalQuietGraph.State :=
  ⟨q.val,q.property.1,q.property.2.2.1⟩

theorem forgetActive (q : QuietGraph.QuietState) :
    HistoricalQuietGraph.active (forgetProgress q) = QuietGraph.active q := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoricalQuietGraph.activeIff _ 0,QuietGraph.activeIff]
  constructor
  · rintro ⟨u,hu⟩
    exact QuietGraph.noValueStep hu
  · intro hv
    exact q.property.2.2.2.resolve_left hv 0

theorem forgetQuery (q : QuietGraph.QuietState) (n : Nat)
    (h : QuietGraph.active q = true) :
    HistoricalQuietGraph.queryAt (forgetProgress q) n = forgetProgress (QuietGraph.queryAt q n) := by
  apply HistoricalQuietGraph.queryAtUnique
  · rw [forgetActive,h]
  · exact QuietGraph.queryAtMacro q n h

def typedObserver : ChronologicalObserver QuietGraph.source where
  queryAt := QuietGraph.queryAt
  edge q n a := ⟨(QuietGraph.activeIff q).1 a,n,QuietGraph.queryAtMacro q n a⟩

def historicalObserver : ChronologicalObserver HistoricalQuietGraph.source where
  queryAt := HistoricalQuietGraph.queryAt
  edge q n a := ⟨n,HistoricalQuietGraph.queryAtMacro q n a⟩

theorem forgetRank (q : QuietGraph.QuietState) :
    NativeConcreteOrdinal.sourceOrdinalRank HistoricalQuietGraph.source (forgetProgress q) =
      NativeConcreteOrdinal.sourceOrdinalRank QuietGraph.source q := by
  exact sourceRankMap QuietGraph.source HistoricalQuietGraph.source forgetProgress forgetActive
    (fun q i h => forgetQuery q (diagPair i).1 h) q

theorem forgetRootRank (q : QuietGraph.QuietState) :
    rootRank HistoricalQuietGraph.source (forgetProgress q) = rootRank QuietGraph.source q := by
  exact rootRankMap QuietGraph.source HistoricalQuietGraph.source forgetProgress forgetActive
    (fun q i h => forgetQuery q (diagPair i).1 h) q

#print axioms forgetActive
#print axioms forgetQuery
#print axioms forgetRank
#print axioms forgetRootRank
end
end NativeLongAsk
