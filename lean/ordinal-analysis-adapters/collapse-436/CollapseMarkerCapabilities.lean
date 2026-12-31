import FiniteOrderCollapsing.ClockNativeEmbedding
import OrdinalAnalysis.Adapters

/-! Exact canonical fixed-width marker profile. The full recursively
supported term order remains a different presentation. -/
namespace OrdinalAnalysisAdapters.CollapseMarkers
open OrdinalAnalysis OrdinalAnalysis.Adapters FiniteTrace.ClockNative

def markerKey (g d : Nat) : AdapterKey :=
  ⟨s!"Z_{g+2}",s!"clock-native marker; width {d}",none⟩

def markerProfile (g d : Nat) : Profile (markerKey g d) OrdinalNotation :=
  ⟨fixedMarkerNotation g d⟩

instance markerProvidesWO (g d : Nat) : Provides (markerProfile g d) WellOrderedNotation :=
  provide _ _ (fixedMarkerWellOrdered g d)

instance markerProvidesIso (g d : Nat) :
    Provides (markerProfile g d)
      (fun N => Capability.Notation.OrderIsomorphism (fixedHistoryOrder g d) N.order) :=
  provide _ _ (fixedMarkerIso g d)

#print axioms markerProvidesWO
#print axioms markerProvidesIso
end OrdinalAnalysisAdapters.CollapseMarkers
