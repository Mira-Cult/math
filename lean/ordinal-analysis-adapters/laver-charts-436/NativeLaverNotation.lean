import NativeMarkerClassIso
import NativeHistoricalExactReceipts
import OrdinalAnalysis.VerifiedNotation

/-! The native fixed-chart legal class order and its exact numerical
receipt-address presentation implement the neutral notation interface.
This does not assert a grade-wide calibration or a uniform proof printer. -/
namespace NativeLaverNotation
open OrdinalAnalysis NativeOrderAssembly
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
open Aperture Aperture.MarkerAddress NativeMarkerClassIso

def classNotation {M : Carrier} (G : Good M) (P : LocalStair G) : OrdinalNotation :=
  OrdinalNotation.ofOrder { legal := fun _ : RankClass G P => True, before := classLt G P }

instance classWellOrdered {M : Carrier} (G : Good M) (P : LocalStair G) :
    WellOrderedNotation (classNotation G P) where
  irrefl a _ := (classWO G P).irrefl a
  trans _ _ _ _ _ _ h k := (classWO G P).trans h k
  total a b _ _ := by
    rcases (classWO G P).tri a b with h|e|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl e
    · exact Or.inr (Or.inr h)
  wf := ⟨InvImage.wf Subtype.val (classWO G P).wf⟩

def markNotation (M : Interface) (q : Nat) : OrdinalNotation :=
  OrdinalNotation.ofOrder (Code:=Nat) {
    legal := fun a => validCode M q a = true
    before := fun a b => beforeCode M q a b = true
  }

theorem markWellOrderedOfIso {M : Interface} {q : Nat} {A : Type} {r : A→A→Prop}
    (W : WOData A r) (I : Iso (codeLt M q) r) :
    WellOrderedNotation (markNotation M q) where
  irrefl a ha h := W.irrefl _ ((I.order ⟨a,ha⟩ ⟨a,ha⟩).mpr h)
  trans a b c ha hb hc h k :=
    (I.order ⟨a,ha⟩ ⟨c,hc⟩).mp
      (W.trans ((I.order ⟨a,ha⟩ ⟨b,hb⟩).mpr h) ((I.order ⟨b,hb⟩ ⟨c,hc⟩).mpr k))
  total a b ha hb := by
    rcases W.tri (I.f ⟨a,ha⟩) (I.f ⟨b,hb⟩) with h|e|h
    · exact Or.inr (Or.inl ((I.order ⟨a,ha⟩ ⟨b,hb⟩).mp h))
    · exact Or.inl (congrArg (fun x : ValidCodes M q => x.val) (I.inj e))
    · exact Or.inr (Or.inr ((I.order ⟨b,hb⟩ ⟨a,ha⟩).mp h))
  wf := ⟨Subrelation.wf (fun h => (I.order _ _).mpr h) (InvImage.wf I.f W.wf)⟩

theorem exactMarkWellOrdered {S : Type} {M : Interface} {G : SourceGraph S}
    {code : S→Nat} (E : ExactSourceReceipts M G code) (q : S) :
    WellOrderedNotation (markNotation M (code q)) := by
  obtain ⟨I⟩ := exactSourceNumericalClassIso E q
  exact markWellOrderedOfIso
    (classWO (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q)) I

instance physicalMarkWellOrdered : WellOrderedNotation (markNotation Graph.interface 0) := by
  obtain ⟨I⟩ := actualGraphNumericalClassIso
  exact markWellOrderedOfIso
    (classWO (NativeGraphSource.chart (Graded.capOmega true)).board.good
      (NativeGraphSource.chartStair (Graded.capOmega true))) I

/-- The exact deployed numerical marker for a selected-quiet native reader. -/
abbrev historicalMarkNotation (q : NativeLongAsk.HistoricalQuietGraph.State) : OrdinalNotation :=
  markNotation NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.markerNative
    (NativeLongAsk.HistoricalQuietGraph.stateCode q)

instance historicalMarkWellOrdered (q : NativeLongAsk.HistoricalQuietGraph.State) :
    WellOrderedNotation (historicalMarkNotation q) :=
  exactMarkWellOrdered NativeLongAsk.HistoricalQuietGraph.historicalExactReceipts q

#print axioms historicalMarkWellOrdered

#print axioms classWellOrdered
#print axioms exactMarkWellOrdered
#print axioms physicalMarkWellOrdered
end NativeLaverNotation
