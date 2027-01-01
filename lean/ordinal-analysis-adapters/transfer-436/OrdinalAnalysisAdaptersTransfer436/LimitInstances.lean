-- Search terms · cofinal sequences | marker orders | nonzero limits
import OrdinalAnalysis.LimitSequences
import OrdinalAnalysisAdapters436.GradedClocks
import MarkerCapabilities
import FiniteOrderCollapsing.ClockNativeEmbedding

/-! Host fundamental sequences at every genuine nonzero limit.
The order predicates are unchanged. No computable test for limits or
object-theory proof is inferred. The marker result needs only linearity.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.Limits
open OrdinalAnalysis OrdinalAnalysis.LimitSequences
open OrdinalAnalysisAdapters.GradedClocks OrdinalAnalysisAdapters.LaverMarkers
open FiniteTrace.ClockNative Aperture.MarkerAddress

noncomputable def clock :
    Capability.Notation.FundamentalSequence literalHistories (IsLimit literalHistories) :=
  fundamental literalHistories
    ⟨fun a b c _ _ _ => literalAll_linear.trans a b c trivial trivial trivial,
     fun a b _ _ => literalAll_linear.comparable a b trivial trivial⟩
    Subtype.val (fun _ _ => Subtype.ext)

noncomputable def laver (M : Interface) (q : Nat) :
    Capability.Notation.FundamentalSequence (markerOrder M q) (IsLimit (markerOrder M q)) :=
  fundamental (markerOrder M q)
    ⟨fun a b c _ _ _ => beforeCode_trans M q a b c,
      fun a b _ _ => beforeCode_linear M q a b⟩
    Subtype.val (fun _ _ => Subtype.ext)

noncomputable def collapse (g d : Nat) :
    Capability.Notation.FundamentalSequence (fixedMarkerOrder g d) (IsLimit (fixedMarkerOrder g d)) :=
  fundamental (fixedMarkerOrder g d)
    ⟨(fixedMarkerWellOrdered g d).trans,(fixedMarkerWellOrdered g d).total⟩
    (fun a => Aperture.KB.pack ((fixedMarkerIso g d).inverse a).val) (by
      intro a b h
      let I := fixedMarkerIso g d
      have e : I.inverse a = I.inverse b := by
        apply Subtype.ext
        simpa only [Aperture.KB.unpack_pack] using congrArg Aperture.KB.unpack h
      exact (I.rightInverse a).symm.trans ((congrArg I.forward.embed e).trans (I.rightInverse b)))

theorem clockBelow :
    Capability.Notation.FundamentalBelow literalHistories (IsLimit literalHistories) clock.sequence :=
  clock.below
theorem clockIncreasing :
    Capability.Notation.FundamentalIncreasing literalHistories (IsLimit literalHistories) clock.sequence :=
  clock.increasing
theorem clockCofinal :
    Capability.Notation.FundamentalCofinal literalHistories (IsLimit literalHistories) clock.sequence :=
  clock.cofinal

theorem laverBelow (M : Interface) (q : Nat) :
    Capability.Notation.FundamentalBelow (markerOrder M q) (IsLimit (markerOrder M q)) (laver M q).sequence :=
  (laver M q).below
theorem laverIncreasing (M : Interface) (q : Nat) :
    Capability.Notation.FundamentalIncreasing (markerOrder M q) (IsLimit (markerOrder M q)) (laver M q).sequence :=
  (laver M q).increasing
theorem laverCofinal (M : Interface) (q : Nat) :
    Capability.Notation.FundamentalCofinal (markerOrder M q) (IsLimit (markerOrder M q)) (laver M q).sequence :=
  (laver M q).cofinal

theorem collapseBelow (g d : Nat) :
    Capability.Notation.FundamentalBelow (fixedMarkerOrder g d) (IsLimit (fixedMarkerOrder g d)) (collapse g d).sequence :=
  (collapse g d).below
theorem collapseIncreasing (g d : Nat) :
    Capability.Notation.FundamentalIncreasing (fixedMarkerOrder g d) (IsLimit (fixedMarkerOrder g d)) (collapse g d).sequence :=
  (collapse g d).increasing
theorem collapseCofinal (g d : Nat) :
    Capability.Notation.FundamentalCofinal (fixedMarkerOrder g d) (IsLimit (fixedMarkerOrder g d)) (collapse g d).sequence :=
  (collapse g d).cofinal

end OrdinalAnalysisAdapters.Limits
