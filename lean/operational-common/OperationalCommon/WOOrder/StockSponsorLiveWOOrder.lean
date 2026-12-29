import OperationalCommon.WONecessary.StockSponsorLiveWONecessary
import FiniteOrderAnalysis.Internal.ApertureWidthOrder


/-!
**Search terms** · same paid move in both old order presentations, finite
order rootless width-major comparison and the all-grades literal
order. Arbitrary lower numerals can be beaten by every frame of a
single genuine execution, including its final mark.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

open Aperture.Batch (encode decode decoded)
open Aperture.KB (pack unpack)

def localPrice (x : Frame g d) := encode d (pack x.word)

theorem localCompare (K : Nat) (x y : Frame g d) :
    test (Levels.Widths.bare K) (localPrice y) (localPrice x) =
      test literal (mark K y) (mark K x) := by
  rw [localPrice,localPrice,Levels.Widths.compareAt]
  simp only [Nat.lt_irrefl,ite_false,ite_true]
  exact (Graded.Wide.fullSlice K d (pack y.word) (pack x.word)).symm

theorem localBeyond {z : Nat} (x : Frame g d) (l : (decode z).1 < d) (K : Nat) :
    test (Levels.Widths.bare K) z (localPrice x) = 1 := by
  rw [Levels.Widths.characterized]
  have m : (Levels.Widths.widths K).lt z (localPrice x) := by
    apply Or.inl
    rw [localPrice,decoded]
    exact l
  rw [ite_eq_left m]

/-- The parent denotes the top of a single grade block in the
literal all-grades order. -/
def ceiling (K : Nat) := encode K 0

theorem topWord (K : Nat) : unpack (ceiling K + 1) = [K] := by
  change unpack (pack [K]) = _
  exact KB.unpack_pack _

theorem topOK (K : Nat) : Legal (ceiling K) := by
  rw [Graph.Legal,topWord]
  rfl

theorem below {x : Frame g d} (h : Hit K x) : test literal (mark K x) (ceiling K) = 1 := by
  rw [Graph.Numeric.yes,mark,Graph.lt_iff (Graph.live h) (topOK _),Graph.index_word,topWord]
  simp [KB.before]

theorem beyond {z : Nat} {x : Frame g d} (h : Hit K x)
    (a : test literal z (ceiling K) = 1) (b : z < d) :
    test literal z (mark K x) = 1 := by
  rw [Graph.Numeric.yes] at a ⊢
  have e := Graph.live h
  change KB.earlier (Graded.capOmega true) (z+1) (ceiling K+1) = true at a
  change KB.earlier (Graded.capOmega true) (z+1) (mark K x+1) = true
  unfold Legal at e
  cases v : KB.valid (Graded.capOmega true) (unpack (z+1)) with
  | false => simp [KB.earlier,v,e,mark]
  | true =>
    simp only [KB.earlier,v,ite_true,topWord,Bool.and_eq_true] at a
    unfold mark
    simp only [KB.earlier,v,ite_true,e,Bool.true_and]
    rw [Graph.index_word]
    exact Graph.above _ [K] a.2 d (by rw [KB.pack_unpack]; exact b) x.word

theorem ceilingLater {z : Nat} (a : z < K) : test literal z (ceiling K) = 1 := by
  rw [Graph.Numeric.yes]
  change KB.earlier (Graded.capOmega true) (z+1) (ceiling K+1) = true
  have u := topOK K
  unfold Legal at u
  cases v : KB.valid (Graded.capOmega true) (unpack (z+1)) with
  | false => simp [KB.earlier,v,u]
  | true =>
    simp only [KB.earlier,v,ite_true,u,Bool.true_and]
    rw [topWord]
    have e : KB.before (unpack (z+1)) [] = true := by
      rw [KB.unpack]
      rfl
    exact Graph.above _ [] e K (by rw [KB.pack_unpack]; exact a) []

end Machine

end StockSponsor.Live.WOEditor
