import OrdinalAnalysisAdaptersTransfer436.GraphReplay
import GradedClocks.GraphMarkerLift
import MarkerCapabilities
import FiniteOrderCollapsing.ClockNativeEmbedding

/-!
Search terms · Laver chart | physical marker | diagonal repetition |
collapse marker | replay descent | local cofinality

Keep the actual replay machine and change only its quotation. Laver
cofinality also has to cover addresses not in the diagonal embedding.
The collapsing result is restricted to the fixed-width marker image.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.GraphReplay
open OrdinalAnalysis OrdinalAnalysis.Operational
open Aperture.KB (Word)
open StockSponsor.Graph (index index_word Port live)
open Capability.Reduction
open Aperture.MarkerAddress Aperture.MarkerAddress.Graph
open OrdinalAnalysisAdapters.LaverMarkers

variable (g d : Nat)
abbrev chart := markerOrder interface 0
def name (h : Word) := liftCode (index g d h)

theorem chartLegal : QuoteLegality (machine g d) chart (name g d) :=
  fun h hv => liftLegal (quoteLegality g d h hv)

private theorem reflects {x y : Word} (hx : valid g d x) (hy : valid g d y) :
    chart.before (name g d x) (name g d y) ↔
      Aperture.Graded.Wide.literalOrder.lt (index g d x) (index g d y) :=
  iff_of_eq (congrArg (· = true) (liftCompare (quoteLegality g d x hx) (quoteLegality g d y hy)))

theorem chartStrict : StrictMachineDescent (machine g d) chart (name g d) := by
  intro job x l y h e
  exact (reflects g d (validityPreservation g d job x l y h e) h.2).mpr
    (strictMachineDescent g d job x l y h e)

theorem chartDecrease : LimitChildDecreases (target g d) (machine g d) chart
    (name g d) (limit g d) child :=
  fun job x p a h w l => chartStrict g d job x _ _ h (limitChild g d job x p a h w l)

theorem chartIncreasing : LimitChildrenIncreasing (target g d) (machine g d) chart.before
    (name g d) (limit g d) Nat.lt child := by
  rintro _ _ _ m n _ ⟨_,⟨p⟩⟩ _ e
  exact (reflects g d ((StockSponsor.Graph.index_legal ..).mp (live (p.advance m)))
    ((StockSponsor.Graph.index_legal ..).mp (live (p.advance n)))).mpr ((p.increasing m n).mpr e)

private theorem high (x : Word) : 2 ≤ name g d x :=
  Nat.le_add_left _ _

theorem chartCofinal : LimitChildrenCofinal (target g d) (machine g d) chart.before
    (name g d) (limit g d) child := by
  rintro _ x _ y h ⟨_,⟨p⟩⟩ _ lo
  let n := Aperture.KB.pack (indexWord (decodePath y))
  refine ⟨n,.inr ?_⟩
  have v : validCode interface 0 (name g d x) = true := chartLegal g d x h.2
  have u : validCode interface 0 (name g d (x ++ [n])) = true :=
    chartLegal g d _ ((StockSponsor.Graph.index_legal ..).mp (live (p.advance n)))
  change beforeCode interface 0 y (name g d x) = true at lo
  change beforeCode interface 0 y (name g d (x ++ [n])) = true
  simp only [beforeCode,v,u,Nat.not_lt.mpr (high g d _),ite_true,ite_false] at lo ⊢
  split
  · split
    · rename_i lt
      exact decide_eq_true (Nat.lt_of_lt_of_le lt (high g d _))
    · rename_i good ge
      simp only [good,ge,ite_true,ite_false,name,liftCode,pathRoundtrip,index_word] at lo ⊢
      have eq : indexWord (liftWord (g :: d :: (x ++ [n]))) =
          indexWord (liftWord (g :: d :: x)) ++ [repeatIndex n] := by
        simp [indexWord, liftWord]
      rw [eq]
      apply StockSponsor.Graph.above _ _ lo _ _ []
      change n ≤ repeatIndex n
      unfold repeatIndex Aperture.Batch.encode
      omega
  · simp

open FiniteTrace.ClockNative

theorem collapseLegal : QuoteLegality (machine g d) (fixedMarkerOrder g d) (mark g d) := by
  intro h e
  refine ⟨h,?_,rfl⟩
  rw [accepted_exact]
  have v := quoteLegality g d h e
  change Aperture.KB.valid (Aperture.Graded.capOmega true)
    (Aperture.KB.unpack (index g d h+1)) = true at v
  rw [index_word] at v
  exact v

theorem collapseStrict :
    StrictMachineDescent (machine g d) (fixedMarkerOrder g d) (mark g d) := by
  intro job x l y _ e
  obtain ⟨_,_,_,a,_,_,rfl⟩ := validUpdate g d e
  exact (mark_order_exact g d _ _).mpr (Aperture.KB.earlierExtension x a)

end OrdinalAnalysisAdapters436.GraphReplay
