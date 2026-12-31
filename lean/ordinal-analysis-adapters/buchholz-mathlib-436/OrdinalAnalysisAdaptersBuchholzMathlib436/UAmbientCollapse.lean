import OrdinalAnalysisAdaptersBuchholzMathlib436.URelativeWellOrder
import OrdinalAnalysisAdaptersBuchholzMathlib436.CountableCollapse
import OrdinalAnalysisAdaptersBuchholzMathlib436.UCountability
set_option autoImplicit false
namespace ClassicalBuchholz.URemainder
open Ordinal Set ClassicalBuchholz
open OrdinalAnalysis.CountableCollapse
open scoped Ordinal Cardinal
noncomputable section
universe u
variable {Tail : Type u} (s : Tail→List OmegaOne) (less : Tail→Tail→Prop)
variable (hw : WellFounded less)
variable (hc : ∀ β : OmegaOne, Countable {t : Tail // ∀ x∈s t,x.val<β.val})

theorem omegaOneEqMarker : (ω₁:Ordinal.{0})=ClassicalBuchholz.marker 1 := by simp [ClassicalBuchholz.marker]

def combinedFrame : Frame (ELabel (ω₁:Ordinal.{0}) Tail) where
  lt := Extended.before less
  wf := combinedWF 1 (by rw [omegaOneEqMarker];exact marker_mono (by decide)) hw
  support := Extended.support s
  countable β:=combinedCountable s β (hc β)

def ambientCollapse : ExtendedCollapse (fun x y : OmegaOne=>x.val<y.val) s less :=
  ⟨(combinedFrame s less hw hc).theta,(combinedFrame s less hw hc).thetaSupport,
    (combinedFrame s less hw hc).thetaCompare⟩

theorem combinedExactMarker :
    marker (leastExtended (ambientCollapse s less hw hc) (combinedFrame s less hw hc).wf)=unionBenchmark :=
  exactLeastMarker _ _

theorem combinedGeneratedU
    (ht : ∀ a b c,less a b→less b c→less a c) (x : OmegaOne) :
    (semanticBoundary (ambientCollapse s less hw hc) (combinedFrame s less hw hc).wf (combinedTrans ht)).Generated .separator x
      ↔ x.val<unionBenchmark :=
  generatedU _ _ _ _

#print axioms ambientCollapse
#print axioms combinedGeneratedU
end
end ClassicalBuchholz.URemainder
