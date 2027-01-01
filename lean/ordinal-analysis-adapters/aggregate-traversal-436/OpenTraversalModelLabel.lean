import OpenTraversalModelAtoms
import OpenTraversalModelPrefix

/-! Source-model interface for the canonical raw finite trace label.
The exact prefix receipt and full-support predicates are the two
unchanged components of actual flatLabelPR. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}
attribute [local irreducible] prefixReceiptPR fullSupportPR flatLabelPR

def arityM (r : Q B) := F r
def addressM (r : Q B) := F (G r)
def receiptM (r : Q B) := G (G r)

theorem flatLabelSound (g n : Nat) (r : Q B) (h : at1 (flatLabelPR g n) r=O) :
    PrefixReceiptData g n (arityM r) (addressM r) (receiptM r) ∧
      ∀ i,i<ₚ arityM r→atomsM (addressM r) i=O := by
  unfold flatLabelPR at1 at h
  rw [andModel] at h
  have hc:=h.1
  change at1 (prefixReceiptPR g n) r=O at hc
  have e : pairN (arityM r) (pairN (addressM r) (receiptM r))=r:=by
    unfold arityM addressM receiptM
    change Packed.pairN (Packed.F r) (Packed.pairN (Packed.F (Packed.G r)) (Packed.G (Packed.G r)))=r
    rw [Packed.decodePair,Packed.decodePair]
  rw [←e] at hc
  refine ⟨prefixReceiptSound _ _ _ _ _ hc,?_⟩
  have he:=h.2
  simp only [twoE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,Fin.cases_zero] at he
  exact (fullSupportModel _ _).mp he

#print axioms flatLabelSound
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

