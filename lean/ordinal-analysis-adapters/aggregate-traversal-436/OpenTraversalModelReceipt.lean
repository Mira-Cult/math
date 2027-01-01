import NumericBHModelArithmetic
import OpenTraversalFlatPR
import TraversalPositionReceipt
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section
variable {B : Base}
attribute [local irreducible] openLocalOK openCanonicalTag canonicalChild childOK testTag labelScanPR before Less openBadRow earlierAccept openGoodWord

def Good (k w : Q B) := earlier openBadRow (widthM w) (pairN w k)=Z

theorem goodEval {n : Nat} (w k : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (openGoodWord w k) xs=O ↔ Good (Aperture.PRA.eval k xs) (Aperture.PRA.eval w xs) := by
  unfold openGoodWord Good earlier
  rw [eqBitModel,twoE,widthEval,pairE,Equations.zero]

theorem goodRow {k w i : Q B} (h : Good k w) (hi : i<widthM w) : at2 openLocalOK i (pairN w k)=O := by
  have bad := earlierSound openBadRow (widthM w) (pairN w k) h i ((praLtBridge _ _).mpr hi)
  by_cases e:at2 openLocalOK i (pairN w k)=O
  · exact e
  exfalso
  apply bad
  unfold openBadRow at2
  rw [eqIfModel,constantModel]
  exact ite_eq_right e

#print axioms goodRow
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

set_option autoImplicit false
set_option maxHeartbeats 60000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section
variable {B : Base}
attribute [local irreducible] openLocalOK openCanonicalTag canonicalChild childOK testTag labelScanPR before Less openBadRow earlierAccept openGoodWord openValidReceipt

def ReceiptData (k r q a : Q B) : Prop :=
  let w := Aperture.PRA.F r
  let i := Aperture.PRA.G r
  i<widthM w ∧ Good k w ∧ qM (rowM i w)=q ∧ aM (rowM i w)=a

theorem validReceiptModel (k r q a : Q B) :
    at2 openValidReceipt r (pairN q (pairN k a))=O ↔ ReceiptData k r q a := by
  unfold openValidReceipt ReceiptData receiptWord receiptIndex receiptRow at2
  rw [allCons,allCons,allCons,allCons]
  rw [ltBitEval,goodEval,eqBitModel,eqBitModel]
  simp only [allNil,and_true,receiptWord,receiptIndex,rq,ra,fldEval,rowEval,widthEval,oneE,fE,gE,proj0Eval,proj1Eval]
  change
    Aperture.PRA.G r<widthM (Aperture.PRA.F r) ∧ Good (Aperture.PRA.F (Aperture.PRA.G (pairN q (pairN k a)))) (Aperture.PRA.F r) ∧
      fldM (rowM (Aperture.PRA.G r) (Aperture.PRA.F r)) 0=Aperture.PRA.F (pairN q (pairN k a)) ∧
      fldM (rowM (Aperture.PRA.G r) (Aperture.PRA.F r)) 1=Aperture.PRA.G (Aperture.PRA.G (pairN q (pairN k a))) ↔ _
  rw [fstPair,sndPair,fstPair,sndPair]
  rfl

#print axioms validReceiptModel
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal


