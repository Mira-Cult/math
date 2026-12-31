import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostTermVisible
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 512
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z)
noncomputable section
variable {B : Base} {Y : Type} {a : Y→Assign.Map}

theorem candidateSeen {P : Y→Nat} (hr : Rich a) (tP : Atom a .real P) :
    Form B.table a (fun y=>Candidate (Mem B (P y))) := by
  apply Form.conj
  · apply allQ
    let v:=Term.here B a
    exact Form.arr (memSeen tP.old v) (same v (Term.fixed (hr.next .nat) Z)).neg
  · apply allQ
    let h:=Term.here B a
    apply Form.arr
    · apply allQ
      let n:=Term.here B (ext .nat a)
      apply someQ
      let r:=Term.here B (ext .nat (ext .nat a))
      apply someQ
      let v:=Term.here B (ext .nat (ext .nat (ext .nat a)))
      exact Form.conj (verifySeen r.old (node2Seen 5 h.old.old.old n.old.old) v)
        (memSeen tP.old.old.old.old v)
    · exact memSeen tP.old (node1Seen 3 h)

/-- Visibility of an assigned predicate family, stable under any
per-sort extension/renaming of the current source variables. -/
def VisibleFamily (B : Base) {Y : Type} (a : Y→Assign.Map) (P : Y→Q B→Prop) :=
  ∀ {W : Type} {b : W→Assign.Map} {j : W→Y} {v : W→Q B},Lift a b j→Rich b→Term b v→
    Form B.table b (fun w=>P (j w) (v w))

theorem appliesSeen {P : Y→Q B→Prop} (hP : VisibleFamily B a P) {f x : Y→Q B}
    (hr : Rich a) (tf : Term a f) (tx : Term a x) :
    Form B.table a (fun y=>Applies (P y) (f y) (x y)) := by
  apply Form.conj
  · exact costGoodVisible hr (node2Seen 3 (node1Seen 0 tf) (node1Seen 0 tx))
  · apply someQ
    let r:=Term.here B a
    apply someQ
    let v:=Term.here B (ext .nat a)
    exact Form.conj (verifySeen r.old (node2Seen 3 tf.old.old tx.old.old) v)
      (hP (fun x => x.old.old) ((hr.next .nat).next .nat) v)

#print axioms candidateSeen
#print axioms appliesSeen
end
end FiniteOrderAnalysis.HenkinCostAccessibility
