import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostGradeBlock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostFiniteRosterAt
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open Aperture.PRA.Packed
open Aperture.PRA (Z O at1 at3)
noncomputable section
variable {B : Base}

theorem costRosterWFAt (g : Nat) (bound : g+2≤B.level) {R : Q B→Q B→Prop} (rv : BinaryVisible B R) (wf : NoBad B R)
    (lin : RelativeCompare.LinearBase R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) (cs : List FiniteTrace.OperatorCertificate.Cert)
    (accepted : ∀ c∈cs,FiniteTrace.LazyFlat.AcceptedAt g c) :
    NoBad B (fun y x=>at3 (costRosterPR r (cs.map certSourceCode)) p y x=O) := by
  induction cs with
  | nil=>
    rintro ⟨A,⟨x,hx⟩,step⟩
    obtain ⟨_,_,h⟩:=step x hx
    change at3 (.zero : PR 3) p _ _=O at h
    rw [at3,Aperture.PRA.Equations.zero] at h
    exact Aperture.PRA.Equations.nz _ h.symm
  | cons c t ih=>
    obtain ⟨a,hc⟩:=accepted c List.mem_cons_self
    exact costSumWF _ _ p (gradeLiteralBlock g bound c hc rv wf lin r p hb)
      (ih (fun c h=>accepted c (List.mem_cons_of_mem _ h)))

theorem costCutWFAt (g : Nat) (bound : g+2≤B.level) {R : Q B→Q B→Prop} (rv : BinaryVisible B R) (wf : NoBad B R)
    (lin : RelativeCompare.LinearBase R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) (cs : List FiniteTrace.OperatorCertificate.Cert)
    (accepted : ∀ c∈cs,FiniteTrace.LazyFlat.AcceptedAt g c) :
    NoBad B (fun y x=>at3 (costCutPR r (cs.map certSourceCode)) p y x=O) :=
  costSumWF _ _ p (costNaturalWF p) (costRosterWFAt g bound rv wf lin r p hb cs accepted)


#print axioms costCutWFAt
end
end FiniteOrderAnalysis.HenkinCostAccessibility
