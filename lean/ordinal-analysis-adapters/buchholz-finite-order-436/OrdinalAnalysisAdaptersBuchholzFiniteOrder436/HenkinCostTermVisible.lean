import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostApplications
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

theorem node1Seen (t : Nat) {x : Y→Q B} (tx : Term a x) :
    Term a (fun y=>nodeM t [x y]) := by
  have p : Term a (fun y=>Aperture.PRA.at1 (mkPR t [.proj 0]) (x y)):=Term.one _ tx
  have e (x : Q B) : Aperture.PRA.at1 (mkPR t [.proj 0]) x=nodeM t [x] := by
    unfold Aperture.PRA.at1
    rw [mkPRE]
    simp only [List.map_cons,List.map_nil,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  simpa only [e] using p

theorem node2Seen (t : Nat) {x z : Y→Q B} (tx : Term a x) (tz : Term a z) :
    Term a (fun y=>nodeM t [x y,z y]) := by
  have p : Term a (fun y=>Aperture.PRA.at2 (mkPR t [.proj 0,.proj 1]) (x y) (z y)):=Term.two _ tx tz
  have e (x z : Q B) : Aperture.PRA.at2 (mkPR t [.proj 0,.proj 1]) x z=nodeM t [x,z] := by
    unfold Aperture.PRA.at2
    rw [mkPRE]
    simp only [List.map_cons,List.map_nil,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  simpa only [e] using p

theorem node3Seen (t : Nat) {x y z : Y→Q B} (tx : Term a x) (ty : Term a y) (tz : Term a z) :
    Term a (fun w=>nodeM t [x w,y w,z w]) := by
  have p : Term a (fun w=>Aperture.PRA.at3 (mkPR t [.proj 0,.proj 1,.proj 2]) (x w) (y w) (z w)):=by
    unfold Aperture.PRA.at3
    apply Term.application
    intro i
    cases i using Fin.cases with
    | zero=>exact tx
    | succ i=>cases i using Fin.cases with
      | zero=>exact ty
      | succ i=>cases i using Fin.cases with
        | zero=>exact tz
        | succ i=>exact Fin.elim0 i
  have e (x y z : Q B) : Aperture.PRA.at3 (mkPR t [.proj 0,.proj 1,.proj 2]) x y z=nodeM t [x,y,z] := by
    unfold Aperture.PRA.at3
    rw [mkPRE]
    simp only [List.map_cons,List.map_nil,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  simpa only [e] using p

theorem verifySeen {r d v : Y→Q B} (tr : Term a r) (td : Term a d) (tv : Term a v) :
    Form B.table a (fun y=>verifyM (r y) (d y)=Aperture.PRA.S (v y)) :=
  same (Term.two verifyPR tr td) (Term.one PR.succ tv)

#print axioms node3Seen
#print axioms verifySeen
end
end FiniteOrderAnalysis.HenkinCostAccessibility
