import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetCountRefinementModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetClassSource
import PRAL2Bridge.PRProjectedValues
import L2Logic.PRGraphAddition

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem args3Push {A:Type}(a b c:A):args3 a b c=push a (push b (push c Fin.elim0)):=by
  funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i

theorem projectedClassModel {n:Nat}{M:Type}[Ops M][Model M](xs:Fin n→M)(a p k e j:Fin n):
    (projected classProgram (args5 a p k e j)).value xs=O↔ClassCore (xs j) (xs k) (xs p) (xs e) (xs a):=by
  rw [projected5Value,args5Push];exact classProgramIff _ _ _ _ _

theorem projectedValue2Model {n:Nat}{M:Type}[Ops M][Model M](p:PR 2)(xs:Fin n→M)(a b o:Fin n):
    (projectedValueCheck p (v2 a b) o).value xs=O↔at2 p (xs a) (xs b)=xs o:=by
  rw [projectedValueCheckIff,mapArgs2,args2Push];rfl

theorem projectedValue3Model {n:Nat}{M:Type}[Ops M][Model M](p:PR 3)(xs:Fin n→M)(a b c o:Fin n):
    (projectedValueCheck p (args3 a b c) o).value xs=O↔at3 p (xs a) (xs b) (xs c)=xs o:=by
  rw [projectedValueCheckIff,mapArgs3,args3Push];rfl

theorem projectedValue2Read {n:Nat}(p:PR 2)(ts:Fin n→Term)(a b o:Fin n):
    D T Γ ((projectedValueCheck p (v2 a b) o).formula ts)↔D T Γ (graph p (v2 (ts a) (ts b)) (ts o)):=by
  rw [projectedValueCheckRead,mapArgs2]

theorem projectedValue3Read {n:Nat}(p:PR 3)(ts:Fin n→Term)(a b c o:Fin n):
    D T Γ ((projectedValueCheck p (args3 a b c) o).formula ts)↔D T Γ (graph p (args3 (ts a) (ts b) (ts c)) (ts o)):=by
  rw [projectedValueCheckRead,mapArgs3]

def nonzeroTest : PR 1:=chooseZero (.proj 0) .zero (constant 1)
theorem nonzeroTestIff {M:Type}[Ops M][Model M](a:M):at1 nonzeroTest a=O↔a≠Z:=by
  unfold nonzeroTest at1
  rw [chooseE,Equations.proj,Equations.zero,constE]
  change cond a Z O=O↔_
  classical
  by_cases z:a=Z
  · rw [z,condZ];simp [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [condNZ z];simp [z]

theorem projectedNonzeroModel {n:Nat}{M:Type}[Ops M][Model M](xs:Fin n→M)(a:Fin n):
    (projected nonzeroTest (fun _=>a)).value xs=O↔xs a≠Z:=by
  have inp:(fun _ : Fin 1=>xs a)=push (xs a) Fin.elim0:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  unfold ProjectedCheck.value projected;rw [inp];exact nonzeroTestIff _

def liveFalseProgram : PR 2:=chooseZero (two dropProgram (.proj 0) (.proj 1)) (constant 1) .zero
theorem liveFalseIff {M:Type}[Ops M][Model M](k a:M):at2 liveFalseProgram k a=O↔drop k a=Z:=by
  unfold liveFalseProgram at2
  rw [chooseE,twoE,Equations.proj,Equations.proj,constE,Equations.zero]
  change cond (drop k a) O Z=O↔_
  classical
  by_cases z:drop k a=Z
  · rw [z,condZ];simp
  · rw [condNZ z];simp [z,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

#print axioms projectedClassModel
#print axioms projectedValue3Model
#print axioms projectedNonzeroModel
#print axioms liveFalseIff
end OrdinalProperties.Goodstein.Coded
