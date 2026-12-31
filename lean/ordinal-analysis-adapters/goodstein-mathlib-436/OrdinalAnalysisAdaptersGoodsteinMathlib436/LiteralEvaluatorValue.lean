import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralCertifiedBox
import ArithmeticCoding.PairingOrder

/-! The finite-box readout is a literal primitive-recursive program,
not a second universal proof search. The evaluation certificate gives
one sufficient evaluator stage at each accepted raw pair. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable OrdinalProperties.CertifiedDiagonal

def evaluatorValue (e x k:Nat) : Nat := (evaln k (ofNat Code e) x).getD 0

theorem literalValue : ∃ v:PR 3,∀ e x k,v.eval (v3 e x k)=evaluatorValue e x k := by
  let g := fun v : List.Vector Nat 3 => evaluatorValue (v.get 0) (v.get 1) (v.get 2)
  have v0 : Primrec (fun v : List.Vector Nat 3 => v.get 0) := Primrec.vector_get.comp Primrec.id (Primrec.const (0:Fin 3))
  have v1' : Primrec (fun v : List.Vector Nat 3 => v.get 1) := Primrec.vector_get.comp Primrec.id (Primrec.const (1:Fin 3))
  have v2' : Primrec (fun v : List.Vector Nat 3 => v.get 2) := Primrec.vector_get.comp Primrec.id (Primrec.const (2:Fin 3))
  have ev := primrec_evaln.comp ((v2'.pair ((Primrec.ofNat Code).comp v0)).pair v1')
  have h : Primrec g := Primrec.option_getD.comp ev (Primrec.const 0)
  obtain ⟨d,hd⟩ := Aperture.ComputabilityBridge.literalPR (Nat.Primrec'.prim_iff.mpr h)
  exact ⟨d,fun e x k=>by rw [hd];rfl⟩


#print axioms literalValue
end OrdinalProperties.Goodstein.Coded
