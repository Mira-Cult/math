import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphCompleteRec
/-! Full graph equivalence for the original PRRepresentation compiler
over arbitrary QF PRA models, with no supplied beta-trace premise. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PALogic.PRRepresentation.Model
open PALogic.Spec.PA PALogic.Spec.TraceEncoding
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "H" => General.Form.holds
local notation "V" => termValueM
local notation "E" => General.Env M

theorem compileCompleteM {n : Nat} (p : PR n) : RepresentsComplete (M:=M) p (compile p) := by
  induction p with
  | zero=>
    intro ts out env h
    rw [Equations.zero] at h
    exact h
  | succ=>
    intro ts out env h
    have e : (fun i=>V env (ts i))=push (V env (ts 0)) Fin.elim0 := by
      funext i;exact Fin.cases rfl (fun j=>j.elim0) i
    rw [e] at h
    exact h
  | proj i=>
    intro ts out env h
    rw [Equations.proj] at h
    exact h
  | comp f args ih jh=>exact compComplete ih jh
  | recN base step ih jh=>exact recComplete ih jh

theorem compileExactM {n : Nat} (p : PR n) (ts : Fin n→Term) (out : Term) (env : E) :
    H env (compile p ts out)↔Aperture.PRA.eval p (fun i=>V env (ts i))=V env out :=
  ⟨compileSoundM p ts out env,compileCompleteM p ts out env⟩

#print axioms compileCompleteM
#print axioms compileExactM
end PALogic.PRRepresentation.Model
