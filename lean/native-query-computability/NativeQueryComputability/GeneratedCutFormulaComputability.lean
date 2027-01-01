import NativeQueryComputability.FormulaMachineExact

/-! Generic exact formula-code generation from a total recursive
serialization family. The numerical output is the literal formula,
not a semantically equivalent replacement. -/
namespace NativeQuery.FormulaMachine
open Aperture Aperture.Bridge Aperture.Batch Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Walk (form sequent)
open Aperture.Graded.PrimitiveDescent.Index (serial)
open NativeQuery.FormulaNumerics
open NativeCertificateSearch Z3Source Nat.Partrec.Code
variable {A : Type} [Primcodable A]

theorem formulaComputableOfSerial (p : A→PR 2)
    (h : Computable (fun a=>serial (p a))) :
    Computable (fun a=>form (Formula.formula (p a))) := by
  have he : Partrec (fun a=>eval (compile (serial (p a))) (env [1,2] 0)) :=
    eval_part.comp ((compilePR.to_comp).comp h) (Computable.const _)
  exact he.of_eq_tot fun a=>by rw [compileExact]; exact Part.mem_some _

theorem goalComputableOfSerial (k : A→Nat) (p : A→PR 2)
    (hk : Computable k) (hp : Computable (fun a=>serial (p a))) :
    Computable (fun a=>encode (k a) (sequent ⟨[],[WO (Formula.formula (p a))]⟩)) := by
  have H := GoalEnvelope.goalCodePR.to_comp.comp hk (formulaComputableOfSerial p hp)
  exact H.of_eq fun a=>GoalEnvelope.goalCodeExact _ _

theorem goalSequentComputableOfSerial (k : A→Nat) (p : A→PR 2)
    (hk : Computable k) (hp : Computable (fun a=>serial (p a))) :
    Computable (fun a=>(k a,sequent ⟨[],[WO (Formula.formula (p a))]⟩)) := by
  have H := secondPrim.to_comp.comp (goalComputableOfSerial k p hk hp)
  exact (hk.pair H).of_eq fun a=>by rw [Aperture.Batch.decoded]

#print axioms goalSequentComputableOfSerial
end NativeQuery.FormulaMachine
