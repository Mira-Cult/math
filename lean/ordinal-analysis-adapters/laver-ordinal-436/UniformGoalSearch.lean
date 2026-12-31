import FormulaMachineExact
import ConcreteSearchMachine

/-! Uniform exact goal encoder and least-proof search for any
primitive-recursively serialized numerical program family. -/
namespace NativeQuery.UniformGoalSearch
open Aperture Aperture.Bridge Aperture.Batch Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Walk (form sequent)
open Aperture.Graded.PrimitiveDescent.Index (serial)
open NativeQuery.FormulaMachine NativeQuery.FormulaNumerics
open NativeQuery.RecursiveCertificateSearch
open NativeCertificateSearch
open Z3Source OrdinalAnalysis
open Nat.Partrec.Code
noncomputable section

variable {A : Type} [Primcodable A]

def formulaOutput (p : PR 2) : Nat := form (Formula.formula p)

theorem formulaFamilyComputable (p : A→PR 2) (h : SyntaxPR p) :
    Computable (fun a=>formulaOutput (p a)) := by
  have he : Partrec (fun a=>eval (compile (serial (p a))) (env [1,2] 0)) :=
    eval_part.comp ((compilePR.comp h).to_comp) (Computable.const _)
  exact he.of_eq_tot fun a=>by rw [compileExact]; exact Part.mem_some _

def goalOutput (k : Nat) (p : PR 2) : Nat := GoalEnvelope.goalCode k (formulaOutput p)

theorem goalOutputExact (k : Nat) (p : PR 2) :
    goalOutput k p=encode k (sequent ⟨[],[WO (Formula.formula p)]⟩) :=
  GoalEnvelope.goalCodeExact _ _

theorem goalFamilyComputable (k : A→Nat) (p : A→PR 2) (hk : Computable k) (hp : SyntaxPR p) :
    Computable (fun a=>goalOutput (k a) (p a)) :=
  GoalEnvelope.goalCodePR.to_comp.comp hk (formulaFamilyComputable p hp)

def searchOutput (k : A→Nat) (p : A→PR 2) (a : A) : Part Nat :=
  searchPartial (goalOutput (k a) (p a))

theorem searchOutputPartrec (k : A→Nat) (p : A→PR 2) (hk : Computable k) (hp : SyntaxPR p) :
    Partrec (searchOutput k p) :=
  searchPartrec.comp (goalFamilyComputable k p hk hp)

variable (k : A→Nat) (p : A→PR 2)
variable (cert : ∀ a, ∃ f : Pf, infer (Ctx.empty (k a)) f=some ⟨[],[WO (Formula.formula (p a))]⟩)

include cert
omit [Primcodable A] in
theorem searchOutputDom (a : A) : (searchOutput k p a).Dom := by
  obtain ⟨j,hj⟩ := leastComplete (k a) (p a) (cert a)
  apply Part.dom_iff_mem.mpr
  exact ⟨j,by simpa only [searchOutput,goalOutputExact] using hj⟩

def proofIndex (a : A) : Nat := (searchOutput k p a).get (searchOutputDom k p cert a)

theorem proofIndexComputable (hk : Computable k) (hp : SyntaxPR p) :
    Computable (proofIndex k p cert) :=
  (searchOutputPartrec k p hk hp).of_eq_tot fun _a=>Part.get_mem _

omit [Primcodable A] in
theorem proofIndexExact (a : A) :
    (search (k a) (p a) (cert a)).proof=decodedProof (proofIndex k p cert a) := by
  apply exactSearchProof (cert a)
  have e := Part.get_mem (searchOutputDom k p cert a)
  simpa only [proofIndex,searchOutput,goalOutputExact] using e

#print axioms formulaFamilyComputable
#print axioms goalFamilyComputable
#print axioms proofIndexComputable
#print axioms proofIndexExact
end
end NativeQuery.UniformGoalSearch
