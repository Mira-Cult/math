import OrdinalAnalysisAdaptersPA436.EpsilonZero
import PAAnalysis.ProofTheory.Bounding
import OrdinalAnalysis.Capability.Strength

/-! The existing PA cut-elimination and witness-bounding theorems,
instantiated as actual neutral capability witnesses. These are
existential mathematical proof transformations, not a PR proof printer. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPA436
open OrdinalAnalysis BeeperPA.Spec BeeperPA.Spec.PA
open BeeperPA.Ordinal BeeperPA.Ordinal.E0 BeeperPA.CutElim

def cutFreeResult (p : Form) (data : E0 × Nat) : Prop :=
  2 ≤ data.2 ∧ ∀ {k : Nat}, data.2 ≤ k → ∀ env : Env,
    (∀ v : Nat, env v ≤ k) → InfProof data.1 0 k [translate env p]

theorem paCutFreeExistence :
    Capability.Derivation.ProofExistence Form (E0 × Nat) Derives cutFreeResult := by
  constructor
  intro p h
  obtain ⟨a,k,hk,hout⟩ := pa_to_cutFree h
  exact ⟨(a,k),hk,hout⟩

def piTwoAdmission (body : Form) : Prop :=
  Sigma1Form body ∧ (∀ v ∈ body.freeVars, v = 0 ∨ v = 1) ∧
    Derives (.all 0 (.ex 1 body))

def witnessMeaning (body : Form) (n t : Nat) : Prop :=
  ∀ env : Env, env 0 = n → env 1 = t → body.holds env

def growthBound (a : E0) (n t : Nat) : Prop := t ≤ F a (max n 1)

theorem paWitnessBound :
    Capability.Strength.WitnessBound piTwoAdmission witnessMeaning growthBound := by
  constructor
  intro body h
  exact pa_derives_pi02_bounded h.1 h.2.1 h.2.2

#print axioms paCutFreeExistence
#print axioms paWitnessBound
end OrdinalAnalysisAdaptersPA436
