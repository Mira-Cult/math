import BuchholzOrdinals.ProofTheory.Bounding
import OrdinalAnalysisAdaptersBuchholzProof436.CutElimination
import OrdinalAnalysis.Capability.Strength
import OrdinalAnalysis.Capability.Derivation
import OrdinalAnalysis.Capability.Notation
import OrdinalAnalysis.Adapters

/-! Actual proof-theoretic results for the existing second-order calculus
Π¹₁-CA + bar induction, using the proved textbook Buchholz rule license.
The target is the original infinitary calculus, not a proof-listing
construction and not the separate conventional legal-word notation.
These are mathematical proof-existence and witness-bound results; no
primitive-recursive printer or full ordinal calibration is asserted. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersBuchholzProof436
open OrdinalAnalysis
open PALogic.Spec
open L2Logic BuchholzOrdinals BuchholzOrdinals.ProofTheory
open BuchholzOrdinals.Ordinal
open scoped BuchholzOrdinals.TextbookBuchholz

structure TowerBound where
  rank : Nat
  height : Nat
  parameter : Nat

def embedResult (p : L2.Form) (c : TowerBound) : Prop :=
  1 ≤ c.height ∧ 4 ≤ c.parameter ∧
  ∀ (env0 : PA.Env) (env1 : CodeSetEnv),
    InfProof c.rank (towerOmega c.height) c.parameter
      (translateL2 env0 env1 p :: EnvGuards p env0 env1)

theorem embedProofExistence :
    Capability.Derivation.ProofExistence L2.Form TowerBound Pi11CABI.Derives embedResult := by
  constructor
  intro p hp
  obtain ⟨r,m,k,hm,hk,h⟩ := embed_derives ordRules hp
  exact ⟨⟨r,m,k⟩,hm,hk,h⟩

def cutFreeResult (p : L2.Form) (c : TowerBound) : Prop :=
  c.rank=0 ∧ embedResult p c

theorem cutFreeProofExistence :
    Capability.Derivation.ProofExistence L2.Form TowerBound Pi11CABI.Derives cutFreeResult := by
  constructor
  intro p hp
  obtain ⟨r,m,k,hm,hk,h⟩ := embed_derives ordRules hp
  refine ⟨⟨0,m+r,k⟩,rfl, Nat.le_trans hm (Nat.le_add_right m r),hk,?_⟩
  intro env0 env1
  have h' := cut_elim ordRules r (by omega : 2≤k) (h env0 env1)
  rwa [iterDOm_towerOmega] at h'

def piTwoAdmission (q : PA.Form) : Prop :=
  IsBoundedBody 1 q ∧ Pi11CABI.Derives (L2.ofPA (.all 0 (.ex 1 q)))

def witnessMeaning (q : PA.Form) (n t : Nat) : Prop :=
  q.holds (PA.Env.update (PA.Env.update (fun _ => 0) 0 n) 1 t)

def growthBound (p : Nat × Nat) (n t : Nat) : Prop :=
  2*t+2 < R (cTower p.1) (max p.2 (2*n+2))

theorem pi11CABI_witnessBound :
    Capability.Strength.WitnessBound piTwoAdmission witnessMeaning growthBound := by
  constructor
  intro q h
  obtain ⟨r,k,hr⟩ := pi11_cabi_extract_pi02 ordRules h.1 h.2
  exact ⟨(r,k),hr⟩


def embeddingProfile : Adapters.Profile textbookKey (Adapters.CompilationTarget L2.Form (fun _ => TowerBound)) :=
  ⟨⟨Pi11CABI.Derives,embedResult⟩⟩
instance providesEmbedding :
    Adapters.Provides embeddingProfile
      (fun T => Capability.Derivation.ProofExistence L2.Form TowerBound T.admitted T.valid) :=
  Adapters.provide _ _ embedProofExistence

def cutFreeProfile : Adapters.Profile textbookKey (Adapters.CompilationTarget L2.Form (fun _ => TowerBound)) :=
  ⟨⟨Pi11CABI.Derives,cutFreeResult⟩⟩
instance providesCutFree :
    Adapters.Provides cutFreeProfile
      (fun T => Capability.Derivation.ProofExistence L2.Form TowerBound T.admitted T.valid) :=
  Adapters.provide _ _ cutFreeProofExistence

#print axioms embedProofExistence
#print axioms cutFreeProofExistence
#print axioms pi11CABI_witnessBound
end OrdinalAnalysisAdaptersBuchholzProof436
