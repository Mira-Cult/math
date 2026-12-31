import PRALogic.CertificateCoding
import PRALogic.Completeness
import OrdinalAnalysis.Adapters

/-! Actual finite certificates and supplied-model soundness for the
original free-variable quantifier-free PRA proof calculus. The checker
is an executable typed certificate checker, not yet a raw-number PR ABI. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPRA436.Certificates
open OrdinalAnalysis OrdinalAnalysis.Adapters
open Aperture.PRA Aperture.PRA.Object
open Aperture.PRA.Object.Certificates

def calculus : Calculus where
  name := "Free-variable quantifier-free PRA"
  Formula := Fm
  Judgment := Judgment
  Proof := Proof
  closed p := ⟨[],p⟩
  checks := check
  accepts := Accepted

theorem checkerAccepts : Capability.Derivation.CheckerAccepts calculus :=
  fun c j h => (check_exact c j).mp h

theorem checkerRecognizes : Capability.Derivation.CheckerRecognizes calculus :=
  fun c j h => (check_exact c j).mpr h

theorem checkerExact : Capability.Derivation.CheckerExact calculus :=
  ⟨checkerAccepts,checkerRecognizes⟩

theorem derivationSound : Capability.Derivation.DerivationSound calculus Judgment.derivable :=
  fun _ _ h => Accepted.sound h

theorem materializationSound : Capability.Derivation.MaterializationSound calculus Judgment.derivable := derivationSound

theorem hostCompleteness : Capability.Derivation.HostCompleteness calculus Judgment.derivable :=
  fun _ h => Aperture.PRA.Object.Certificates.complete h

theorem materializationComplete : Capability.Derivation.MaterializationComplete calculus Judgment.derivable := hostCompleteness

theorem checkerHostSound : Capability.Derivation.CheckerHostSound calculus Judgment.derivable :=
  Capability.Derivation.checkerSound_of_exact checkerAccepts derivationSound

theorem literalProofExists (j : Judgment) (h : j.derivable) :
    Capability.Derivation.LiteralProofExists calculus j :=
  Capability.Derivation.host_exists_literalProof checkerRecognizes hostCompleteness j h

noncomputable def hostReification : Capability.Derivation.HostReification calculus Judgment.derivable :=
  Capability.Derivation.HostReification.ofCompleteness hostCompleteness

/-- Soundness in an arbitrary actual PRA model, not merely ℕ. -/
def semantics (M : Type) [Ops M] : CalculusSemantics calculus where
  Model := Nat → M
  formula ν p := p.holds ν
  judgment ν j := Assume ν j.context → j.conclusion.holds ν

theorem closedFormulaMeaning (M : Type) [Ops M] :
    Capability.Derivation.ClosedFormulaMeaning calculus (semantics M) (fun _ => True) := by
  intro ν p _
  constructor
  · intro h _; exact h
  · intro h; exact h (fun _ e => False.elim (List.not_mem_nil e))

theorem semanticSoundness (M : Type) [Ops M] [Model M] :
    Capability.Derivation.SemanticSoundness calculus (semantics M) (fun _ => True) :=
  fun _ _ h ν _ a => Aperture.PRA.Object.sound (Accepted.sound h) (fun _ q => False.elim q) ν a

theorem fixedModelSoundness (M : Type) [Ops M] [Model M] (ν : Nat → M) :
    Capability.Derivation.FixedModelSoundness calculus (semantics M) ν :=
  fun _ _ h => semanticSoundness M _ _ h ν trivial

/-- Full soundness and completeness for model-theoretic consequence in the
original calculus, using its checked Henkin/term-model theorem. -/
def consequence (j : Judgment) : Prop := Consequence plain j.context j.conclusion

theorem consequenceSound : Capability.Derivation.DerivationSound calculus consequence :=
  fun _ _ h => characterization.mp (Accepted.sound h)

theorem consequenceComplete : Capability.Derivation.HostCompleteness calculus consequence :=
  fun _ h => Aperture.PRA.Object.Certificates.complete (Aperture.PRA.Object.complete h)

/-- An executable injective serializer and its canonical host inverse.
The inverse uses choice; no recursive decoder is inferred from it. -/
noncomputable def hostEncoding {A : Type} (encoder : A → Nat)
    (inj : ∀ {a b}, encoder a = encoder b → a = b) : CodeEncoding A where
  encode := encoder
  decode n := by
    classical
    exact if h : ∃ a : A, encoder a = n then some (Classical.choose h) else none
  decodeEncode a := by
    split
    next h => exact congrArg some (inj (Classical.choose_spec h))
    next h => exact False.elim (h ⟨a,rfl⟩)
  canonical n a h := by
    split at h
    next e => exact (Option.some.inj h) ▸ Classical.choose_spec e
    next e => contradiction

noncomputable def formulaCodec : Capability.Realization.FormulaCodec calculus := hostEncoding Fm.code Fm.codeInj
noncomputable def judgmentCodec : Capability.Realization.JudgmentCodec calculus := hostEncoding JudgCode judgCode_injective
noncomputable def proofCodec : Capability.Realization.ProofCodec calculus := hostEncoding Proof.code Proof.codeInj

def profile : Profile ⟨"PRA", "actual finite quantifier-free certificates", none⟩ Calculus := ⟨calculus⟩
instance providesExact : Provides profile Capability.Derivation.CheckerExact := provide _ _ checkerExact

def reflexiveCertificate (t : Tm) : Proof := .node (.refl [] t) Fin.elim0
example : check (reflexiveCertificate Tm.zero) ⟨[],.eq Tm.zero Tm.zero⟩ = true := by decide
example : check (reflexiveCertificate Tm.zero) ⟨[],.bot⟩ = false := by decide

#print axioms checkerExact
#print axioms materializationSound
#print axioms materializationComplete
#print axioms checkerHostSound
#print axioms literalProofExists
#print axioms hostReification
#print axioms closedFormulaMeaning
#print axioms semanticSoundness
#print axioms fixedModelSoundness
#print axioms consequenceSound
#print axioms consequenceComplete
#print axioms formulaCodec
#print axioms judgmentCodec
#print axioms proofCodec
end OrdinalAnalysisAdaptersPRA436.Certificates
