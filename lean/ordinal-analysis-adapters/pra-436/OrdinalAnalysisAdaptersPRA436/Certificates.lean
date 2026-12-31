import PRALogic.CertificateBuilder
import PRALogic.Completeness
import OrdinalAnalysis.Adapters

/-! Actual finite certificates and supplied-model soundness for the
original free-variable quantifier-free PRA proof calculus. The checker
has an executable canonical all-number decoder and raw checker, not yet a PR ABI program certificate. -/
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

/-- Executable canonical codecs on the original certificates. Invalid
numeric inputs are rejected, not silently interpreted as valid proofs. -/
def formulaCodec : Capability.Realization.FormulaCodec calculus where
  encode := Fm.code
  decode := fmRead
  decodeEncode := fmRead_exact
  canonical := fun _ _ h => fmRead_canonical h

def judgmentCodec : Capability.Realization.JudgmentCodec calculus where
  encode := JudgCode
  decode := judgmentRead
  decodeEncode := judgmentRead_exact
  canonical := fun _ _ h => judgmentRead_canonical h

def proofCodec : Capability.Realization.ProofCodec calculus where
  encode := Proof.code
  decode := proofRead
  decodeEncode := proofRead_exact
  canonical := fun _ _ h => proofRead_canonical h

/-- All-number checker theorem for exactly the same typed calculus and
codecs. A separate realization proof is needed for a literal PR ABI. -/
theorem rawCheckerExact (n : Nat) : rawCheck n=true ↔ ∃ p j,
    Aperture.Batch.decodeFast n=(p,j) ∧ Calculus.RawAccepted calculus proofCodec judgmentCodec p j := by
  rw [rawCheck_exact]
  constructor
  · rintro ⟨p,j,h,ha⟩
    refine ⟨p.code,JudgCode j,?_,p,j,proofRead_exact p,judgmentRead_exact j,ha⟩
    rw [←h,Aperture.Batch.decodeFast_eq,Aperture.Batch.decoded]
  · rintro ⟨pc,jc,hdec,p,j,hp,hj,ha⟩
    have hp' := proofRead_canonical hp
    have hj' := judgmentRead_canonical hj
    refine ⟨p,j,?_,ha⟩
    rw [hp',hj']
    have h := Aperture.Batch.decodeFast_inverse n
    rw [hdec] at h
    exact h

def profile : Profile ⟨"PRA", "actual finite quantifier-free certificates", none⟩ Calculus := ⟨calculus⟩
instance providesExact : Provides profile Capability.Derivation.CheckerExact := provide _ _ checkerExact

def reflexiveCertificate (t : Tm) : Proof := .node (.refl [] t) Fin.elim0
example : check (reflexiveCertificate Tm.zero) ⟨[],.eq Tm.zero Tm.zero⟩ = true := by decide
example : check (reflexiveCertificate Tm.zero) ⟨[],.bot⟩ = false := by decide

/-- No choice or proof search: a caller's actual checked finite derivation
is returned through the common literal object-proof interface. -/
def checkedLiteral {j : Judgment} (d : Checked j) : Capability.Derivation.LiteralProof calculus j :=
  ⟨d.proof,d.check_true⟩

example : Capability.Derivation.LiteralProof calculus ⟨[],.imp .bot .bot⟩ :=
  checkedLiteral (Checked.identity [] .bot)

#print axioms checkedLiteral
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
#print axioms rawCheckerExact
end OrdinalAnalysisAdaptersPRA436.Certificates
