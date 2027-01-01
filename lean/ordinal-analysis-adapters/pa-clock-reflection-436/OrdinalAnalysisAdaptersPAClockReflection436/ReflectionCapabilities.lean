import OrdinalAnalysisAdaptersPRA436.QuantifiedCertificates
import OrdinalAnalysis.ReflectionGrowth
import OrdinalAnalysisAdaptersPAClockReflection436.ReflectionMeaning
import OrdinalAnalysisAdaptersPAClockReflection436.ClockReflectionReverse

/-! The two reflection capabilities for the actual numerical PA source and
the original diagonal stack. The reflection fragment is the independently
specified canonical Σ₁ syntax with the original free-variable guard.
Truth is ordinary formula satisfaction, rather than existence of a proof. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis.PAReflection.Capabilities
open OrdinalAnalysis
open Aperture.PRA Aperture.PRA.Quantified
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax
open BeeperPA.CutElim
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt (syntaxPR test3 syntaxReceiptExact truthReceiptExact)
open Aperture.PRA.LiteralDiagonal (remainingPR)
open OrdinalAnalysisAdaptersPRA436.QuantifiedCertificates

def provable (f : Nat) : Prop := ∃ c, test checkedPR c (unary sentencePR f) = 1

def fragment (f : Nat) : Prop :=
  (∃ q : Form, encodeFormula q = f ∧ Sigma1Form q) ∧
    unary freeOnlyPR (decode f).2 = 1

def trueInstances (f : Nat) : Prop := ∀ n, ∃ w, ∃ q : Form,
  encodeFormula q = f ∧ Sigma1Form q ∧
    q.holds (termEnv (unpack (pack [n,w])))

def clockTotal : Prop := ∀ n : Nat, ∃ t : Nat, test remainingPR n t = 0

abbrev baseTruth := truth (fun _ : Nat => 0)

theorem clockMeaning : Capability.Justification.FormulaMeaning baseTruth clockFormula clockTotal :=
  ⟨clockModel (fun _ : Nat => 0)⟩

theorem reflectionAtZero : baseTruth literalReflection ↔ quantifiedTruth literalReflection := by
  constructor
  · intro h ν
    apply (reflectionModel _ ν).mpr
    exact (reflectionModel _ (fun _ : Nat => 0)).mp h
  · intro h
    exact h _

theorem reflectionMeaning : Capability.Justification.FormulaMeaning baseTruth literalReflection
    (UniformReflection provable fragment trueInstances) := by
  constructor
  rw [reflectionAtZero, literalReflection, reflectionNumeric]
  constructor
  · intro h f hf hp n
    obtain ⟨c,hc⟩ := hp
    obtain ⟨s,hs⟩ := (syntaxReceiptExact f 0).mpr hf.1
    obtain ⟨w,r,hr⟩ := h f c s hs hf.2 hc n
    exact ⟨w,(truthReceiptExact f (pack [n,w])).mp ⟨r,hr⟩⟩
  · intro h f c s hs hf hc n
    obtain ⟨w,hw⟩ := h f ⟨(syntaxReceiptExact f 0).mp ⟨s,hs⟩,hf⟩ ⟨c,hc⟩ n
    obtain ⟨r,hr⟩ := (truthReceiptExact f (pack [n,w])).mpr hw
    exact ⟨w,r,hr⟩

/-- Supply the actual forward derivation, not the clock's totality or
the reflection assertion as an assumption. -/
noncomputable def objectReflectionOfForward
    (forward : Derives [] (.imp clockFormula literalReflection)) :
    Capability.Justification.ObjectReflectionCalibration base provable fragment trueInstances clockTotal
      baseTruth clockFormula literalReflection where
  clockMeaning := clockMeaning
  reflectionMeaning := reflectionMeaning
  forward := baseProof forward
  backward := baseProof Source.reverseReduction

theorem reflectionOfForward (forward : Derives [] (.imp clockFormula literalReflection)) :
    Capability.Strength.ReflectionCalibration provable fragment trueInstances clockTotal :=
  (objectReflectionOfForward forward).toHost (baseSoundness (fun _ : Nat => 0))

#print axioms clockMeaning
#print axioms reflectionMeaning
#print axioms reflectionOfForward
#print axioms objectReflectionOfForward
end OrdinalAnalysis.PAReflection.Capabilities
