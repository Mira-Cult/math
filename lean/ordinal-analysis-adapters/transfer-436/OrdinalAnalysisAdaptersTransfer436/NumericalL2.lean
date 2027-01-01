import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses
import OrdinalAnalysisAdaptersTransfer436.NumericalBI
import OrdinalAnalysis.ScopedNumerical
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
import L2Logic.NumericalProofs

/-!
# Fixed numerical interfaces for the six two-sorted subsystems

Search terms · scoped proof production | universal arithmetic identities |
compressed Hilbert tree | numerical proof reification | RCA WKL ACA ATR Pi11

The tree encoder acts on the entire certificate syntax. The host rules
below have a smaller domain, the two universal identities specified by
L2Logic.NumericProofs.Request.goal. Both use the actual numerical codecs. The BI system adds a new checker
proved equivalent to the full Pi11CABI.Derives predicate.
-/
set_option autoImplicit false

open OrdinalAnalysis Capability.Realization Capability.Derivation
open L2Logic.ACA0 (Certificate)
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Graded.PrimitiveDescent.Index (serialFast)
open Aperture.Code (unary)

namespace L2Logic.NumericProofs
namespace Tree

def codec : CodeEncoding Certificate := ⟨write,read,read_write,canonical⟩

def encoder : Operational.FunctionRealization abi codec.encode id Certificate.encode where
  index := serialFast recode
  exact := ⟨check_fastSerial _, fun c =>
    (denote_fastSerial recode (write c)).trans (recode_exact c)⟩

end Tree

namespace Request

def codec : CodeEncoding Request := ⟨write,read,read_write,canonical⟩

abbrev publicCodec : CodeEncoding Certificate :=
  OrdinalAnalysisAdaptersACA0436.Certificates.proofCodec

theorem exact (m : Nat) :
    unary program m = publicCodec.withFailure.encode ((codec.decode m).map expand) := by
  cases e : codec.decode m with
  | none => exact malformed m e
  | some r =>
    rw [← codec.canonical _ _ e]
    exact onRequest r

def produce : RawFunctionRealization abi codec publicCodec.withFailure expand where
  index := serialFast program
  checked := check_fastSerial _
  exact m := (denote_fastSerial program m).trans (exact m)

end Request
end L2Logic.NumericProofs

namespace OrdinalAnalysisAdapters.NumericL2
open L2Logic.NumericProofs
open OrdinalAnalysisAdaptersAnalytical436
open OrdinalAnalysis.Scoped OrdinalAnalysis.Scoped.Numerical

/-- A fixed list of object theories. Every entry selects both the typed
calculus and the independent numerical checker for its rules. -/
inductive System where
  | rca | wkl | aca | atr0 | pi11ca | bi

namespace System

structure Data where
  target : Calculus
  raw : RawCertificates target
  trees : CodeEncoding target.Proof
  goal : Request → target.Judgment
  family : UniformProofFamily target.accepts goal

private def restricted (w : Bool) : Data :=
  ⟨OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.calculus w,
    ArithmeticWitnesses.Restricted.raw w, Tree.codec, Request.goal,
    ⟨Request.expand, Request.restricted w⟩⟩

private def analytical (T : Spec) : Data :=
  ⟨calculus T, ArithmeticWitnesses.Analytical.raw T, Tree.codec, Request.goal,
    ⟨Request.expand, Request.accepted T.extra⟩⟩

def data : System → Data
  | .rca => restricted false
  | .wkl => restricted true
  | .aca =>
    ⟨OrdinalAnalysisAdaptersACA0436.Certificates.calculus,
      ArithmeticWitnesses.Comprehension.raw, Tree.codec, Request.goal,
      ⟨Request.expand, Request.accepted _⟩⟩
  | .atr0 => analytical atr
  | .pi11ca => analytical pi11
  | .bi =>
    ⟨ArithmeticWitnesses.BarInduction.calculus, ArithmeticWitnesses.BarInduction.raw,
      Tree.codec, Request.goal,
      ⟨Request.expand, by intro r; cases r <;> exact ⟨⟨trivial,rfl⟩,rfl⟩⟩⟩

variable (s : System)

def key : Adapters.AdapterKey :=
  ⟨s.data.target.name, "Two-sorted Hilbert certificates by unary PR programs", none⟩

def trees := treePort s.data.target s.data.raw.proof abi s.data.trees
def requests := familyPort s.data.target s.data.raw.proof abi Request.codec
def derivations := familyPort s.data.target s.data.raw.proof abi
  (Numerical.input s.data.target s.data.goal Request.codec)
def reification := Numerical.reifier s.data.target s.data.family

instance providesEncoder : At s.trees s.key (Fixed s.trees (Encoding s.data.target)) :=
  Scoped.install _ _ _ (by cases s <;> exact Tree.encoder)

instance providesFamily : At s.requests s.key
    (Fixed s.requests (Family s.data.target s.data.family)) :=
  Scoped.install _ _ _ (by cases s <;> exact Request.produce)

def encoder : ProofEncoderRealization s.data.target s.data.raw.proof abi s.data.trees :=
  Scoped.read s.trees s.key (Encoding s.data.target)

def producer : NumericProofFamily s.data.family abi Request.codec s.data.raw.proof.withFailure :=
  Scoped.read s.requests s.key (Family s.data.target s.data.family)

instance providesReifier : At s.derivations s.key
    (Fixed s.derivations (Reification s.data.target s.reification)) :=
  Scoped.install _ _ _ (reifyFamily s.data.target s.data.family s.producer)

def reify : NumericReification s.data.target s.reification abi
    (Numerical.input s.data.target s.data.goal Request.codec) s.data.raw.proof.withFailure :=
  Scoped.read s.derivations s.key (Reification s.data.target s.reification)

/-- Every successful numerical output passes the selected theory's
two-argument raw checker at the request's actual conclusion. The only
other outcome is explicit rejection of a malformed request. -/
theorem checkedOutput (m : Nat) :
    let out := abi.denote s.producer.index m
    (Request.codec.decode m = none ∧ out = 0) ∨
    ∃ r, Request.codec.decode m = some r ∧ 0 < out ∧
      s.data.raw.check (out - 1) (s.data.raw.judgment.encode (s.data.goal r)) = true := by
  dsimp only
  rw [s.producer.exact]
  cases e : Request.codec.decode m with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some r =>
    right
    exact ⟨r,rfl,Nat.succ_pos _,(s.data.raw.exactCheck _ _).mpr
      ⟨s.data.family.produce r,s.data.goal r,s.data.raw.proof.decodeEncode _,
       s.data.raw.judgment.decodeEncode _,s.data.family.accepted r⟩⟩

theorem sameProgram : s.reify.index = s.producer.index := rfl

end System
end OrdinalAnalysisAdapters.NumericL2
