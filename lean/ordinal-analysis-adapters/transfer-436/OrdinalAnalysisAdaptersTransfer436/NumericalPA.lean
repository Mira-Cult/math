import OrdinalAnalysis.ScopedNumerical
import OrdinalAnalysisAdaptersPA436.Codecs
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
import PALogic.NumericalProofs

/-! Search terms · PA proof encoder | numerical proof family | typed reification |
successor equations | arbitrary generalizations | serialized PR program

These dictionaries use the ordinary PA certificate checker. The proofs of
the syntax transformations and their numerical realization live in PALogic.
Course-of-values recursion makes no practical running time guarantee. -/
set_option autoImplicit false

namespace OrdinalAnalysisAdaptersPA436.Numerical
open OrdinalAnalysis OrdinalAnalysis.Capability OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open PALogic.Spec.PA
open PALogic.Spec.PA.NumericalProofs
open PALogic.Spec.PA.NumericSyntax (encodeFormula)
open Aperture.Batch (encode)
open Aperture.Graded.PrimitiveDescent.Index (serialFast)

def compact : CodeEncoding Certificate :=
  ⟨tree, parse, parse_tree, fun _ _ h => tree_of_parse h⟩

/-- All PA certificates, including ill-formed proof trees. This contract
concerns the image of the input codec. It imposes no parser claim off it. -/
def encoder :
    Realization.ProofEncoderRealization Certificates.calculus Certificates.proofCodec abi compact where
  index := serialFast recode
  exact := ⟨check_fastSerial _, fun c => (denote_fastSerial _ _).trans (recode_tree c)⟩

def source : CodeEncoding Script :=
  ⟨Script.code,Script.read,Script.readCode,Script.canonical⟩

def family : Derivation.UniformProofFamily Certificates.calculus.accepts Script.goal :=
  ⟨Script.proof, Script.sound⟩

def numericalFamily :
    Realization.NumericProofFamily family abi source Certificates.proofCodec.withFailure where
  index := serialFast program
  checked := check_fastSerial _
  exact i := by
    rw [denote_fastSerial,programExact]
    change _ = Certificates.proofCodec.withFailure.encode ((Script.read i).map Script.proof)
    cases Script.read i <;> rfl

open Certificates (calculus proofCodec)
open OrdinalAnalysis.Scoped.Numerical

def numericalReification :
    Realization.NumericReification calculus (reifier calculus family) abi
      (input calculus Script.goal source) proofCodec.withFailure :=
  reifyFamily calculus family numericalFamily

/-- The raw test is equivalent to failure to parse the input script.
A binder with an invalid subtree cannot hide the failure. -/
theorem rejected (i : Nat) :
    abi.denote numericalFamily.index i = 0 ↔ Script.read i = none := by
  rw [numericalFamily.exact]
  change proofCodec.withFailure.encode ((Script.read i).map Script.proof) = 0 ↔ _
  cases Script.read i <;> simp [CodeEncoding.withFailure,Option.map]

theorem missingChild (x : Nat) :
    abi.denote numericalFamily.index (record 2 (encode x 0)) = 0 := by
  rw [rejected,Script.readRecord]
  simp [Script.read]

/-- Every successful compilation yields the literal PA code accepted by
the published numerical checker after removing the single success tag. -/
theorem rawAccepted (s : Script) :
    Certificates.rawCheck (abi.denote numericalFamily.index s.code - 1)
      (encodeFormula s.goal) = true := by
  rw [numericalFamily.exact]
  change Certificates.rawCheck
    (proofCodec.withFailure.encode ((Script.read s.code).map Script.proof) - 1) _ = _
  rw [Script.readCode]
  change Certificates.rawCheck (proofCodec.encode s.proof + 1 - 1) _ = _
  rw [Nat.add_sub_cancel, Certificates.rawCheckExact]
  exact ⟨s.proof,s.goal,proofCodec.decodeEncode _,Certificates.judgmentCodec.decodeEncode _,s.sound⟩

def key : Adapters.AdapterKey := ⟨"PA", "Hilbert numerical proof production", none⟩

def trees := treePort calculus proofCodec abi compact
def requests := familyPort calculus proofCodec abi source
def derivations := familyPort calculus proofCodec abi (input calculus Script.goal source)

instance providesEncoder : Scoped.At trees key (Scoped.Fixed trees (Encoding calculus)) :=
  Scoped.install _ _ _ encoder

instance providesFamily : Scoped.At requests key (Scoped.Fixed requests (Family calculus family)) :=
  Scoped.install _ _ _ numericalFamily

instance providesReification : Scoped.At derivations key
    (Scoped.Fixed derivations (Reification calculus (reifier calculus family))) :=
  Scoped.install _ _ _ numericalReification

end OrdinalAnalysisAdaptersPA436.Numerical
