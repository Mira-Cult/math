import OrdinalAnalysis.ScopedNumerical
import PRALogic.NumericalCertificates
import OrdinalAnalysisAdaptersPRA436
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

/-!
# Numerical PRA witnesses on the published certificate checker

Search terms · primitive recursive proof family | numerical proof encoder |
equality chains | typed derivation reification
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPRA436.Numerical
open OrdinalAnalysis OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.KB
open Aperture.PRA.Object Aperture.PRA.Object.Certificates
open Aperture.Graded.PrimitiveDescent.Index (serialFast)
open OrdinalAnalysisAdaptersPRA436.Certificates

open OrdinalAnalysis.Scoped

namespace Tree
open Aperture.PRA.Object.Certificates.Numerical.Tree

def source : CodeEncoding Proof where
  encode := write
  decode := read
  decodeEncode := readWrite
  canonical _ _ h := canonical h

def encoder : Capability.Realization.ProofEncoderRealization calculus proofCodec abi source where
  index := serialFast program
  exact := ⟨check_fastSerial _, fun p => (denote_fastSerial program _).trans (eval p)⟩

end Tree

namespace Chain
open Aperture.PRA.Object.Certificates.Numerical.Chain

def index : CodeEncoding Path where
  encode p := pack p.vertices
  decode n := ofList (unpack n)
  decodeEncode p := by rw [unpack_pack,ofList_vertices]
  canonical n p h := by
    have e := vertices_ofList (unpack n)
    rw [h] at e
    exact (congrArg pack e).trans (pack_unpack n)

def family : Capability.Derivation.UniformProofFamily calculus.accepts Path.goal where
  produce p := (build p).proof
  accepted p := (build p).accepted

/-- The separate host derivation grammar is indexed by its conclusion.
Its decoder reconstructs that dependent judgment from the path. -/
abbrev Host := Scoped.Numerical.RequestFor calculus Path.goal
def reifier := Scoped.Numerical.reifier calculus family
def input := Scoped.Numerical.input calculus Path.goal index

theorem exact (n : Nat) :
    unary program n = proofCodec.withFailure.encode ((index.decode n).map family.produce) := by
  cases e : index.decode n with
  | some p =>
    rw [← index.canonical _ _ e]
    exact produce p
  | none =>
    rw [(empty_iff n).mp e]
    exact reject

def numericalFamily : Capability.Realization.NumericProofFamily family
    abi index proofCodec.withFailure where
  index := serialFast program
  checked := check_fastSerial _
  exact n := (denote_fastSerial program n).trans (exact n)

def numericalReification : Capability.Realization.NumericReification calculus reifier
    abi input proofCodec.withFailure :=
  Scoped.Numerical.reifyFamily calculus family numericalFamily

/-- A raw caller can feed the untagged successful result to the
existing checker at the original endpoint judgment. -/
theorem abiCheck (n : Nat) :
    let out := abi.denote numericalFamily.index n
    (n = 0 ∧ out = 0) ∨
    ∃ p, index.decode n = some p ∧ 0 < out ∧
      rawCheck (encode (out - 1) (JudgCode p.goal)) = true := by
  dsimp only
  rw [numericalFamily.exact]
  cases h : index.decode n with
  | some p =>
    right
    exact ⟨p, rfl, Nat.succ_pos _, rawAccepted p⟩
  | none =>
    exact .inl ⟨(empty_iff n).mp h, rfl⟩

end Chain

open Scoped.Numerical

def trees := treePort calculus proofCodec abi Tree.source
def paths := familyPort calculus proofCodec abi Chain.index
def derivations := familyPort calculus proofCodec abi Chain.input

def key : Adapters.AdapterKey := ⟨"PRA", "Free-variable certificates via unary PR syntax", none⟩

instance providesEncoder : At trees key (Fixed trees (Encoding calculus)) :=
  Scoped.install _ _ _ Tree.encoder

instance providesFamily : At paths key (Fixed paths (Family calculus Chain.family)) :=
  Scoped.install _ _ _ Chain.numericalFamily

instance providesReifier :
    At derivations key (Fixed derivations (Reification calculus Chain.reifier)) :=
  Scoped.install _ _ _ Chain.numericalReification

example : Capability.Realization.ProofEncoderRealization calculus proofCodec abi Tree.source :=
  Scoped.read trees key (Encoding calculus)

example : Capability.Realization.NumericProofFamily Chain.family
    abi Chain.index proofCodec.withFailure :=
  Scoped.read paths key (Family calculus Chain.family)

example : Capability.Realization.NumericReification calculus Chain.reifier
    abi Chain.input proofCodec.withFailure :=
  Scoped.read derivations key (Reification calculus Chain.reifier)

end OrdinalAnalysisAdaptersPRA436.Numerical
