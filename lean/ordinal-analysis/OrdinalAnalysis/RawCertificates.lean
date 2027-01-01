import OrdinalAnalysis.Capability.Derivation

/-! # Reading data from serialized object proofs

Search terms · raw proof reification | codec round trip | serialized certificates

A successful raw check fixes the *particular* certificate returned by the
decoder. The existence of an accepted proof would not suffice to recover
the supplied one. No numerical implementation class is assumed here. -/

set_option autoImplicit false
namespace OrdinalAnalysis

/-- A typed calculus with an exact two-argument Boolean checker for its
serialized certificates. A one-argument checker may precompose with pairing. -/
structure RawCertificates (C : Calculus) where
  proof : Capability.Realization.ProofCodec C
  judgment : Capability.Realization.JudgmentCodec C
  check : Nat → Nat → Bool
  exactCheck : ∀ p j, check p j = true ↔ C.RawAccepted proof judgment p j
  recognizes : Capability.Derivation.CheckerRecognizes C

namespace RawCertificates
variable {C : Calculus} (R : RawCertificates C)

/-- A serialized certificate, indexed by its desired typed judgment. -/
abbrev Input (j : C.Judgment) := {p : Nat // R.check p (R.judgment.encode j) = true}

theorem decode_input (j : C.Judgment) (d : R.Input j) :
    ∃ p, R.proof.decode d.val = some p ∧ C.accepts p j := by
  obtain ⟨p, k, hp, hk, h⟩ := (R.exactCheck _ _).mp d.property
  rw [R.judgment.decodeEncode] at hk
  cases Option.some.inj hk
  exact ⟨p, hp, h⟩

/-- Read a host derivation datum by actually decoding it. -/
def reifier : Capability.Derivation.DerivationReification C R.Input where
  reify j d := (R.proof.decode d.val).get (by
    obtain ⟨_, hp, _⟩ := R.decode_input j d
    simp [hp])
  accepted j d := by
    obtain ⟨p, hp, h⟩ := R.decode_input j d
    simpa [hp] using h

theorem encode_reify (j : C.Judgment) (d : R.Input j) :
    R.proof.encode (R.reifier.reify j d) = d.val := by
  apply R.proof.canonical
  exact (Option.some_get _).symm

def literal (j : C.Judgment) (d : R.Input j) : Capability.Derivation.LiteralProof C j :=
  ⟨R.reifier.reify j d, R.recognizes _ _ (R.reifier.accepted j d)⟩

/-- The converse operation gives an actual object proof under the raw
checker, including the encoded judgment. -/
def serialize {j : C.Judgment} (p : C.Proof) (h : C.accepts p j) :
    Capability.Derivation.ObjectProof R.check (R.judgment.encode j) :=
  ⟨R.proof.encode p, (R.exactCheck _ _).mpr
    ⟨p, j, R.proof.decodeEncode p, R.judgment.decodeEncode j, h⟩⟩

end RawCertificates
end OrdinalAnalysis
