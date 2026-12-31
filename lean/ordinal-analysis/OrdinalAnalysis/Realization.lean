import OrdinalAnalysis.Operational
import OrdinalAnalysis.Calibration

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v w

/-- A data-producing family, rather than the existential ProofFamily.
A host function in Type is not necessarily executable or representable
in a given numerical calculus; see Capability.Realization.RawFunctionRealization. -/
structure Capability.Derivation.UniformProofFamily {Index : Type u} {Formula : Type v} {Proof : Type w}
    (accepted : Proof → Formula → Prop) (formula : Index → Formula) where
  produce : Index → Proof
  accepted : ∀ i, accepted (produce i) (formula i)

theorem Capability.Derivation.UniformProofFamily.existsProof {Index : Type u} {Formula : Type v} {Proof : Type w}
    {accepted : Proof → Formula → Prop} {formula : Index → Formula}
    (F : Capability.Derivation.UniformProofFamily accepted formula) : ProofFamily accepted formula :=
  ⟨fun i => ⟨F.produce i, F.accepted i⟩⟩

/-- Exact denotation on *every* raw natural input, including malformed
codes; a decoding failure has a specified output. The numerical calculus
and its checked program notation are independent inputs. -/
structure Capability.Realization.RawFunctionRealization {A : Type u} {B : Type v} (N : NumericABI)
    (input : CodeEncoding A) (result : CodeEncoding (Option B))
    (f : A → B) where
  index : Nat
  checked : N.check index = true
  exact : ∀ n, N.denote index n = result.encode ((input.decode n).map f)

/-- Decode the actual evaluated raw output to recover the same typed
answer, or the designated failure, without an injectivity assumption
left to the consumer. -/
theorem Capability.Realization.RawFunctionRealization.readback {A : Type u} {B : Type v}
    {N : NumericABI} {I : CodeEncoding A} {R : CodeEncoding (Option B)}
    {f : A → B} (H : Capability.Realization.RawFunctionRealization N I R f) (n : Nat) :
    R.decode (N.denote H.index n) = some ((I.decode n).map f) := by
  rw [H.exact, R.decodeEncode]

/-- A genuinely numerical proof producer on all raw indices, linked to
the particular formulas and uniform proof producer. -/
abbrev Capability.Realization.NumericProofFamily {Index : Type u} {Formula : Type v} {Proof : Type w}
    {accepted : Proof → Formula → Prop} {formula : Index → Formula}
    (F : Capability.Derivation.UniformProofFamily accepted formula) (N : NumericABI)
    (encodeIndex : CodeEncoding Index) (encodeProofResult : CodeEncoding (Option Proof)) :=
  Capability.Realization.RawFunctionRealization N encodeIndex encodeProofResult F.produce

def rawLegal {Code : Type u} (O : Order Code) (E : CodeEncoding Code) (n : Nat) : Prop :=
  ∃ a, E.decode n = some a ∧ O.legal a

def rawBefore {Code : Type u} (O : Order Code) (E : CodeEncoding Code) (m n : Nat) : Prop :=
  ∃ a b, E.decode m = some a ∧ E.decode n = some b ∧
    O.legal a ∧ O.legal b ∧ O.before a b

/-- A validated binary input boundary for all raw numeric codes. -/
structure Capability.Realization.PairDecoding (N : NumericABI) where
  decode : Nat → Option (Nat × Nat)
  roundTrip : ∀ m n, decode (N.pairInput m n) = some (m,n)
  canonical : ∀ x m n, decode x = some (m,n) → N.pairInput m n = x

/-- Total raw numerical legality and comparison, including illegal
components and malformed pair inputs. Unlike ArithmeticDecision, the
quantifiers are not confined to the images of encodings. -/
structure Capability.Realization.RawArithmeticDecision {Code : Type u} (O : Order Code)
    (E : CodeEncoding Code) (N : NumericABI) (P : Capability.Realization.PairDecoding N) where
  legalIndex : Nat
  compareIndex : Nat
  legalCheck : N.check legalIndex = true
  compareCheck : N.check compareIndex = true
  legalBit : ∀ n, N.denote legalIndex n = 0 ∨ N.denote legalIndex n = 1
  compareBit : ∀ x, N.denote compareIndex x = 0 ∨ N.denote compareIndex x = 1
  legalExact : ∀ n, N.denote legalIndex n = 1 ↔ rawLegal O E n
  compareExact : ∀ x, N.denote compareIndex x = 1 ↔
    ∃ m n, P.decode x = some (m,n) ∧ rawBefore O E m n

theorem Capability.Realization.RawArithmeticDecision.rejectIllegal {Code : Type u}
    {O : Order Code} {E : CodeEncoding Code} {N : NumericABI} {P : Capability.Realization.PairDecoding N}
    (R : Capability.Realization.RawArithmeticDecision O E N P) (n : Nat) (h : ¬ rawLegal O E n) :
    N.denote R.legalIndex n = 0 := by
  rcases R.legalBit n with zero | one
  · exact zero
  · exact False.elim (h ((R.legalExact n).mp one))

theorem Capability.Realization.RawArithmeticDecision.rejectMalformedPair {Code : Type u}
    {O : Order Code} {E : CodeEncoding Code} {N : NumericABI} {P : Capability.Realization.PairDecoding N}
    (R : Capability.Realization.RawArithmeticDecision O E N P) (x : Nat) (h : P.decode x = none) :
    N.denote R.compareIndex x = 0 := by
  rcases R.compareBit x with zero | one
  · exact zero
  · obtain ⟨m,n,hm,_⟩ := (R.compareExact x).mp one
    rw [h] at hm
    cases hm

theorem rawLegal_encode {Code : Type u} {O : Order Code} {E : CodeEncoding Code}
    (a : Code) : rawLegal O E (E.encode a) ↔ O.legal a := by
  constructor
  · rintro ⟨b, h, legal⟩
    rw [E.decodeEncode] at h
    cases h
    exact legal
  · intro h
    exact ⟨a, E.decodeEncode a, h⟩

theorem rawBefore_encode {Code : Type u} {O : Order Code} {E : CodeEncoding Code}
    (a b : Code) (ha : O.legal a) (hb : O.legal b) :
    rawBefore O E (E.encode a) (E.encode b) ↔ O.before a b := by
  constructor
  · rintro ⟨x,y,hx,hy,_,_,lt⟩
    rw [E.decodeEncode] at hx hy
    cases hx
    cases hy
    exact lt
  · intro h
    exact ⟨a,b,E.decodeEncode a,E.decodeEncode b,ha,hb,h⟩

def Capability.Realization.RawArithmeticDecision.toArithmeticDecision {Code : Type u}
    {O : Order Code} {E : CodeEncoding Code} {N : NumericABI} {P : Capability.Realization.PairDecoding N}
    (R : Capability.Realization.RawArithmeticDecision O E N P) : ArithmeticDecision O E N where
  legalIndex := R.legalIndex
  compareIndex := R.compareIndex
  legalPR := ⟨R.legalCheck, fun a => (R.legalExact _).trans (rawLegal_encode a)⟩
  comparePR := ⟨R.compareCheck, fun a b ha hb => by
    rw [R.compareExact]
    constructor
    · rintro ⟨m,n,h,raw⟩
      rw [P.roundTrip] at h
      cases h
      exact (rawBefore_encode a b ha hb).mp raw
    · intro h
      exact ⟨E.encode a,E.encode b,P.roundTrip _ _,(rawBefore_encode a b ha hb).mpr h⟩⟩

end OrdinalAnalysis
