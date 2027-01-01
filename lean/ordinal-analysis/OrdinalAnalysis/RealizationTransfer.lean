import OrdinalAnalysis.EffectiveComparison

/-! Search terms · realizability | program composition | malformed codes |
raw comparator pullback | partial machine graphs

A host composite alone gives no index. Each operation below uses a
constructor on actual indices and a law for the specified interpreter.
The raw case tracks the failure code even between two different codecs. -/

set_option autoImplicit false

namespace OrdinalAnalysis

universe u v w

/-- Build a checked program for running the second argument first. -/
structure NumericABI.Composition (N : NumericABI) where
  comp : Nat → Nat → Nat
  checked : ∀ i j, N.check i = true → N.check j = true → N.check (comp i j) = true
  exact : ∀ i j, N.check i = true → N.check j = true → ∀ n,
    N.denote (comp i j) n = N.denote i (N.denote j n)

/-- Sequencing for partial graphs. Only the forward implication is
needed. Determinism of the presentation is a separate condition. -/
structure ComputationPresentation.Composition (C : ComputationPresentation) where
  comp : Nat → Nat → Nat
  checked : ∀ i j, C.accepts i = true → C.accepts j = true → C.accepts (comp i j) = true
  run : ∀ i j, C.accepts i = true → C.accepts j = true → ∀ x y z,
    C.evaluates j x y → C.evaluates i y z → C.evaluates (comp i j) x z

def NumericABI.Composition.asComputation {N : NumericABI} (K : N.Composition) (name : String) :
    (N.asComputation name).Composition where
  comp := K.comp
  checked := K.checked
  run i j hi hj x _ _ hxy hyz := (K.exact i j hi hj x).trans
    ((congrArg (N.denote i) hxy).trans hyz)

namespace Capability.Realization

variable {A : Type u} {B : Type v} {D : Type w} {f : A → B} {g : B → D}
  {I : CodeEncoding A} {J : CodeEncoding B} {L : CodeEncoding D}
  {R : CodeEncoding (Option B)} {S : CodeEncoding (Option D)}
  {N : NumericABI} {C : ComputationPresentation}

def GraphFunctionRealization.comp (K : C.Composition)
    (G : GraphFunctionRealization C J L g) (F : GraphFunctionRealization C I J f) :
    GraphFunctionRealization C I L (g ∘ f) where
  index := K.comp G.index F.index
  checked := K.checked _ _ G.checked F.checked
  computes a := K.run _ _ G.checked F.checked _ _ _ (F.computes a) (G.computes (f a))

def TypedNumericalRealization.comp (K : N.Composition)
    (G : TypedNumericalRealization N J L g) (F : TypedNumericalRealization N I J f) :
    TypedNumericalRealization N I L (g ∘ f) where
  index := K.comp G.index F.index
  checked := K.checked _ _ G.checked F.checked
  exact a := by rw [K.exact _ _ G.checked F.checked, F.exact, G.exact]; rfl

/-- If all success codes agree, the failure code is forced outside the
intermediate decoder's domain by canonicality. This hypothesis cannot
hold when the intermediate encoding fills all of ℕ. -/
theorem decodeOutput (agree : ∀ b, R.encode (some b) = J.encode b) (x : Option B) :
    J.decode (R.encode x) = x := by
  cases x with
  | some b => rw [agree, J.decodeEncode]
  | none =>
    cases h : J.decode (R.encode none) with
    | none => rfl
    | some b =>
      have e := (agree b).trans (J.canonical _ _ h)
      have h' := congrArg R.decode e
      rw [R.decodeEncode, R.decodeEncode] at h'
      cases h'

def RawFunctionRealization.toTyped (F : RawFunctionRealization N I R f)
    (agree : ∀ b, R.encode (some b) = J.encode b) : TypedNumericalRealization N I J f where
  index := F.index
  checked := F.checked
  exact a := by rw [F.exact, I.decodeEncode]; exact agree _

/-- Postcompose the successful branch, keeping decoding failure. The
second program is checked on the entire intermediate option type.
This allows intermediate values whose untagged encoding is surjective. -/
def RawFunctionRealization.map (K : N.Composition)
    (F : RawFunctionRealization N I R f)
    (G : TypedNumericalRealization N R S (Option.map g)) :
    RawFunctionRealization N I S (g ∘ f) where
  index := K.comp G.index F.index
  checked := K.checked _ _ G.checked F.checked
  exact n := by
    rw [K.exact _ _ G.checked F.checked, F.exact, G.exact]
    cases I.decode n <;> rfl

/-- A change of result codec needs a checked recoder on *all* option
values, including the designated failure. No law on malformed recoder
inputs is needed since the producer always emits a canonical code. -/
def RawFunctionRealization.recode (K : N.Composition) {R' : CodeEncoding (Option B)}
    (F : RawFunctionRealization N I R f) (H : TypedNumericalRealization N R R' id) :
    RawFunctionRealization N I R' f :=
  F.map K (g := id) ⟨H.index, H.checked, fun x => by rw [H.exact]; cases x <;> rfl⟩

def RawFunctionRealization.comp (K : N.Composition)
    (G : RawFunctionRealization N J S g) (F : RawFunctionRealization N I R f)
    (agree : ∀ b, R.encode (some b) = J.encode b) : RawFunctionRealization N I S (g ∘ f) :=
  F.map K ⟨G.index, G.checked, fun a => by rw [G.exact, decodeOutput agree]⟩

end Capability.Realization

open Capability.Realization

/-- Lift an index to both coordinates. The equation requires rejection
of malformed pair inputs, even for pairings with non-surjective image. -/
structure NumericABI.PairMap (N : NumericABI) (P : PairDecoding N) where
  lift : Nat → Nat
  checked : ∀ i, N.check i = true → N.check (lift i) = true
  exact : ∀ i, N.check i = true → ∀ x,
    P.decode (N.denote (lift i) x) =
      (P.decode x).map (fun mn => (N.denote i mn.1, N.denote i mn.2))

namespace Capability.Realization.RawArithmeticDecision

variable {A : Type u} {B : Type v} {O : Order A} {T : Order B}
  {I : CodeEncoding A} {J : CodeEncoding B} {R : CodeEncoding (Option B)}
  {N : NumericABI} {P : PairDecoding N} {f : A → B}

/-- Pull both decision programs back along a numerical translation
that commutes with decoding, including at malformed inputs. The
translation must reflect legality even on well-encoded illegal terms.
Comparison needs preservation and reflection only on legal terms. -/
def preimage (K : N.Composition) (M : N.PairMap P)
    (D : RawArithmeticDecision T J N P) (F : TypedNumericalRealization N I J f)
    (decode : ∀ n, I.decode n = none → J.decode (N.denote F.index n) = none)
    (legal : ∀ a, T.legal (f a) ↔ O.legal a)
    (before : ∀ a b, O.legal a → O.legal b → (T.before (f a) (f b) ↔ O.before a b)) :
    RawArithmeticDecision O I N P := by
  have map (n : Nat) : J.decode (N.denote F.index n) = (I.decode n).map f := by
    cases h : I.decode n with
    | none => exact decode _ h
    | some a =>
      rw [← I.canonical _ _ h, F.exact, J.decodeEncode]
      rfl
  exact {
    legalIndex := K.comp D.legalIndex F.index
    compareIndex := K.comp D.compareIndex (M.lift F.index)
    legalCheck := K.checked _ _ D.legalCheck F.checked
    compareCheck := K.checked _ _ D.compareCheck (M.checked _ F.checked)
    legalBit n := by
      rw [K.exact _ _ D.legalCheck F.checked]
      exact D.legalBit _
    compareBit x := by
      rw [K.exact _ _ D.compareCheck (M.checked _ F.checked)]
      exact D.compareBit _
    legalExact n := by
      rw [K.exact _ _ D.legalCheck F.checked, D.legalExact]
      unfold rawLegal
      rw [map]
      cases I.decode n <;> simp [legal]
    compareExact x := by
      rw [K.exact _ _ D.compareCheck (M.checked _ F.checked), D.compareExact, M.exact _ F.checked]
      cases P.decode x with
      | none => simp
      | some mn =>
        obtain ⟨m,n⟩ := mn
        simp [and_assoc, exists_and_left]
        unfold rawBefore
        rw [map, map]
        cases I.decode m <;> cases I.decode n <;> simp [legal, exists_and_left]
        exact before _ _
  }

/-- All valid raw programs satisfying the result coding agreement meet
the malformed-input obligation in `preimage`. -/
def pullback (K : N.Composition) (M : N.PairMap P)
    (D : RawArithmeticDecision T J N P) (F : RawFunctionRealization N I R f)
    (agree : ∀ b, R.encode (some b) = J.encode b)
    (legal : ∀ a, T.legal (f a) ↔ O.legal a)
    (before : ∀ a b, O.legal a → O.legal b → (T.before (f a) (f b) ↔ O.before a b)) :
    RawArithmeticDecision O I N P :=
  D.preimage K M (F.toTyped agree) (by
    intro n h
    change J.decode (N.denote F.index n) = none
    rw [F.exact, decodeOutput agree, h]
    rfl) legal before

end Capability.Realization.RawArithmeticDecision

end OrdinalAnalysis
