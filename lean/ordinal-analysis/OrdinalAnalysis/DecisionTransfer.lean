import OrdinalAnalysis.Capability

/-!
# Numerical names and cofinal sequences
Search terms · decidable subtypes | carrier codec | cofinal tower | strict embedding

A decision on raw numbers yields a canonical decoder for the *legal*
carrier. A strictly increasing sequence in that carrier gives a strict
embedding. Its cofinality and program realization need separate proofs.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

namespace Capability.Realization.RawArithmeticDecision
variable {A : Type u} {O : Order A} {E : CodeEncoding A} {N : NumericABI}
  {P : Capability.Realization.PairDecoding N}
  (R : Capability.Realization.RawArithmeticDecision O E N P)

/-- Reject malformed codes and well-formed illegal names alike. -/
def names : CodeEncoding O.Carrier where
  encode a := E.encode a.val
  decode n := (E.decode n).bind fun a =>
    if h : N.denote R.legalIndex (E.encode a) = 1 then
      some ⟨a, (R.toArithmeticDecision.legalPR.2 a).mp h⟩ else none
  decodeEncode a := by
    simp [E.decodeEncode]
    exact ⟨(R.toArithmeticDecision.legalPR.2 a.val).mpr a.property,rfl⟩
  canonical n a h := by
    cases hd : E.decode n with
    | none => simp [hd] at h
    | some x =>
      rw [hd, Option.bind_some] at h
      split at h
      · cases h
        exact E.canonical _ _ hd
      · contradiction

theorem names_success (n : Nat) :
    (R.names.decode n).isSome = true ↔ N.denote R.legalIndex n = 1 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
    rw [← R.names.canonical _ _ ha]
    exact (R.toArithmeticDecision.legalPR.2 a.val).mpr a.property
  · intro h
    obtain ⟨a,ha,hl⟩ := (R.legalExact n).mp h
    have eq : n = R.names.encode ⟨a,hl⟩ := (E.canonical n a ha).symm
    rw [eq]
    exact Option.isSome_iff_exists.mpr ⟨_,R.names.decodeEncode _⟩

end Capability.Realization.RawArithmeticDecision

/-- Give `none` code zero, shift all success codes by one, and keep
malformed positive results distinct from valid failure. -/
def CodeEncoding.withFailure {A : Type u} (E : CodeEncoding A) :
    CodeEncoding (Option A) where
  encode
    | none => 0
    | some a => E.encode a + 1
  decode
    | 0 => some none
    | n+1 => (E.decode n).map some
  decodeEncode a := by cases a <;> simp [E.decodeEncode]
  canonical n a h := by
    cases n with
    | zero => cases h; rfl
    | succ n =>
      obtain ⟨b,hb,he⟩ := Option.map_eq_some_iff.mp h
      subst a
      exact congrArg Nat.succ (E.canonical n b hb)

namespace Order
variable {A : Type u} {O : Order A}

/-- Reflection follows from strict monotonicity on the natural numbers
and asymmetry on the target. -/
def sequenceEmbedding (f : Nat → O.Carrier)
    (asymm : ∀ a b, O.lt a b → ¬ O.lt b a)
    (mono : ∀ i j, i < j → O.lt (f i) (f j)) :
    StrictEmbedding (fun i j : Nat => i < j) O.lt where
  embed := f
  injective i j h := by
    have ne (a b : Nat) (lt : a < b) (eq : f a = f b) : False := by
      have hab := mono a b lt
      rw [eq] at hab
      exact asymm _ _ hab hab
    exact Nat.le_antisymm (Nat.le_of_not_gt fun e => ne _ _ e h.symm)
      (Nat.le_of_not_gt fun e => ne _ _ e h)
  exact i j := by
    refine ⟨fun h => ?_, mono i j⟩
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact lt
    · subst i
      exact False.elim (asymm _ _ h h)
    · exact False.elim (asymm _ _ h (mono j i gt))

/-- Forget the subtype without losing the legal-image requirement. -/
def sequenceOrderEmbedding {B : Type} {T : Order B}
    (f : StrictEmbedding (fun i j : Nat => i < j) T.lt) :
    Capability.Notation.OrderEmbedding (⟨fun _ => True, Nat.lt⟩ : Order Nat) T where
  map n := (f.embed n).val
  legal n _ := (f.embed n).property
  injective i j _ _ h := f.injective i j (Subtype.ext h)
  exact i j _ _ := (f.exact i j).symm

end Order
end OrdinalAnalysis
