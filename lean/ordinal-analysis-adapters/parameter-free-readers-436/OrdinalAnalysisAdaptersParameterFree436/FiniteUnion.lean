import OrdinalAnalysisAdaptersParameterFree436.FiniteCuts
import OrdinalAnalysis.Adapters
import ParameterFreeReadersCoding.BuchholzFiniteUnion

/-! Effective comparison for the conventional countable finite-index
Buchholz union, with actual initial-segment embeddings and fresh-cut
cofinality. The ordinal value in a set-theoretic ψ hierarchy is a
separate identification. -/
namespace OrdinalAnalysisAdaptersParameterFree436
open OrdinalAnalysis Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open ParameterFreeReaders.Buchholz

def countableNotation : OrdinalNotation :=
  OrdinalNotation.ofOrder
    ⟨fun n => unary countableValidPR n=1,fun a b => test comparePR a b=1⟩

instance countableWellOrdered : WellOrderedNotation countableNotation where
  irrefl := by intro a _ h; exact irrefl _ ((cutBefore a a).mp h)
  trans := by
    intro a b c _ _ _ h h'
    exact (cutBefore a c).mpr (trans ((cutBefore a b).mp h) ((cutBefore b c).mp h'))
  total := by
    intro a b _ _
    rcases trichotomy (uncode a) (uncode b) with h|h|h
    · exact Or.inr (Or.inl ((cutBefore a b).mpr h))
    · left
      change (a : Nat)=b
      exact Eq.trans (code_uncode a).symm (Eq.trans (congrArg ParameterFreeReaders.Buchholz.code h) (code_uncode b))
    · exact Or.inr (Or.inr ((cutBefore b a).mpr h))
  wf := by
    constructor
    let into := fun x : countableNotation.order.Carrier =>
      (⟨uncode x.val,(countableValidExact x.val).mp x.property⟩ : CountableTerm)
    apply Subrelation.wf _ (InvImage.wf into countableWF)
    intro a b h
    exact (cutBefore a.val b.val).mp h

instance countableEffective : EffectiveWellOrderedNotation countableNotation abi where
  toWellOrderedNotation := countableWellOrdered
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := {
    legalIndex := serialFast countableValidPR
    compareIndex := serialFast countableCompareRawPR
    legalCheck := check_fastSerial _
    compareCheck := check_fastSerial _
    legalBit := fun n => by rw [denote_fastSerial]; exact countableValidBit n
    compareBit := fun n => by rw [denote_fastSerial]; exact countableCompareRawBit n
    legalExact := by
      intro n
      rw [denote_fastSerial]
      unfold rawLegal naturalEncoding countableNotation OrdinalNotation.ofOrder
      simp
    compareExact := by
      intro n
      rw [denote_fastSerial,countableCompareRawExact]
      unfold rawBefore naturalEncoding pairDecode countableNotation OrdinalNotation.ofOrder
      simp [decodeFast_eq]
      cases Aperture.Batch.decode n with
      | mk a b =>
        simp
        constructor
        · intro h; exact ⟨a,b,⟨rfl,rfl⟩,h⟩
        · rintro ⟨x,y,⟨rfl,rfl⟩,h⟩
          exact h
  }

def termOrder : Order Term := ⟨CountableWord,LT⟩

def countableIso : Capability.Notation.OrderIsomorphism countableNotation.order termOrder where
  forward := {
    embed a := ⟨uncode a.val,(countableValidExact a.val).1 a.property⟩
    injective := by
      intro a b he
      apply Subtype.ext
      exact (code_uncode a.val).symm.trans ((congrArg code (congrArg Subtype.val he)).trans (code_uncode b.val))
    exact := fun a b => (cutBefore a.val b.val).symm
  }
  inverse a := ⟨code a.val,(countableValidExact _).2 (by simpa [uncode_code] using (show CountableWord a.val from a.property))⟩
  leftInverse a := Subtype.ext (code_uncode a.val)
  rightInverse a := Subtype.ext (uncode_code a.val)

def countableKey : Adapters.AdapterKey :=
  ⟨"Buchholz","countable finite-index union",none⟩

def countableProfile : Adapters.Profile countableKey OrdinalNotation := ⟨countableNotation⟩

instance countableProvidesWO : Adapters.Provides countableProfile WellOrderedNotation :=
  Adapters.provide _ _ countableWellOrdered

instance countableProvidesEffective : Adapters.Provides countableProfile
    (fun N => EffectiveWellOrderedNotation N abi) :=
  Adapters.provide _ _ countableEffective

instance countableProvidesIso : Adapters.Provides countableProfile
    (fun N => Capability.Notation.OrderIsomorphism N.order termOrder) :=
  Adapters.provide _ _ countableIso

def termSequence (t : CountableTerm) (n : Nat) : CountableTerm :=
  if h : limitWord t.val=true then ⟨approximant t.val n,(approximant_good t.property h n).1⟩
  else ⟨.zero,⟨trivial,.zero⟩⟩

theorem termSequence_val (t : CountableTerm) (n : Nat) (hl : limitWord t.val=true) :
    (termSequence t n).val=approximant t.val n := by
  simp [termSequence,hl]

def termFundamental : Capability.Notation.FundamentalSequence termOrder
    (fun t => limitWord t.val=true) where
  sequence := termSequence
  below t n hl := by
    change LT (termSequence t n).val t.val
    rw [termSequence_val t n hl]
    exact (approximant_good t.property hl n).2
  increasing t m n hl hmn := by
    change LT (termSequence t m).val (termSequence t n).val
    rw [termSequence_val t m hl,termSequence_val t n hl]
    exact approximant_increasing t.val hmn
  cofinal t b hl hlt := by
    refine ⟨code b.val+1,Or.inr ?_⟩
    change LT b.val (termSequence t (code b.val+1)).val
    rw [termSequence_val t _ hl]
    exact approximant_cofinal b.property hlt

def numericalSequence (t : countableNotation.order.Carrier) (n : Nat) :
    countableNotation.order.Carrier :=
  countableIso.inverse (termFundamental.sequence (countableIso.forward.embed t) n)

def countableFundamental : Capability.Notation.FundamentalSequence countableNotation.order
    (fun t => limitWord (uncode t.val)=true) where
  sequence := numericalSequence
  below t n h := by
    apply (countableIso.forward.exact _ _).1
    unfold numericalSequence
    rw [countableIso.rightInverse]
    exact termFundamental.below _ n h
  increasing t m n h hmn := by
    apply (countableIso.forward.exact _ _).1
    unfold numericalSequence
    rw [countableIso.rightInverse,countableIso.rightInverse]
    exact termFundamental.increasing _ m n h hmn
  cofinal t b h hlt := by
    obtain ⟨n,h'⟩ := termFundamental.cofinal (countableIso.forward.embed t)
      (countableIso.forward.embed b) h ((countableIso.forward.exact _ _).2 hlt)
    refine ⟨n,?_⟩
    rcases h' with he|hl
    · apply Or.inl
      apply countableIso.forward.injective
      unfold numericalSequence
      rw [countableIso.rightInverse]
      exact he
    · apply Or.inr
      apply (countableIso.forward.exact _ _).1
      unfold numericalSequence
      rw [countableIso.rightInverse]
      exact hl

def countableFundamentalTarget : Adapters.FundamentalTarget Nat :=
  ⟨countableNotation.order,fun t => limitWord (uncode t.val)=true⟩
def countableFundamentalProfile : Adapters.Profile countableKey (Adapters.FundamentalTarget Nat) :=
  ⟨countableFundamentalTarget⟩
instance countableProvidesFundamental : Adapters.Provides countableFundamentalProfile
    Adapters.FundamentalDictionary := Adapters.provide _ _ countableFundamental

#print axioms countableFundamental
#print axioms countableProvidesFundamental
#print axioms countableWellOrdered
#print axioms countableEffective
#print axioms countableIso
#print axioms countableProvidesEffective
end OrdinalAnalysisAdaptersParameterFree436
