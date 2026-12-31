import OrdinalAnalysisAdaptersBuchholzMathlib436.FreshCutInterpretation
import OrdinalAnalysisAdaptersParameterFree436.FiniteUnion

/-! The actual shared PR numerical interface for the conventional fresh
cuts, with independent ordinary ψ ordinal values. KP is named only as
the established classical Bachmann–Howard benchmark, not as a proved
object-calculus reduction. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersBuchholzMathlib436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open ParameterFreeReaders.Buchholz
open OrdinalAnalysisAdaptersParameterFree436
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open ClassicalBuchholz
open Aperture.Bridge Aperture.Code

def freshNotation (m : Nat) : OrdinalNotation := cutNotation (m+1) 1

instance freshEffective (m : Nat) : EffectiveWellOrderedNotation (freshNotation m) abi :=
  cutEffective (m+1) 1 (Nat.zero_lt_succ m)

def freshDecode (m : Nat) (a : OrdinalExpr (freshNotation m)) : (semanticFreshOrder m).Carrier :=
  ⟨uncode a.val,(cutValidPRExact (m+1) 1 a.val).mp a.property⟩

def freshEncode (m : Nat) (t : (semanticFreshOrder m).Carrier) : OrdinalExpr (freshNotation m) :=
  ⟨code t.val,(cutValidPRExact (m+1) 1 _).2 (by rw [uncode_code]; exact t.property)⟩

theorem freshDecode_encode (m : Nat) (t : (semanticFreshOrder m).Carrier) : freshDecode m (freshEncode m t)=t :=
  Subtype.ext (uncode_code t.val)

theorem freshEncode_decode (m : Nat) (a : OrdinalExpr (freshNotation m)) : freshEncode m (freshDecode m a)=a :=
  Subtype.ext (code_uncode a.val)

def freshNumericalIso (m : Nat) :
    Capability.Notation.OrderIsomorphism (freshNotation m).order (semanticFreshOrder m) where
  forward :=
    { embed := freshDecode m
      injective := fun a b h => (freshEncode_decode m a).symm.trans
        ((congrArg (freshEncode m) h).trans (freshEncode_decode m b))
      exact := fun a b => (cutBefore a.val b.val).symm }
  inverse := freshEncode m
  leftInverse := freshEncode_decode m
  rightInverse := freshDecode_encode m

noncomputable def freshNumericOrdinalIso (m : Nat) (hm : 0<m) :
    Capability.Notation.OrderIsomorphism (freshNotation m).order (semanticInterval (benchmark m)) where
  forward :=
    { embed := fun a => (freshOrdinalIso m hm).forward.embed (freshDecode m a)
      injective := fun a b h => (freshNumericalIso m).forward.injective _ _
        ((freshOrdinalIso m hm).forward.injective _ _ h)
      exact := fun a b => ((freshOrdinalIso m hm).forward.exact _ _).trans
        ((freshNumericalIso m).forward.exact _ _) }
  inverse := fun a => freshEncode m ((freshOrdinalIso m hm).inverse a)
  leftInverse a := by
    change freshEncode m ((freshOrdinalIso m hm).inverse
      ((freshOrdinalIso m hm).forward.embed (freshDecode m a))) = a
    rw [(freshOrdinalIso m hm).leftInverse,freshEncode_decode]
  rightInverse a := by
    change (freshOrdinalIso m hm).forward.embed
      (freshDecode m (freshEncode m ((freshOrdinalIso m hm).inverse a))) = a
    rw [freshDecode_encode,(freshOrdinalIso m hm).rightInverse]

def countableFresh (m : Nat) (t : (semanticFreshOrder m).Carrier) : CountableTerm :=
  ⟨t.val,fresh_below_countable m t.property⟩

def freshTermSequence (m : Nat) (t : (semanticFreshOrder m).Carrier) (n : Nat) : (semanticFreshOrder m).Carrier :=
  if h : limitWord t.val=true then
    ⟨approximant t.val n,(approximant_good (countableFresh m t).property h n).1.1,
      ParameterFreeReaders.Buchholz.trans
        (approximant_good (countableFresh m t).property h n).2 t.property.2⟩
  else ⟨.zero,trivial,.zero⟩

theorem freshTermSequence_val (m : Nat) (t : (semanticFreshOrder m).Carrier) (n : Nat)
    (h : limitWord t.val=true) : (freshTermSequence m t n).val=approximant t.val n := by
  simp [freshTermSequence,h]

def freshNumericSequence (m : Nat) (a : OrdinalExpr (freshNotation m)) (n : Nat) :
    OrdinalExpr (freshNotation m) := freshEncode m (freshTermSequence m (freshDecode m a) n)

def freshFundamental (m : Nat) : Capability.Notation.FundamentalSequence
    (freshNotation m).order (fun a => limitWord (freshDecode m a).val=true) where
  sequence := freshNumericSequence m
  below a n h := by
    apply ((freshNumericalIso m).forward.exact _ _).1
    change LT (freshDecode m (freshNumericSequence m a n)).val (freshDecode m a).val
    unfold freshNumericSequence
    rw [freshDecode_encode,freshTermSequence_val _ _ _ h]
    exact (approximant_good (countableFresh m (freshDecode m a)).property h n).2
  increasing a n k h hnk := by
    apply ((freshNumericalIso m).forward.exact _ _).1
    change LT (freshDecode m (freshNumericSequence m a n)).val (freshDecode m (freshNumericSequence m a k)).val
    unfold freshNumericSequence
    rw [freshDecode_encode,freshDecode_encode,freshTermSequence_val _ _ _ h,freshTermSequence_val _ _ _ h]
    exact approximant_increasing _ hnk
  cofinal a b h hlt := by
    refine ⟨code (freshDecode m b).val+1,Or.inr ?_⟩
    apply ((freshNumericalIso m).forward.exact _ _).1
    change LT (freshDecode m b).val
      (freshDecode m (freshNumericSequence m a (code (freshDecode m b).val+1))).val
    unfold freshNumericSequence
    rw [freshDecode_encode,freshTermSequence_val _ _ _ h]
    exact approximant_cofinal (countableFresh m (freshDecode m b)).property
      (((freshNumericalIso m).forward.exact _ _).2 hlt)

def kpKey : AdapterKey := ⟨"KP","classical Bachmann–Howard ψ notation benchmark",none⟩
def kpProfile : Profile kpKey OrdinalNotation := ⟨freshNotation 1⟩

instance kpProvidesWO : Provides kpProfile WellOrderedNotation :=
  provide _ _ (freshEffective 1).toWellOrderedNotation
instance kpProvidesEffective : Provides kpProfile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ (freshEffective 1)
noncomputable instance kpProvidesOrdinalIso : Provides kpProfile
    (fun N => Capability.Notation.OrderIsomorphism N.order (semanticInterval bachmannHoward)) :=
  provide _ _ (freshNumericOrdinalIso 1 (by decide))
def kpFundamentalProfile : Profile kpKey (FundamentalTarget Nat) :=
  ⟨⟨(freshNotation 1).order,fun a => limitWord (freshDecode 1 a).val=true⟩⟩
instance kpProvidesFundamental : Provides kpFundamentalProfile FundamentalDictionary :=
  provide _ _ (freshFundamental 1)

#print axioms freshNumericalIso
#print axioms freshNumericOrdinalIso
#print axioms freshFundamental
#print axioms kpProvidesOrdinalIso
#print axioms kpProvidesEffective
end OrdinalAnalysisAdaptersBuchholzMathlib436
