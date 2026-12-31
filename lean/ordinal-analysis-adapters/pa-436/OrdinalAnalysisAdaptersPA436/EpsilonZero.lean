import PAAnalysis.OrdinalCoding
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysis.Adapters
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

/-! The actual PAAnalysis Cantor-normal-form syntax below epsilon_0,
with its checked strict order, well-foundedness, and literal
primitive-recursive decision. This is a notation capability; it makes
no additional claim about a particular PA proof compiler. -/
namespace OrdinalAnalysisAdaptersPA436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent.Index

def e0Order : Order RawE0 where
  legal a := a.isCNF=true
  before a b := a.ltb b=true

def e0Decision : DecisionOps e0Order where
  legalCheck := RawE0.isCNF
  lessCheck := RawE0.ltb
  legalExact _ := Iff.rfl
  lessExact _ _ _ _ := Iff.rfl

def e0Notation : OrdinalNotation := OrdinalNotation.ofOrder e0Order

instance e0WellOrdered : WellOrderedNotation e0Notation where
  irrefl a _ h := Bool.noConfusion ((RawE0.ltb_irrefl (show RawE0 from a)).symm.trans h)
  trans a b c _ _ _ := RawE0.ltb_trans a b c
  total a b ha hb := by
    let x : E0 := ⟨a,ha⟩
    let y : E0 := ⟨b,hb⟩
    rcases E0.lt_trichotomy x y with lt|eq|gt
    · exact Or.inr (Or.inl lt)
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr (Or.inr gt)
  wf := ⟨E0.wf_lt⟩

def e0Encoding : CodeEncoding RawE0 where
  encode := code
  decode n := some (read n)
  decodeEncode a := congrArg some (read_code a)
  canonical n a h := by rw [←Option.some.inj h,code_read]

def strictUnary : PR 1 := two strictCode (one first (.proj 0)) (one second (.proj 0))

theorem legalDenote (n : Nat) :
    abi.denote (serialFast validCode) n=if (read n).isCNF then 1 else 0 := by
  rw [denote_fastSerial,numeric_valid]

theorem strictDenote (n : Nat) :
    abi.denote (serialFast strictUnary) n=
      if (read (Aperture.Batch.decodeFast n).1).isCNF &&
        (read (Aperture.Batch.decodeFast n).2).isCNF &&
        (read (Aperture.Batch.decodeFast n).1).ltb (read (Aperture.Batch.decodeFast n).2) then 1 else 0 := by
  rw [denote_fastSerial]
  unfold unary strictUnary
  rw [runTwo,runOne,runOne]
  change test strictCode (unary first n) (unary second n)=_
  rw [runFirst,runSecond, Aperture.Batch.decodeFast_eq,numeric_strict]

def e0RawDecision :
    Capability.Realization.RawArithmeticDecision e0Order e0Encoding abi pairDecode where
  legalIndex := serialFast validCode
  compareIndex := serialFast strictUnary
  legalCheck := check_fastSerial validCode
  compareCheck := check_fastSerial strictUnary
  legalBit n := by rw [legalDenote]; split <;> simp
  compareBit n := by rw [strictDenote]; split <;> simp
  legalExact n := by
    rw [legalDenote]
    simp [rawLegal,e0Encoding,e0Order]
  compareExact n := by
    rw [strictDenote]
    simp only [Bool.and_eq_true,pairDecode,rawBefore,e0Encoding,e0Order,Option.some.injEq]
    constructor
    · intro h
      have hh : (read (Aperture.Batch.decodeFast n).1).isCNF=true ∧
          (read (Aperture.Batch.decodeFast n).2).isCNF=true ∧
          (read (Aperture.Batch.decodeFast n).1).ltb (read (Aperture.Batch.decodeFast n).2)=true := by
        simpa using h
      exact ⟨_,_,rfl,_,_,rfl,rfl,hh.1,hh.2.1,hh.2.2⟩
    · rintro ⟨x,y,hxy,a,b,rfl,rfl,ha,hb,hlt⟩
      have ex := congrArg Prod.fst hxy
      have ey := congrArg Prod.snd hxy
      simp [ex,ey,ha,hb,hlt]

instance e0Effective : EffectiveWellOrderedNotation e0Notation abi where
  toWellOrderedNotation := e0WellOrdered
  encoding := e0Encoding
  pairDecoding := pairDecode
  decision := e0RawDecision

def e0Key : AdapterKey := ⟨"PA","classical-cnf-epsilon-zero",none⟩
def e0Profile : Profile e0Key OrdinalNotation := ⟨e0Notation⟩
instance e0ProvidesWO : Provides e0Profile WellOrderedNotation := provide _ _ e0WellOrdered
instance e0ProvidesEffective : Provides e0Profile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ e0Effective

/-- ACA₀ shares the classical ε₀ notation benchmark, but selects
    a distinct theory profile. No proof-transfer result is inferred
    solely from the common notation. -/
def aca0Key : AdapterKey := ⟨"ACA0","classical-cnf-epsilon-zero",none⟩
def aca0Profile : Profile aca0Key OrdinalNotation := ⟨e0Notation⟩
instance aca0ProvidesWO : Provides aca0Profile WellOrderedNotation := provide _ _ e0WellOrdered
instance aca0ProvidesEffective : Provides aca0Profile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ e0Effective

#print axioms aca0ProvidesEffective

#print axioms e0WellOrdered
#print axioms e0RawDecision
#print axioms e0Effective
#print axioms e0ProvidesWO
#print axioms e0ProvidesEffective
end OrdinalAnalysisAdaptersPA436
