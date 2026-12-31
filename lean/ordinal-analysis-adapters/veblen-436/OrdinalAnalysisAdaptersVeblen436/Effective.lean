import OrdinalAnalysisAdaptersVeblen436.Notation
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
import VeblenOrdinals.RawCoding

/-! Actual all-input primitive-recursive realization of the independent
Γ₀ notation. No new ATR₀ proof-theory calibration is asserted. -/
namespace OrdinalAnalysisAdaptersVeblen436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open VeblenNotation VeblenNotation.Coding
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent.Index

def gammaEncoding : CodeEncoding Raw where
  encode := code
  decode n := some (read n)
  decodeEncode a := congrArg some (read_code a)
  canonical n a h := by rw [←Option.some.inj h,code_read]

def strictUnary : PR 1 := two strictCode (one first (.proj 0)) (one second (.proj 0))

theorem legalDenote (n : Nat) :
    abi.denote (serialFast validCode) n=if (read n).normalCheck then 1 else 0 := by
  rw [denote_fastSerial,numeric_valid]

theorem strictDenote (n : Nat) :
    abi.denote (serialFast strictUnary) n=
      if (read (Aperture.Batch.decodeFast n).1).normalCheck &&
        (read (Aperture.Batch.decodeFast n).2).normalCheck &&
        ((read (Aperture.Batch.decodeFast n).1).compare (read (Aperture.Batch.decodeFast n).2) == .lt) then 1 else 0 := by
  rw [denote_fastSerial]
  unfold unary strictUnary
  rw [runTwo,runOne,runOne]
  change test strictCode (unary first n) (unary second n)=_
  rw [runFirst,runSecond,Aperture.Batch.decodeFast_eq,numeric_strict]

def gammaRawDecision :
    Capability.Realization.RawArithmeticDecision gammaNotation.order gammaEncoding abi pairDecode where
  legalIndex := serialFast validCode
  compareIndex := serialFast strictUnary
  legalCheck := check_fastSerial validCode
  compareCheck := check_fastSerial strictUnary
  legalBit n := by rw [legalDenote]; split <;> simp
  compareBit n := by rw [strictDenote]; split <;> simp
  legalExact n := by
    rw [legalDenote]
    simp [rawLegal,gammaEncoding,gammaNotation,Raw.normalCheck_exact]
  compareExact n := by
    rw [strictDenote]
    simp only [Bool.and_eq_true,pairDecode,rawBefore,gammaEncoding,Option.some.injEq]
    constructor
    · intro h
      have hh : (read (Aperture.Batch.decodeFast n).1).normalCheck=true ∧
          (read (Aperture.Batch.decodeFast n).2).normalCheck=true ∧
          (read (Aperture.Batch.decodeFast n).1).compare (read (Aperture.Batch.decodeFast n).2)=.lt := by
        simpa [and_assoc] using h
      let a := read (Aperture.Batch.decodeFast n).1
      let b := read (Aperture.Batch.decodeFast n).2
      have ha := (Raw.normalCheck_exact a).mp hh.1
      have hb := (Raw.normalCheck_exact b).mp hh.2.1
      have hlt := (gammaDecision.lessExact a b ha hb).mp (by
        change (a.compare b == .lt)=true
        exact beq_iff_eq.mpr hh.2.2)
      exact ⟨_,_,rfl,a,b,rfl,rfl,ha,hb,hlt⟩
    · rintro ⟨x,y,hxy,a,b,heA,heB,ha,hb,hlt⟩
      have ea := Option.some.inj heA
      have eb := Option.some.inj heB
      subst a b
      have ex := congrArg Prod.fst hxy
      have ey := congrArg Prod.snd hxy
      have hA := (Raw.normalCheck_exact (read x)).mpr ha
      have hB := (Raw.normalCheck_exact (read y)).mpr hb
      have hC := (gammaDecision.lessExact (read x) (read y) ha hb).mpr hlt
      change ((read x).compare (read y) == .lt)=true at hC
      simp [ex,ey,hA,hB,hC]

instance gammaEffective : EffectiveWellOrderedNotation gammaNotation abi where
  toWellOrderedNotation := gammaWellOrdered
  encoding := gammaEncoding
  pairDecoding := pairDecode
  decision := gammaRawDecision

instance atr0ProvidesEffective : Provides atr0Profile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ gammaEffective

#print axioms gammaRawDecision
#print axioms gammaEffective
#print axioms atr0ProvidesEffective
end OrdinalAnalysisAdaptersVeblen436
