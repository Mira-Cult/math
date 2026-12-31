import OrdinalAnalysisAdaptersPA436.EpsilonZero
import PAAnalysis.OrdinalCutoffs

/-! Initial segments of the same PAAnalysis CNF presentation. These
are independently specified notation benchmarks: the typeclass
instances assert order, well-foundedness and a literal PR comparison,
not an unproved proof-theory calibration for a named subsystem. -/
namespace OrdinalAnalysisAdaptersPA436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent.Index

def cutOrder (bound : RawE0) : Order RawE0 where
  legal a := a.isCNF=true ∧ a.ltb bound=true
  before a b := a.ltb b=true

def cutDecision (bound : RawE0) : DecisionOps (cutOrder bound) where
  legalCheck a := a.isCNF && a.ltb bound
  lessCheck := RawE0.ltb
  legalExact _ := by simp [cutOrder]
  lessExact _ _ _ _ := Iff.rfl

def cutNotation (bound : RawE0) : OrdinalNotation :=
  OrdinalNotation.ofOrder (cutOrder bound)

instance cutWellOrdered (bound : RawE0) : WellOrderedNotation (cutNotation bound) where
  irrefl a _ h := Bool.noConfusion ((RawE0.ltb_irrefl (show RawE0 from a)).symm.trans h)
  trans a b c _ _ _ := RawE0.ltb_trans a b c
  total a b ha hb := by
    let x : E0 := ⟨a,ha.1⟩
    let y : E0 := ⟨b,hb.1⟩
    rcases E0.lt_trichotomy x y with lt|eq|gt
    · exact Or.inr (Or.inl lt)
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr (Or.inr gt)
  wf := ⟨InvImage.wf (fun a : (cutOrder bound).Carrier => (⟨a.val,a.property.1⟩ : E0)) E0.wf_lt⟩

def cutStrictUnary (bound : RawE0) : PR 1 :=
  two (cutStrict bound) (one first (.proj 0)) (one second (.proj 0))

theorem cutLegalDenote (bound : RawE0) (n : Nat) :
    abi.denote (serialFast (cutValid bound)) n=
      if (read n).isCNF && (read n).ltb bound then 1 else 0 := by
  rw [denote_fastSerial,numeric_cutValid]

theorem cutStrictDenote (bound : RawE0) (n : Nat) :
    abi.denote (serialFast (cutStrictUnary bound)) n=
      if ((read (Aperture.Batch.decodeFast n).1).isCNF &&
          (read (Aperture.Batch.decodeFast n).1).ltb bound) &&
        ((read (Aperture.Batch.decodeFast n).2).isCNF &&
          (read (Aperture.Batch.decodeFast n).2).ltb bound) &&
        (read (Aperture.Batch.decodeFast n).1).ltb (read (Aperture.Batch.decodeFast n).2) then 1 else 0 := by
  rw [denote_fastSerial]
  unfold unary cutStrictUnary
  rw [runTwo,runOne,runOne]
  change test (cutStrict bound) (unary first n) (unary second n)=_
  rw [runFirst,runSecond,Aperture.Batch.decodeFast_eq,numeric_cutStrict]

def cutRawDecision (bound : RawE0) :
    Capability.Realization.RawArithmeticDecision (cutOrder bound) e0Encoding abi pairDecode where
  legalIndex := serialFast (cutValid bound)
  compareIndex := serialFast (cutStrictUnary bound)
  legalCheck := check_fastSerial (cutValid bound)
  compareCheck := check_fastSerial (cutStrictUnary bound)
  legalBit n := by rw [cutLegalDenote]; split <;> simp
  compareBit n := by rw [cutStrictDenote]; split <;> simp
  legalExact n := by
    rw [cutLegalDenote]
    simp [rawLegal,e0Encoding,cutOrder]
  compareExact n := by
    rw [cutStrictDenote]
    simp only [Bool.and_eq_true,pairDecode,rawBefore,e0Encoding,cutOrder,Option.some.injEq]
    constructor
    · intro h
      have hh : ((read (Aperture.Batch.decodeFast n).1).isCNF=true ∧
          (read (Aperture.Batch.decodeFast n).1).ltb bound=true) ∧
          ((read (Aperture.Batch.decodeFast n).2).isCNF=true ∧
          (read (Aperture.Batch.decodeFast n).2).ltb bound=true) ∧
          (read (Aperture.Batch.decodeFast n).1).ltb (read (Aperture.Batch.decodeFast n).2)=true := by
        simpa [and_assoc] using h
      exact ⟨_,_,rfl,_,_,rfl,rfl,hh.1,hh.2.1,hh.2.2⟩
    · rintro ⟨x,y,hxy,a,b,rfl,rfl,ha,hb,hlt⟩
      have ex := congrArg Prod.fst hxy
      have ey := congrArg Prod.snd hxy
      simp [ex,ey,ha.1,ha.2,hb.1,hb.2,hlt]

instance cutEffective (bound : RawE0) : EffectiveWellOrderedNotation (cutNotation bound) abi where
  toWellOrderedNotation := cutWellOrdered bound
  encoding := e0Encoding
  pairDecoding := pairDecode
  decision := cutRawDecision bound

def omegaOmegaNotation := cutNotation (tower 2)

theorem omegaOmegaLegal (a : RawE0) :
    omegaOmegaNotation.order.legal a ↔ a.isCNF=true ∧ RawE0.allExpBelow (tower 1) a=true := by
  change a.isCNF=true ∧ a.ltb (tower 2)=true ↔ _
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,(below_omegaOmega a ha).mp h⟩
  · rintro ⟨ha,h⟩
    exact ⟨ha,(below_omegaOmega a ha).mpr h⟩

def rca0Key : AdapterKey := ⟨"RCA0","omega^omega CNF notation benchmark",none⟩
def wkl0Key : AdapterKey := ⟨"WKL0","omega^omega CNF notation benchmark",none⟩

def rca0Profile : Profile rca0Key OrdinalNotation := ⟨omegaOmegaNotation⟩
def wkl0Profile : Profile wkl0Key OrdinalNotation := ⟨omegaOmegaNotation⟩

instance rca0ProvidesWO : Provides rca0Profile WellOrderedNotation :=
  provide _ _ (cutWellOrdered (tower 2))
instance rca0ProvidesEffective : Provides rca0Profile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ (cutEffective (tower 2))
instance wkl0ProvidesWO : Provides wkl0Profile WellOrderedNotation :=
  provide _ _ (cutWellOrdered (tower 2))
instance wkl0ProvidesEffective : Provides wkl0Profile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ (cutEffective (tower 2))

/-- Named finite ω-tower family of notation benchmarks. The member at
index n+1 is the conventional tower associated with IΣ_n; the
definition makes no assertion about an IΣ_n proof compiler. -/
def towerKey (n : Nat) : AdapterKey :=
  ⟨"IΣ_" ++ toString n, "finite omega tower CNF notation benchmark",none⟩
def towerProfile (n : Nat) : Profile (towerKey n) OrdinalNotation :=
  ⟨cutNotation (tower (n+1))⟩

instance towerProvidesWO (n : Nat) : Provides (towerProfile n) WellOrderedNotation :=
  provide _ _ (cutWellOrdered (tower (n+1)))
instance towerProvidesEffective (n : Nat) :
    Provides (towerProfile n) (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ (cutEffective (tower (n+1)))

#print axioms cutWellOrdered
#print axioms cutRawDecision
#print axioms cutEffective
#print axioms omegaOmegaLegal
#print axioms rca0ProvidesEffective
#print axioms wkl0ProvidesEffective
#print axioms towerProvidesEffective
end OrdinalAnalysisAdaptersPA436
