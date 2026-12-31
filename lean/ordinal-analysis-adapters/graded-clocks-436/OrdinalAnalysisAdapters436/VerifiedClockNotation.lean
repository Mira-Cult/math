import OrdinalAnalysisAdapters436.GradedClocks
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysis.Adapters
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

/-! Concrete well-ordered physical-clock histories and the literal
rootless order including its padded invalid initial segment.  -/
namespace OrdinalAnalysisAdapters436.VerifiedClocks
open Aperture.Bridge Aperture.Code Aperture.Graded
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdapters.GradedClocks
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

noncomputable def historyNotation : OrdinalNotation :=
  OrdinalNotation.ofOrder literalHistories

noncomputable def paddedNotation : OrdinalNotation :=
  OrdinalNotation.ofOrder literalAll

instance historyWellOrdered : WellOrderedNotation historyNotation where
  irrefl a _ := Wide.literalOrder.irrefl a
  trans _ _ _ _ _ _ := Wide.literalOrder.trans
  total a b _ _ := Wide.literalOrder.total a b
  wf := literalHistories_wf

instance paddedWellOrdered : WellOrderedNotation paddedNotation where
  irrefl a _ := Wide.literalOrder.irrefl a
  trans _ _ _ _ _ _ := Wide.literalOrder.trans
  total a b _ _ := Wide.literalOrder.total a b
  wf := literalAll_wf

/-- Existing literal comparator with invalid arguments rejected, for
the typed-history carrier (the existing literalAll retains the padded
invalid codes deliberately). -/
def historyStrict : PR 2 :=
  chooseZero (one Wide.literalValid (.proj 0)) .zero
    (chooseZero (one Wide.literalValid (.proj 1)) .zero (two Wide.literal (.proj 0) (.proj 1)))

theorem historyStrict_exact (a b : Nat) :
    test historyStrict a b =
      if (unary Wide.literalValid a=1 ∧ unary Wide.literalValid b=1 ∧ Wide.literalOrder.lt a b) then 1 else 0 := by
  unfold test historyStrict
  simp only [runChoose,runOne,runTwo,PR.eval,cons,Fin.cases_zero,
    show (1:Fin 2)=Fin.succ 0 from rfl,Fin.cases_succ,Wide.literalValidEq,Wide.literalSpec]
  cases ha : Aperture.KB.valid (capOmega true) (Aperture.KB.unpack (a+1)) <;>
    cases hb : Aperture.KB.valid (capOmega true) (Aperture.KB.unpack (b+1)) <;>
    by_cases hc : Wide.literalOrder.lt a b <;> simp_all

def unaryPair (p : PR 2) : PR 1 := two p (one first (.proj 0)) (one second (.proj 0))

theorem unaryPair_denote (p : PR 2) (n : Nat) :
    abi.denote (serialFast (unaryPair p)) n =
      test p (Aperture.Batch.decodeFast n).1 (Aperture.Batch.decodeFast n).2 := by
  rw [denote_fastSerial]
  unfold unaryPair unary
  rw [runTwo,runOne,runOne]
  change test p (unary first n) (unary second n)=_
  rw [runFirst,runSecond,Aperture.Batch.decodeFast_eq]

def historyRawDecision :
    Capability.Realization.RawArithmeticDecision literalHistories naturalEncoding abi pairDecode where
  legalIndex := serialFast Wide.literalValid
  compareIndex := serialFast (unaryPair historyStrict)
  legalCheck := check_fastSerial _
  compareCheck := check_fastSerial _
  legalBit n := by rw [denote_fastSerial,Wide.literalValidEq]; split <;> simp
  compareBit n := by rw [unaryPair_denote,historyStrict_exact]; split <;> simp
  legalExact n := by
    rw [denote_fastSerial,Wide.literalValidEq]
    simp [rawLegal,naturalEncoding,literalHistories]
  compareExact n := by
    rw [unaryPair_denote,historyStrict_exact,Wide.literalValidEq,Wide.literalValidEq]
    simp only [pairDecode,Option.some.injEq,naturalEncoding,rawBefore,literalHistories]
    constructor
    · intro h
      have hh : Aperture.KB.valid (capOmega true) (Aperture.KB.unpack ((Aperture.Batch.decodeFast n).1+1))=true ∧
          Aperture.KB.valid (capOmega true) (Aperture.KB.unpack ((Aperture.Batch.decodeFast n).2+1))=true ∧
          Wide.literalOrder.lt (Aperture.Batch.decodeFast n).1 (Aperture.Batch.decodeFast n).2 := by simpa using h
      exact ⟨_,_,rfl,_,_,rfl,rfl,hh.1,hh.2.1,hh.2.2⟩
    · rintro ⟨a,b,hab,c,d,rfl,rfl,ha,hb,h⟩
      have ex := congrArg Prod.fst hab
      have ey := congrArg Prod.snd hab
      simp [ex,ey,ha,hb,h]

def paddedRawDecision :
    Capability.Realization.RawArithmeticDecision literalAll naturalEncoding abi pairDecode where
  legalIndex := serialFast (constant 1)
  compareIndex := serialFast (unaryPair Wide.literal)
  legalCheck := check_fastSerial _
  compareCheck := check_fastSerial _
  legalBit n := by rw [denote_fastSerial]; exact Or.inr rfl
  compareBit n := by rw [unaryPair_denote,Wide.literalSpec]; split <;> simp
  legalExact n := by rw [denote_fastSerial]; simp [rawLegal,naturalEncoding,literalAll,unary,runConstant]
  compareExact n := by
    rw [unaryPair_denote,Wide.literalSpec]
    simp only [pairDecode,Option.some.injEq,naturalEncoding,rawBefore,literalAll,true_and]
    constructor
    · intro h
      have hh : Wide.literalOrder.lt (Aperture.Batch.decodeFast n).1 (Aperture.Batch.decodeFast n).2 := by simpa using h
      exact ⟨_,_,rfl,_,_,rfl,rfl,hh⟩
    · rintro ⟨a,b,hab,c,d,rfl,rfl,h⟩
      have ex := congrArg Prod.fst hab
      have ey := congrArg Prod.snd hab
      simp [ex,ey,h]

noncomputable instance historyEffective : EffectiveWellOrderedNotation historyNotation abi where
  toWellOrderedNotation := historyWellOrdered
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := historyRawDecision

noncomputable instance paddedEffective : EffectiveWellOrderedNotation paddedNotation abi where
  toWellOrderedNotation := paddedWellOrdered
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := paddedRawDecision

def historyKey : AdapterKey := ⟨"finite-order arithmetic","physical clock legal histories",none⟩
def paddedKey : AdapterKey := ⟨"finite-order arithmetic","physical clock rootless padded order",none⟩
noncomputable def historyProfile : Profile historyKey OrdinalNotation := ⟨historyNotation⟩
noncomputable def paddedProfile : Profile paddedKey OrdinalNotation := ⟨paddedNotation⟩

noncomputable instance historyProvidesWO : Provides historyProfile WellOrderedNotation := provide _ _ historyWellOrdered
noncomputable instance historyProvidesEffective :
    Provides historyProfile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ historyEffective
noncomputable instance paddedProvidesWO : Provides paddedProfile WellOrderedNotation := provide _ _ paddedWellOrdered
noncomputable instance paddedProvidesEffective :
    Provides paddedProfile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ paddedEffective

#print axioms historyWellOrdered
#print axioms historyEffective
#print axioms paddedEffective
end OrdinalAnalysisAdapters436.VerifiedClocks
