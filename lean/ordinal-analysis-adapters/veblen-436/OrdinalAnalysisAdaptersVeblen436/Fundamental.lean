import OrdinalAnalysisAdaptersVeblen436.Effective
import OrdinalAnalysis.Autonomous
import VeblenOrdinals.OperationCoding

/-! The Veblen ordinal notation's exact limit predicate, PR fundamental
sequence, and intrinsic Γ₀ stage exhaustion. These are classical notation
capabilities, independent of the object-theoretic ATR₀ calibration theorem. -/
namespace OrdinalAnalysisAdaptersVeblen436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open VeblenNotation VeblenNotation.Coding
open Ordinal Order
open scoped Ordinal
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Graded.PrimitiveDescent.Index

def gammaSequence (a : OrdinalExpr gammaNotation) (n : Nat) : OrdinalExpr gammaNotation :=
  if h : a.val.limitCheck=true then
    ⟨approximant n a.val,(approximant_good a.property h n).1⟩
  else ⟨.zero,trivial⟩

theorem gammaSequence_value (a : OrdinalExpr gammaNotation) (n : Nat)
    (h : a.val.limitCheck=true) :
    (gammaSequence a n).val=approximant n a.val := by simp [gammaSequence,h]; rfl

def gammaFundamental : Capability.Notation.FundamentalSequence gammaNotation.order
    (fun a => a.val.limitCheck=true) where
  sequence := gammaSequence
  below a n h := by
    change (gammaSequence a n).val.value < a.val.value
    rw [gammaSequence_value a n h]
    exact (approximant_good a.property h n).2
  increasing a m n h hmn := by
    change (gammaSequence a m).val.value < (gammaSequence a n).val.value
    rw [gammaSequence_value a m h,gammaSequence_value a n h]
    exact approximant_increasing a.property h hmn
  cofinal a b h hlt := by
    refine ⟨code b.val+1,Or.inr ?_⟩
    change b.val.value < (gammaSequence a (code b.val+1)).val.value
    rw [gammaSequence_value a _ h]
    exact approximant_cofinal b.property a.property h hlt

def gammaFundamentalTarget : FundamentalTarget Raw :=
  ⟨gammaNotation.order,fun a => a.val.limitCheck=true⟩
def gammaFundamentalProfile : Profile atr0Key (FundamentalTarget Raw) :=
  ⟨gammaFundamentalTarget⟩
instance gammaProvidesFundamental : Provides gammaFundamentalProfile FundamentalDictionary :=
  provide _ _ gammaFundamental

def gammaSuccessorOperation : Capability.Notation.NotationOperation gammaNotation.order
    (fun a => a.val.value) (fun a : OrdinalExpr gammaNotation => a.val.value+1)
    (fun _ => True) where
  compute a := some ⟨a.val.succ,Raw.succ_normal a.val a.property⟩
  exactDomain _ := ⟨fun _ => trivial,fun _ => rfl⟩
  exactValue a b h := by
    have he := Option.some.inj h
    subst b
    exact Raw.succ_value a.val

def gammaCut (n : Nat) (a : Raw) : Prop :=
  a.Normal ∧ a.value < (gammaStage n).value

theorem gammaStage_strictMono : StrictMono (fun n => (gammaStage n).value) :=
  strictMono_nat_of_lt_succ gammaStage_step

theorem gammaExhaustion : Capability.Notation.InitialSegmentExhaustion gammaNotation.order gammaCut where
  subset _ _ h := h.1
  nested n m h a ha := ⟨ha.1,ha.2.trans_le (gammaStage_strictMono.monotone h)⟩
  initial n a b ha hb hlt := ⟨ha,hlt.trans hb.2⟩
  exhaustive a ha := by
    obtain ⟨n,h⟩ := gammaStage_cofinal a.value (Raw.value_lt_gamma a)
    exact ⟨n,ha,h⟩

def gammaCutOrder (n : Nat) : OrdinalAnalysis.Order Raw := gammaNotation.order.cut (gammaCut n)
def gammaCutNotation (n : Nat) : OrdinalNotation := OrdinalNotation.ofOrder (gammaCutOrder n)
instance gammaCutWO (n : Nat) : WellOrderedNotation (gammaCutNotation n) where
  irrefl a ha := gammaWellOrdered.irrefl a ha.1
  trans a b c ha hb hc := gammaWellOrdered.trans a b c ha.1 hb.1 hc.1
  total a b ha hb := gammaWellOrdered.total a b ha.1 hb.1
  wf := ⟨InvImage.wf (fun a : (gammaCutOrder n).Carrier => a.val.value) wellFounded_lt⟩

def limitUnary : PR 1 := limitCode
def stageUnary : PR 1 := stageCode
def sequenceUnary : PR 1 :=
  two approximantCode (one first (.proj 0)) (one second (.proj 0))

theorem gammaLimitDenote (a : Raw) :
    abi.denote (serialFast limitUnary) (code a) = if a.limitCheck then 1 else 0 := by
  rw [denote_fastSerial]
  exact limit_exact a

theorem gammaStageDenote (n : Nat) :
    abi.denote (serialFast stageUnary) n = code (gammaStage n) := by
  rw [denote_fastSerial]
  exact stage_exact n

theorem gammaSequenceDenote (n : Nat) (a : OrdinalExpr gammaNotation)
    (h : a.val.limitCheck=true) :
    abi.denote (serialFast sequenceUnary) (Aperture.Batch.encode n (code a.val)) =
      code (gammaFundamental.sequence a n).val := by
  rw [denote_fastSerial]
  unfold sequenceUnary unary
  rw [runTwo,runOne,runOne]
  rw [runFirst,runSecond]
  change test approximantCode (Aperture.Batch.decode (Aperture.Batch.encode n (code a.val))).1 (Aperture.Batch.decode (Aperture.Batch.encode n (code a.val))).2 = _
  rw [Aperture.Batch.decoded]
  change test approximantCode n (code a.val)=code (gammaSequence a n).val
  rw [gammaSequence_value a n h]
  exact (code_read _).symm


def plusUnary : PR 1 :=
  two plusCode (one first (.proj 0)) (one second (.proj 0))

def veblenUnary : PR 1 :=
  two veblenCode (one first (.proj 0)) (one second (.proj 0))

theorem gammaPlusDenote (a b : Raw) :
    abi.denote (serialFast plusUnary) (Aperture.Batch.encode (code a) (code b))=code (a.plus b) := by
  rw [denote_fastSerial]
  unfold unary plusUnary
  rw [runTwo,runOne,runOne,runFirst,runSecond]
  change test plusCode (Aperture.Batch.decode (Aperture.Batch.encode (code a) (code b))).1 (Aperture.Batch.decode (Aperture.Batch.encode (code a) (code b))).2=_
  rw [Aperture.Batch.decoded]
  exact plus_exact a b

theorem gammaVeblenDenote (a b : Raw) :
    abi.denote (serialFast veblenUnary) (Aperture.Batch.encode (code a) (code b))=code (a.applyVeblen b) := by
  rw [denote_fastSerial]
  unfold unary veblenUnary
  rw [runTwo,runOne,runOne,runFirst,runSecond]
  change test veblenCode (Aperture.Batch.decode (Aperture.Batch.encode (code a) (code b))).1 (Aperture.Batch.decode (Aperture.Batch.encode (code a) (code b))).2=_
  rw [Aperture.Batch.decoded]
  exact veblen_exact a b

#print axioms gammaPlusDenote
#print axioms gammaVeblenDenote

#print axioms gammaFundamental
#print axioms gammaExhaustion
#print axioms gammaSuccessorOperation
#print axioms gammaSequenceDenote
end OrdinalAnalysisAdaptersVeblen436
