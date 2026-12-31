import AggregatePaddedCutType
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysis.Capability.Calibration
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
import FiniteOrderAnalysis.Internal.ApertureChecked

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.AggregateCalibration
open NativeLongAsk OrdinalAnalysis NativeLongAsk.HistoricalQuietGraph
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch Aperture.Levels
open Z3Source
open Aperture.Graded.PrimitiveDescent.Index (serial)
open Ordinal
noncomputable section

private theorem exactOfSup {I : Type} (f : I → Ordinal.{0}) (a : Ordinal.{0})
    (h : (⨆ i, f i)=a) : Capability.Calibration.SupremumCalibration (·≤·) f a := by
  constructor
  intro upper
  rw [←h]
  exact ⟨fun h i=>le_trans (Ordinal.le_iSup f i) h, Ordinal.iSup_le⟩

theorem aggregateStageCalibration (g : Nat) :
    Capability.Calibration.SupremumCalibration (·≤·) (stageType (g:=g)) (gradeNorm (g+2)) :=
  exactOfSup _ _ (aggregateGradeNorm g)

def fullRanks (g : Nat) : Ordinal.{0} := orderType (fullOrder g) (fullWF g)

theorem aggregateFullUnionCalibration :
    Capability.Calibration.SupremumCalibration (·≤·) fullRanks (⨆ g : Nat, gradeNorm (g+2)) := by
  apply exactOfSup
  simp only [fullRanks,fullOrderTypeNorm]

theorem aggregateStageUnionCalibration :
    Capability.Calibration.SupremumCalibration (·≤·)
      (fun i : Σ g,Stage g => stageType i.2) (⨆ g : Nat,gradeNorm (g+2)) := by
  constructor
  intro upper
  constructor
  · intro h i
    exact le_trans (stageTypeLe i.2) (le_trans (Ordinal.le_iSup (fun g=>gradeNorm (g+2)) i.1) h)
  · intro h
    apply Ordinal.iSup_le
    intro g
    rw [←aggregateGradeNorm]
    exact Ordinal.iSup_le (fun i=>h ⟨g,i⟩)

def prefixRanks (g n : Nat) : Ordinal.{0} := Ordinal.type (PrefixLT g n)

theorem fullPrefixSup (g : Nat) : (⨆ n : Nat,prefixRanks g n)=fullRanks g := by
  letI := orderWO (fullOrder g) (fullWF g)
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    let e : RelEmbedding (PrefixLT g n) (fullOrder g).lt :=
      ⟨⟨Subtype.val,fun {_ _} h=>Subtype.ext h⟩,fun {_ _}=>Iff.rfl⟩
    exact e.ordinal_type_le
  · change Ordinal.type (fullOrder g).lt≤_
    by_contra! h
    obtain ⟨a,ha⟩ := Ordinal.typein_surj (fullOrder g).lt h
    let n := a.1.down
    let r : PrefixCarrier g n := ⟨a,by omega⟩
    have hcut : ∀ x,(fullOrder g).lt x a→x.1.down≤n := by
      intro x hx
      change PSigma.Lex _ _ x a at hx
      cases hx with
      | left _ _ h=>exact Nat.le_of_lt h
      | right=>exact Nat.le_refl _
    let e : RelIso (fun x y : {x // (fullOrder g).lt x a} => (fullOrder g).lt x.val y.val)
        (fun x y : {x // PrefixLT g n x r} => PrefixLT g n x.val y.val) :=
      ⟨⟨fun x=>⟨⟨x.val,hcut x.val x.property⟩,x.property⟩,fun x=>⟨x.val.val,x.property⟩,
        fun _=>rfl,fun _=>rfl⟩,fun {_ _}=>Iff.rfl⟩
    have hr : Ordinal.typein (fullOrder g).lt a=Ordinal.typein (PrefixLT g n) r := by
      rw [Ordinal.typein,Ordinal.typein]
      exact Ordinal.type_eq.mpr ⟨e⟩
    rw [ha] at hr
    exact (not_lt_of_ge (Ordinal.le_iSup (prefixRanks g) n))
      (hr ▸ Ordinal.typein_lt_type (PrefixLT g n) r)

theorem aggregateFullPrefixCalibration (g : Nat) :
    Capability.Calibration.SupremumCalibration (·≤·) (prefixRanks g) (gradeNorm (g+2)) :=
  exactOfSup _ _ ((fullPrefixSup g).trans (fullOrderTypeNorm g))

def stockNamedBase (k : Nat) : NamedBase where
  name := s!"Z_{k}"
  presentation :=
    { Formula := Fm
      Proof := Pf
      checks := fun p f=>decide (infer (Ctx.empty k) p=some ⟨[],[f]⟩)
      proves := fun p f=>infer (Ctx.empty k) p=some ⟨[],[f]⟩
      checkExact := fun _ _=>⟨of_decide_eq_true,decide_eq_true⟩ }
  implies := Fm.imp

/-- The host order named by the literal binary PR comparison. Every Nat
is legal in the padded presentation. -/
def literalOrder (p : PR 2) : OrdinalAnalysis.Order Nat := ⟨fun _=>True,fun a b=>test p a b=1⟩


/-- The actual standard Stock satisfaction of the literal WO sentence is
equivalent to well-foundedness of exactly its literal relation on all
natural-number names. No soundness or accepted-proof hypothesis occurs
in this meaning theorem. -/
theorem numericalWFMeaning (p : PR 2) :
    Aperture.Model.holds Aperture.Model.initial (Aperture.Bridge.WO (Aperture.Formula.formula p)) ↔
    WellFoundedSpec (literalOrder p) := by
  rw [Aperture.Model.woAgree, Aperture.Formula.wellOrderFormula]
  let R := fun y x : Nat => test p y x=1
  constructor
  · intro h
    have w : WellFounded R := by
      let Bad := {x : Nat // ¬ Acc R x}
      have prev (x : Bad) : ∃ y : Bad,R y.val x.val := by
        by_contra impossible
        apply x.property
        constructor
        intro y hy
        by_contra bad
        exact impossible ⟨⟨y,bad⟩,hy⟩
      constructor
      intro x
      by_contra bad
      let orbit : Nat→Bad := Nat.rec ⟨x,bad⟩ fun _ b=>Classical.choose (prev b)
      obtain ⟨m,fail⟩ := h (fun i=>(orbit i).val)
      exact fail (Classical.choose_spec (prev (orbit m)))
    exact ⟨InvImage.wf Subtype.val w⟩
  · intro h g
    by_contra bad
    have step : ∀ i,test p (g (i+1)) (g i)=1 := by
      intro i
      by_contra e
      exact bad ⟨i,e⟩
    let f : Nat → (literalOrder p).Carrier := fun n=>⟨g n,trivial⟩
    have aux : ∀ a : (literalOrder p).Carrier, ∀ f : Nat → (literalOrder p).Carrier,
      f 0=a → (∀ n,(literalOrder p).lt (f (n+1)) (f n)) → False := by
      intro a
      induction a using h.wf.induction with
      | h a ih =>
        intro f eq steps
        have e : (literalOrder p).lt (f 1) a := eq ▸ steps 0
        exact ih (f 1) e (fun n=>f (n+1)) rfl (fun n=>steps (n+1))
    exact aux (f 0) f rfl step

def certObjectWF {k : Nat} (i : Present k) :
    Capability.Justification.ObjectWF (stockNamedBase k) (literalOrder i.code)
      (Aperture.Model.holds Aperture.Model.initial) (Aperture.Bridge.WO (Aperture.Formula.formula i.code)) where
  meaning := ⟨numericalWFMeaning _⟩
  derivation := ⟨i.proof,decide_eq_true i.checked⟩

def certNotation {k : Nat} (i : Present k) : OrdinalNotation where
  Code := Nat
  order := literalOrder i.code

theorem certNotationWF {k : Nat} (i : Present k) : WellOrderedNotation (certNotation i) where
  irrefl a _ := i.irreflexive a
  trans _a _b _c _ _ _ := i.transitive
  total a b _ _ := i.linear a b
  wf := ⟨InvImage.wf Subtype.val (Aperture.Tier.Source.Target.wellFounded i.toInput)⟩

def packedCompare (p : PR 2) : PR 1 :=
  two p (one first (.proj 0)) (one second (.proj 0))

theorem packedCompareExact (p : PR 2) (n : Nat) :
    unary (packedCompare p) n=test p (decode n).1 (decode n).2 := by
  unfold packedCompare unary
  rw [runTwo,runOne,runFirst,runOne,runSecond]
  rfl

def certDecision {k : Nat} (i : Present k) :
    Capability.Realization.RawArithmeticDecision (certNotation i).order naturalEncoding abi pairDecode where
  legalIndex := serial (constant 1 : PR 1)
  compareIndex := serial (packedCompare i.code)
  legalCheck := check_serial _
  compareCheck := check_serial _
  legalBit n := .inr (by rw [denote_serial];exact runConstant _ _)
  compareBit n := by
    rw [denote_serial,packedCompareExact]
    exact i.binary _ _
  legalExact n := by
    rw [denote_serial]
    simp [rawLegal,naturalEncoding,certNotation,literalOrder,unary,runConstant]
  compareExact n := by
    rw [denote_serial,packedCompareExact]
    simp [pairDecode,decodeFast_eq,rawBefore,naturalEncoding,certNotation,literalOrder]
    cases decode n
    rename_i a b
    simp only [Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a,b,⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩;exact h

@[instance_reducible] def certEffectiveNotation {k : Nat} (i : Present k) :
    EffectiveWellOrderedNotation (certNotation i) abi where
  toWellOrderedNotation := certNotationWF i
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := certDecision i

def stagePresent {g : Nat} (i : Stage g) : Present (g+2) := Classical.choose (stageCertificate i)

theorem stageEffectiveNotation {g : Nat} (i : Stage g) :
    Nonempty (EffectiveWellOrderedNotation (certNotation (stagePresent i)) abi) :=
  ⟨certEffectiveNotation (stagePresent i)⟩

def stageObjectWF {g : Nat} (i : Stage g) :
    Capability.Justification.ObjectWF (stockNamedBase (g+2)) (literalOrder (stagePresent i).code)
      (Aperture.Model.holds Aperture.Model.initial)
      (Aperture.Bridge.WO (Aperture.Formula.formula (stagePresent i).code)) :=
  certObjectWF (stagePresent i)

theorem prefixCutMeaning (g n : Nat) :
    Capability.Justification.FormulaMeaning
      (Aperture.Model.holds Aperture.Model.initial)
      (WO (Aperture.Formula.formula (prefixCutPR g n)))
      (WellFoundedSpec ((Aggregate.order (semanticAlgebra g) OrderFormation.root potentialOrder).cut
        (Aggregate.cutoff (semanticAlgebra g) OrderFormation.root potentialOrder n))) := by
  constructor
  rw [numericalWFMeaning]
  constructor
  · intro h
    have w : WellFounded (CutLT g n) := InvImage.wf (fun r=> (⟨r,trivial⟩ : (literalOrder (prefixCutPR g n)).Carrier)) h.wf
    constructor
    apply Subrelation.wf (r:=InvImage (CutLT g n) (fun a : PrefixCarrier g n=>fullCode g a.val)) _
      (InvImage.wf _ w)
    intro a b h
    exact (exactCutCmp g n a b).mpr h
  · intro h
    have wp : WellFounded (PrefixLT g n) := h.wf
    have wi : WellFounded (RejectLT g n) := InvImage.wf Subtype.val Nat.lt_wfRel.wf
    have ws := Sum.lex_wf wi wp
    let e:=cutSumIso g n
    have wc : WellFounded (CutLT g n) := Subrelation.wf
      (fun h=>e.symm.map_rel_iff.mpr h) (InvImage.wf e.symm ws)
    exact ⟨InvImage.wf Subtype.val wc⟩

def prefixObjectWF (g n : Nat) :
    Capability.Justification.ObjectWF (stockNamedBase (g+2))
      ((Aggregate.order (semanticAlgebra g) OrderFormation.root potentialOrder).cut
        (Aggregate.cutoff (semanticAlgebra g) OrderFormation.root potentialOrder n))
      (Aperture.Model.holds Aperture.Model.initial) (WO (Aperture.Formula.formula (prefixCutPR g n))) where
  meaning := prefixCutMeaning g n
  derivation := ⟨(cutoffPresent g n).proof,decide_eq_true (cutoffPresent g n).checked⟩

def exactPerGradeCuts :
    Aggregate.PerGradeCuts
      (fun g=>Aggregate.order (semanticAlgebra g) OrderFormation.root potentialOrder)
      (fun g=>Aggregate.cutoff (semanticAlgebra g) OrderFormation.root potentialOrder)
      (fun g=>stockNamedBase (g+2))
      (fun _=>Aperture.Model.holds Aperture.Model.initial)
      (fun g n=>WO (Aperture.Formula.formula (prefixCutPR g n))) where
  exhaustion := fullInitialCuts
  cutProof := prefixObjectWF

theorem cutoffEffectiveNotation (g n : Nat) :
    Nonempty (EffectiveWellOrderedNotation (certNotation (cutoffPresent g n)) abi) :=
  ⟨certEffectiveNotation _⟩

theorem paddedPrefixSup (g : Nat) : (⨆ n : Nat,Ordinal.type (CutLT g n))=gradeNorm (g+2) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact Ordinal.le_iSup (fun i : Present (g+2)=>Ordinal.type (presentRelation i)) (cutoffPresent g n)
  · rw [←fullOrderTypeNorm,←show (⨆ n : Nat,prefixRanks g n)=orderType (fullOrder g) (fullWF g) from fullPrefixSup g]
    apply Ordinal.iSup_le
    intro n
    let e : RelEmbedding (PrefixLT g n) (CutLT g n) :=
      ⟨⟨fun a=>fullCode g a.val,fun {_ _} h=>(prefixEmbedding g n).injective h⟩,fun {_ _}=>exactCutCmp g n _ _⟩
    exact le_trans e.ordinal_type_le (Ordinal.le_iSup (fun n=>Ordinal.type (CutLT g n)) n)

theorem aggregatePaddedPrefixCalibration (g : Nat) :
    Capability.Calibration.SupremumCalibration (·≤·)
      (fun n=>Ordinal.type (CutLT g n)) (gradeNorm (g+2)) :=
  exactOfSup _ _ (paddedPrefixSup g)

#print axioms prefixCutMeaning
#print axioms prefixObjectWF
#print axioms exactPerGradeCuts
#print axioms cutoffEffectiveNotation
#print axioms aggregatePaddedPrefixCalibration

#print axioms aggregateStageCalibration
#print axioms fullPrefixSup
#print axioms aggregateFullPrefixCalibration
#print axioms aggregateFullUnionCalibration
#print axioms aggregateStageUnionCalibration
#print axioms stageEffectiveNotation
#print axioms numericalWFMeaning
#print axioms certObjectWF
#print axioms stageObjectWF
end
end NativeLongAsk.OrderSemantic.AggregateCalibration
