import OrdinalAnalysisAdaptersAggregateClock436.ClockEmbedding
import TraversalPaddedOrder
import NativeHistoricalTypedUpper
import TreeOrdinalInterpretation
import FiniteOrderAnalysis.Internal.ApertureBasalComparison

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.AggregateCalibration
open NativeLongAsk OrderFormation OrdinalAnalysis
open NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeQuery.TreeOrdinalInterpretation NativeLongAsk.HistoricalQuietGraph
open Aperture Aperture.Bridge Aperture.Code Aperture.Levels Aperture.Descent
open Z3Source Aperture.Formula Ordinal
noncomputable section

theorem orderWO (A : RelationalOrder.{0}) (h : WellFounded A.lt) : IsWellOrder A.Carrier A.lt where
  wf := h
  trichotomous a b e f := by
    rcases A.total a b with eq|lt|gt
    · exact eq
    · exact (e lt).elim
    · exact (f gt).elim

def orderType (A : RelationalOrder.{0}) (h : WellFounded A.lt) : Ordinal.{0} :=
  letI := orderWO A h
  Ordinal.type A.lt

/-- A stage index is an actual successful synthesis at matching height and
budget, not a proof of a well-order or a roster of accepted proofs. -/
abbrev Stage (g : Nat) := Σ b : Nat, {p : SemanticPotential g OrderFormation.root //
    (semanticAlgebra g).synth b b OrderFormation.root=some p}

def stageType {g : Nat} (i : Stage g) : Ordinal.{0} :=
  orderType (potentialOrder i.2.val) (potentialOrderWF i.2.val)

def aggregateCeiling (g : Nat) : Ordinal.{0} := ⨆ i : Stage g,stageType i

def clockCeiling (g : Nat) : Ordinal.{0} := ⨆ d : Nat, rank (Aperture.Graded.cap g d true)

theorem normClockCeiling (g : Nat) : gradeNorm (g+2)=clockCeiling g := by
  apply le_antisymm
  · unfold gradeNorm
    apply Ordinal.iSup_le
    intro i
    obtain ⟨_,h⟩ := Aperture.Levels.Zero.upper i.toInput (order i) (represents i) true
    have e := mono h
    rw [descentRank,Nat.add_sub_cancel] at e
    exact le_trans e (Ordinal.le_iSup (fun d=>rank (Aperture.Graded.cap g d true)) _)
  · unfold clockCeiling
    apply Ordinal.iSup_le
    intro d
    let i:=FiniteOrderAnalysis.TaggedPresentations.fixedPresent g d (g+2) (Nat.le_refl _)
    have hc := mono (Aperture.Graded.Code.historyStrict g d).1
    rw [descentRank] at hc
    have eq : presentRelation i=(Aperture.Graded.Code.historyOrder g d).lt := by
      funext x y
      apply propext
      change test (Aperture.Graded.Code.program g d) x y=1 ↔ _
      rw [Aperture.Graded.Code.decides]
      split <;> simp_all
    have te : Ordinal.type (Aperture.Graded.Code.historyOrder g d).lt=Ordinal.type (presentRelation i) := by
      apply Ordinal.type_eq.mpr
      refine ⟨⟨Equiv.refl Nat,?_⟩⟩
      intro x y
      change presentRelation i x y ↔ (Aperture.Graded.Code.historyOrder g d).lt x y
      rw [eq]
    rw [te] at hc
    exact le_trans hc (Ordinal.le_iSup (fun i : Present (g+2)=>Ordinal.type (presentRelation i)) i)

/-- Every actual fixed ordinary pure stage has the upper bound furnished
by its very own literal accepted Z_(g+2) numerical well-order presentation. -/
theorem stageCertificateExact {g : Nat} (i : Stage g) : ∃ P : Present (g+2),
    ∃ guard : PR 1, ∃ e : RelEmbedding (potentialOrder i.2.val).lt (presentRelation P),
      ∀ r, unary guard r=1 ↔ ∃ a,e a=r := by
  let p := i.2.val
  obtain ⟨hs,he,hm⟩ := ordinarySemanticStageMeaning i.2.property
  let t := OrderTraversal.traversal (ordinaryWrap p.term)
  let ht := traversalRealizes he
  obtain ⟨proof,hp⟩ := fixedStageStock hs
  rw [NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tmCodeExact] at hp
  let input : Present (g+2) :=
    { code := paddedPositionBefore (code t)
      proof := proof
      checked := hp
      binary := paddedBit hm ht
      irreflexive := fun x hx=>(paddedOrder hm ht).irrefl x ((paddedOrderExact hm ht _ _).mp hx)
      transitive := fun hx hy=>(paddedOrderExact hm ht _ _).mpr
        ((paddedOrder hm ht).trans _ _ _ ((paddedOrderExact hm ht _ _).mp hx) ((paddedOrderExact hm ht _ _).mp hy))
      linear := fun x y=>by
        rcases (paddedOrder hm ht).total x y with eq|h|h
        · exact .inl eq
        · exact .inr (.inl ((paddedOrderExact hm ht _ _).mpr h))
        · exact .inr (.inr ((paddedOrderExact hm ht _ _).mpr h)) }
  let ee:=potentialAddresses p
  let e : RelEmbedding (potentialOrder p).lt (presentRelation input) :=
    ⟨⟨fun x=>canonName hm ht ⟨ee.name x,ee.valid x⟩,fun {a b} h=>ee.injective _ _
      (congrArg Subtype.val (canonNameInjective hm ht _ _ h))⟩,
      fun {a b}=> (canonNameExact hm ht _ _).trans (ee.exact a b)⟩
  refine ⟨input,validPosition (code t),e,?_⟩
  intro r
  constructor
  · intro h
    exact stageValidSurj ht hm r h
  · rintro ⟨x,rfl⟩
    exact validCanon (canonNameSpec hm ht _)

theorem stageCertificate {g : Nat} (i : Stage g) : ∃ P : Present (g+2),
    Nonempty (RelEmbedding (potentialOrder i.2.val).lt (presentRelation P)) := by
  obtain ⟨P,_,e,_⟩ := stageCertificateExact i
  exact ⟨P,⟨e⟩⟩

theorem stageTypeLe {g : Nat} (i : Stage g) : stageType i≤gradeNorm (g+2) := by
  obtain ⟨input,⟨e⟩⟩ := stageCertificate i
  letI := orderWO (potentialOrder i.2.val) (potentialOrderWF i.2.val)
  have hl : stageType i≤Ordinal.type (presentRelation input) := e.ordinal_type_le
  exact le_trans hl (Ordinal.le_iSup (fun i : Present (g+2)=>Ordinal.type (presentRelation i)) input)

/-- Actual fixed-width clock history order embeds in a genuinely synthesized
pure stage's order, giving the lower bound to its order type. -/
theorem fixedClockLeStage (g d : Nat) :
    ∃ i : Stage g, Ordinal.type (Aperture.Graded.Code.historyOrder g d).lt≤stageType i := by
  obtain ⟨b,p,hp,f,hinj,hvalid,hcomp⟩ := fixedClockAggregateEmbedding g d
  let ee := potentialAddresses p
  have ex : ∀ n,∃ x : (potentialOrder p).Carrier,ee.name x=f n :=
    fun n=>ee.complete (f n) (hvalid n)
  let nm := fun n=>Classical.choose (ex n)
  have eq : ∀ n,ee.name (nm n)=f n := fun n=>Classical.choose_spec (ex n)
  let e : RelEmbedding (Aperture.Graded.Code.historyOrder g d).lt (potentialOrder p).lt :=
    ⟨⟨nm,fun {a b} h=>hinj ((eq a).symm.trans ((congrArg ee.name h).trans (eq b)))⟩,fun {a b}=>by
      rw [←ee.exact]
      change Address.before (ee.name (nm a)) (ee.name (nm b))=true ↔ _
      rw [eq,eq,hcomp]
      rfl⟩
  letI := orderWO (potentialOrder p) (potentialOrderWF p)
  exact ⟨⟨b,⟨p,hp⟩⟩,e.ordinal_type_le⟩

theorem aggregateGradeExact (g : Nat) : aggregateCeiling g=clockCeiling g := by
  apply le_antisymm
  · rw [←normClockCeiling]
    apply Ordinal.iSup_le
    exact stageTypeLe
  · unfold clockCeiling
    apply Ordinal.iSup_le
    intro d
    obtain ⟨i,hi⟩ := fixedClockLeStage g d
    have h := mono (Aperture.Graded.Code.historyStrict g d).1
    rw [descentRank] at h
    exact le_trans h (le_trans hi (Ordinal.le_iSup (fun i : Stage g=>stageType i) i))

theorem aggregateGradeNorm (g : Nat) : aggregateCeiling g=gradeNorm (g+2) :=
  (aggregateGradeExact g).trans (normClockCeiling g).symm

def aggregateUnion : Ordinal.{0} := ⨆ g : Nat,aggregateCeiling g

theorem aggregateUnionExact :
    aggregateUnion=(⨆ g : Nat,⨆ d : Nat,rank (Aperture.Graded.cap g d true)) := by
  unfold aggregateUnion
  simp only [aggregateGradeExact,clockCeiling]

theorem aggregateUnionNorm : aggregateUnion=(⨆ g : Nat,gradeNorm (g+2)) := by
  unfold aggregateUnion
  simp only [aggregateGradeNorm]

#print axioms normClockCeiling
#print axioms stageCertificateExact
#print axioms stageTypeLe
#print axioms fixedClockLeStage
#print axioms aggregateGradeExact
#print axioms aggregateUnionExact
#print axioms aggregateUnionNorm
end
end NativeLongAsk.OrderSemantic.AggregateCalibration
