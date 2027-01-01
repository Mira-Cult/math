import OrdinalAnalysisAdaptersTraceBenchmark436.EffectiveOpenStage
import OrdinalAnalysisAdaptersAggregateClock436.ClockAcceptedSource
import AggregateCalibration
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderFormation
open NativeLongAsk.OrderSemantic.AggregateCalibration
open OrdinalAnalysis.OrdinaryBH.TraceIndexed
open Ordinal

theorem chosenClockPotentialSome (g d : Nat) : ((semanticAlgebra g).synth (chosenClockStage g d) (chosenClockStage g d) root).isSome=true :=
  ((semanticAlgebra g).present_iff _ _ _).mpr ⟨chosenClockDerivation g d⟩

def chosenClockPotential (g d : Nat) : SemanticPotential g root :=
  ((semanticAlgebra g).synth (chosenClockStage g d) (chosenClockStage g d) root).get (chosenClockPotentialSome g d)

theorem chosenClockPotentialExact (g d : Nat) :
    (semanticAlgebra g).synth (chosenClockStage g d) (chosenClockStage g d) root=some (chosenClockPotential g d) :=
  (Option.some_get _).symm

noncomputable section

theorem chosenClockPotentialBound (g d : Nat) :
    Ordinal.type (Aperture.Graded.Code.historyOrder g d).lt ≤
      orderType (potentialOrder (chosenClockPotential g d)) (potentialOrderWF _) := by
  let b:=chosenClockStage g d
  let z : Aggregate.Derivation (formation g) b b root := chosenClockDerivation g d
  let p:=chosenClockPotential g d
  let source:= (semanticAlgebra g).evaluateTree z.tree
  have h := (semanticAlgebra g).dominate b z
  rw [chosenClockPotentialExact g d] at h
  have he := (semanticAlgebra g).evaluate_tree b z
  have hm : Majorizes root source.term p.term := by
    change Majorizes root ((semanticAlgebra g).evaluateTree z.tree).term p.term
    rw [←he]
    exact h.down
  obtain ⟨e⟩:=rootEmbedding source p hm
  let e' := addressEmbedding (sourceAddresses source) (potentialAddresses p) e
  let x : Nat → (sourceAddresses source).order.Carrier := fun n=>
    ⟨paddedHistoryAddress (Aperture.Graded.cap g d true) n,chosenClockDerivationAdmits g d n⟩
  let f := fun n=>(e'.embed (x n)).val
  have hi : Function.Injective f := by
    intro i j hij
    exact paddedHistoryInjective _ (congrArg Subtype.val (e'.injective _ _ (Subtype.ext hij)))
  have hc : ∀ i j,Address.before (f i) (f j)=Aperture.KB.earlier (Aperture.Graded.cap g d true) i j := by
    intro i j
    have hr := e'.exact (x i) (x j)
    change Address.before (f i) (f j)=true ↔ Address.before (paddedHistoryAddress _ i) (paddedHistoryAddress _ j)=true at hr
    rw [paddedHistoryBefore] at hr
    cases ha : Address.before (f i) (f j) <;> cases hb : Aperture.KB.earlier (Aperture.Graded.cap g d true) i j <;> simp_all
  let ee := potentialAddresses p
  have ex : ∀ n,∃ x : (potentialOrder p).Carrier,ee.name x=f n :=
    fun n=>ee.complete (f n) (e'.embed (x n)).property
  let nm := fun n=>Classical.choose (ex n)
  have eq : ∀ n,ee.name (nm n)=f n := fun n=>Classical.choose_spec (ex n)
  let E : RelEmbedding (Aperture.Graded.Code.historyOrder g d).lt (potentialOrder p).lt :=
    ⟨⟨nm,fun {a b} h=>hi ((eq a).symm.trans ((congrArg ee.name h).trans (eq b)))⟩,fun {a b}=>by
      rw [←ee.exact]
      change Address.before (ee.name (nm a)) (ee.name (nm b))=true ↔ _
      rw [eq,eq,hc]
      rfl⟩
  letI := orderWO (potentialOrder p) (potentialOrderWF p)
  exact E.ordinal_type_le

end

def chosenTraceStage (g d : Nat) : Nat := closedToOpenStage (chosenClockPotential g d) (chosenClockPotentialExact g d)

noncomputable section

theorem chosenClockIntoTrace (g d : Nat) :
    Ordinal.type (Aperture.Graded.Code.historyOrder g d).lt ≤ ordinaryStageType g (chosenTraceStage g d) := by
  let p := chosenClockPotential g d
  let n := chosenTraceStage g d
  obtain ⟨e⟩:=closedToOpenStageEmbedding (chosenClockPotentialExact g d)
  let f:=stagePrefix g n 0
  let l:=liftPrefix g n 0
  let c:=ordinaryConstantEmbedding.{0} g n
  letI := orderWO (potentialOrder p) (potentialOrderWF p)
  letI := ordinaryNotationWO g n
  let E : RelEmbedding (potentialOrder p).lt (ordinaryNotation.{0} g n).lt :=
    ⟨⟨fun x=>c.embed (l.embed (f.embed (e.embed x))),fun {x y} he=>e.injective _ _ (f.injective _ _ (l.injective _ _ (c.injective _ _ he)))⟩,
      fun {x y}=>(c.exact _ _).trans ((l.exact _ _).trans ((f.exact _ _).trans (e.exact _ _)))⟩
  exact le_trans (chosenClockPotentialBound g d) E.ordinal_type_le

#print axioms chosenClockPotentialBound
#print axioms chosenTraceStage
#print axioms chosenClockIntoTrace
end
end NativeLongAsk.OrderSemantic.OpenAggregate
