import OrdinalAnalysis.NormalEnvelope
import OpenAggregateCalibration
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderFormation
open NativeLongAsk.OrderSemantic.AggregateCalibration
open Aperture.Levels Ordinal NativeLongAsk.HistoricalQuietGraph
noncomputable section

def normalStage (g n:Nat):OrderFunctor.{0}:=
  NormalEnvelope.functor (prefixFunctor.{0} g n)

def normalStageSpec (g n:Nat):Capability.Operator.DilatorSpec (normalStage g n):=
  NormalEnvelope.spec (prefixSpec g n)

theorem normalStageCut (g n:Nat):
    Capability.Operator.NormalSupportCut (normalStage g n) (normalStageSpec g n).support
      (NormalEnvelope.marker (prefixFunctor g n)):=
  NormalEnvelope.normal (prefixSpec g n)

def normalAtOneType (g n:Nat):Ordinal.{0}:=
  letI:=orderWO ((normalStage g n).obj RelationalOrder.singleton)
    ((normalStageSpec g n).preserves.wf _ RelationalOrder.singleton_wf)
  Ordinal.type ((normalStage g n).obj RelationalOrder.singleton).lt

theorem normalStageLower (g:Nat):gradeNorm (g+2)≤⨆ n,normalAtOneType g n:=by
  rw [←aggregateGradeNorm]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n,⟨e⟩⟩:=closedStageIntoOpen i.2.property
  let f:=e.comp (stagePrefix g n 0)
  let E:=f.comp (NormalEnvelope.embedAtOne (prefixFunctor g n))
  letI:=orderWO (potentialOrder i.2.val) (potentialOrderWF i.2.val)
  letI:=orderWO ((normalStage g n).obj RelationalOrder.singleton)
    ((normalStageSpec g n).preserves.wf _ RelationalOrder.singleton_wf)
  let C : RelEmbedding (potentialOrder i.2.val).lt ((normalStage g n).obj RelationalOrder.singleton).lt:=
    ⟨⟨E.embed,fun {_ _} h=>E.injective _ _ h⟩,fun {_ _}=>E.exact _ _⟩
  exact le_trans C.ordinal_type_le (Ordinal.le_iSup (normalAtOneType g) n)

#print axioms normalStageCut
#print axioms normalStageLower
end
end NativeLongAsk.OrderSemantic.OpenAggregate
