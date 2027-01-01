import OpenAggregateNumericBH
import OpenAggregateCalibration

/-! Transfer the already proved exact lower calibration to the actual
primitive-recursive ordinary numerical notation, by the exact
initial-interval isomorphism. This is a host order-type statement;
the same-grade object-source upper remains a separate proof. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderFormation
open NativeLongAsk.OrderSemantic.AggregateCalibration
open OrdinalAnalysis.OrdinaryBH.TraceIndexed
open Aperture.Levels Ordinal NativeLongAsk.HistoricalQuietGraph
noncomputable section

def numericOrdinaryIso (g n : Nat) :
    RelIso (numericHostOrder g n).lt (ordinaryNotation.{0} g n).lt :=
  (numericOriginalIso.{0} g n).trans
    (canonicalIso (alphabet g n) (ordinaryCollapse g n)
      ((prefixSpec g n).preserves.wf _ OrdinalAnalysis.OrdinaryBH.omegaOneWF)).symm

theorem numericNotationWO (g n : Nat) : IsWellOrder (numericHostOrder g n).Carrier (numericHostOrder g n).lt where
  wf:=numericWF g n
  trichotomous a b h h' := by
    let e:=numericOrdinaryIso g n
    exact e.injective ((ordinaryNotationWO g n).trichotomous (e a) (e b)
      (fun ha=>h (e.map_rel_iff.mp ha)) (fun hb=>h' (e.map_rel_iff.mp hb)))

def numericStageType (g n : Nat) : Ordinal.{0} :=
  letI:=numericNotationWO g n
  Ordinal.type (numericHostOrder g n).lt

theorem numericStageTypeExact (g n : Nat) : numericStageType g n=ordinaryStageType g n := by
  unfold numericStageType ordinaryStageType
  letI:=numericNotationWO g n
  letI:=ordinaryNotationWO g n
  exact (numericOrdinaryIso g n).ordinalType_congr

theorem numericCofinalLower (g : Nat) :
    gradeNorm (g+2)≤⨆ n,numericStageType g n := by
  simp only [numericStageTypeExact]
  exact ordinaryCofinalLower g

#print axioms numericStageTypeExact
#print axioms numericCofinalLower
end
end NativeLongAsk.OrderSemantic.OpenAggregate
