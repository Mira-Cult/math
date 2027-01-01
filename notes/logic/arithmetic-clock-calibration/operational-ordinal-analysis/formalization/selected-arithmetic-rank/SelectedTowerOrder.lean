import SelectedReaderRank
import SelectedACAAdmission

/-! Exact lower and upper in one source environment: the original
accepted ACA proof compiler, not an abstract rank family. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace SelectedArithmetic
open Aperture Aperture.Bridge Aperture.Tier.Native.Ask
open Aperture.Pure.Online Subclock.FiniteType.Extract NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open Z3Source
attribute [local instance] Classical.propDecidable

noncomputable def towerOriginalOrder (j:Nat):Descent.Order where
  lt:=towerLT j
  test:=Classical.decRel _
  irrefl:=fun x h=>lt_irrefl _ ((towerLabelExact j x x).mp h)
  trans:=fun {a b c} h k=>(towerLabelExact j a c).mpr (((towerLabelExact j a b).mp h).trans ((towerLabelExact j b c).mp k))
  total:=fun a b=>by
    rcases lt_trichotomy (towerLabel j a) (towerLabel j b) with h|h|h
    · exact Or.inr (Or.inl ((towerLabelExact j a b).mpr h))
    · exact Or.inl (towerLabelInjective j h)
    · exact Or.inr (Or.inr ((towerLabelExact j b a).mpr h))
  wf:=(towerWO j).wf

theorem towerOriginalExact (j a b:Nat):test (towerComparator j) a b=1↔(towerOriginalOrder j).lt a b:=by
  change test (towerComparator j) a b=1↔towerLT j a b
  rw [towerComparatorExact]
  by_cases h:towerLT j a b <;> simp [h]

#print axioms towerOriginalOrder
#print axioms towerOriginalExact
end SelectedArithmetic
