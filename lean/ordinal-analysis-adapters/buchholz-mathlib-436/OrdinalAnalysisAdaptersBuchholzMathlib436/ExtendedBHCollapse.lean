import OrdinalAnalysisAdaptersBuchholzMathlib436.UFunctor
import OrdinalAnalysisAdaptersBuchholzMathlib436.UDilatorTail
import OrdinalAnalysis.OrdinaryBH
set_option autoImplicit false
namespace OrdinalAnalysis.BuchholzTail
open Ordinal Set
open ClassicalBuchholz.URemainder OrdinalAnalysis.CountableCollapse
open ParameterFreeReaders.Buchholz.Relative
open scoped Ordinal Cardinal
noncomputable section

def translate (F : OrderFunctor.{0}) :
    Extended ambientOrd.lt (F.obj ambientOrd).Carrier →
    ELabel (ω₁:Ordinal.{0}) (F.obj ambientOrd).Carrier
  | .prefix a=>.prefix (mapLabel (Ordinal.ToType.mk.symm) (fun _ _ h=>Ordinal.ToType.mk.symm.lt_iff_lt.mpr h) a)
  | .separator=>.separator
  | .tail t=>.tail t

theorem translateSupport (F : OrderFunctor.{0}) (S : Capability.Operator.FiniteSupport F)
    (a : Extended ambientOrd.lt (F.obj ambientOrd).Carrier) :
    (translate F a).support (tailSupport F S)=
      (a.support (S.support ambientOrd)).map Ordinal.ToType.mk.symm := by
  cases a
  · exact mapLabel_support _ _ _
  · rfl
  · rfl

theorem translateBefore (F : OrderFunctor.{0})
    {a b : Extended ambientOrd.lt (F.obj ambientOrd).Carrier}
    (h : a.before (F.obj ambientOrd).lt b) :
    (translate F a).before (F.obj ambientOrd).lt (translate F b) := by
  cases a <;> cases b <;> try exact h
  exact mapLabel_before (Ordinal.ToType.mk.symm) (fun _ _ h=>Ordinal.ToType.mk.symm.lt_iff_lt.mpr h) h

/-- The actual ordinary ambient least collapse transported to the same
finite-support functor interface as the syntax embedding. -/
def extendedAmbientLeast (F : OrderFunctor.{0}) (D : Capability.Operator.DilatorSpec F)
    (HC : CountablePreservation F) :
    OrdinaryBH.Collapse (extendedSupport F D.support) ambientOrd := by
  let hw := D.preserves.wf ambientOrd (ordinalOrderWF _)
  let raw := combinedDilatorCollapse F D HC
  let least := leastExtended raw (combinedWF 1 (by rw [omegaOneEqMarker];exact ClassicalBuchholz.marker_mono (by decide)) hw)
  refine ⟨fun a=>Ordinal.ToType.mk (least.theta (translate F a)),?_,?_⟩
  · intro a x hx
    change Extended ambientOrd.lt (F.obj ambientOrd).Carrier at a
    change (ω₁:Ordinal.{0}).ToType at x
    change x < Ordinal.ToType.mk (least.theta (translate F a))
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    rw [Ordinal.ToType.mk.symm_apply_apply]
    apply least.support_lt
    rw [translateSupport F D.support]
    exact List.mem_map_of_mem hx
  · intro a b hab h
    change Extended ambientOrd.lt (F.obj ambientOrd).Carrier at a b
    change Ordinal.ToType.mk (least.theta (translate F a)) < Ordinal.ToType.mk (least.theta (translate F b))
    apply Ordinal.ToType.mk.lt_iff_lt.mpr
    apply least.compare_lt _ _ (translateBefore F hab)
    intro x hx
    rw [translateSupport F D.support] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    have hy' := Ordinal.ToType.mk.symm.lt_iff_lt.mpr (h y hy)
    rw [Ordinal.ToType.mk.symm_apply_apply] at hy'
    exact hy'

theorem extendedAmbientMarker (F : OrderFunctor.{0}) (D : Capability.Operator.DilatorSpec F)
    (HC : CountablePreservation F) :
    (Ordinal.ToType.mk.symm ((extendedAmbientLeast F D HC).theta .separator)).val=ClassicalBuchholz.unionBenchmark := by
  unfold extendedAmbientLeast
  dsimp only
  rw [Ordinal.ToType.mk.symm_apply_apply]
  exact exactLeastMarker _ _
#print axioms extendedAmbientLeast
#print axioms extendedAmbientMarker
end
end OrdinalAnalysis.BuchholzTail
