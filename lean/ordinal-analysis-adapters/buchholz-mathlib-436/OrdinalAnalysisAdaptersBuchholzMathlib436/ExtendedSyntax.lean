import OrdinalAnalysisAdaptersBuchholzMathlib436.ExtendedBHGenerated
import OrdinalAnalysis.OrdinaryBHImage
set_option autoImplicit false
namespace OrdinalAnalysis.BuchholzTail
open Ordinal ClassicalBuchholz.URemainder OrdinalAnalysis.CountableCollapse
open scoped Ordinal Cardinal
noncomputable section

variable {F : OrderFunctor.{0}} (D : Capability.Operator.DilatorSpec F)
  (HC : CountablePreservation F) {A : RelationalOrder.{0}}
  (T : OrdinaryBH.Syntax (extendedSupport F D.support) A)
  (surj : Function.Surjective T.label)

/-- An exhaustive presentation of the same extended functor has precisely
the ordinary least closed collapse as its image. This applies unchanged to
a fixed width, an all-width grade, or an entire indexed union. -/
def extendedSyntaxIso :
    Capability.Notation.OrderIsomorphism (OrdinaryBH.Syntax.totalOrder A)
      (OrdinaryBH.Syntax.totalOrder
        (OrdinaryBH.Syntax.leastClosedOrder (extendedAmbientLeast F D HC))) :=
  T.leastClosedIso (extendedAmbientLeast F D HC) surj

theorem extendedSyntaxMarker (a : A.Carrier) (ha : T.label a = Extended.separator) :
    (Ordinal.ToType.mk.symm ((T.embed (extendedAmbientLeast F D HC)).embed a)).val =
      ClassicalBuchholz.unionBenchmark := by
  rw [T.embedEval, ha]
  exact extendedAmbientMarker F D HC

/-- The predecessor interval of a literal separator label is exactly the
classical prefix, not merely bounded by it in the ambient ordinal. -/
theorem extendedSyntaxBelowMarker (surj : Function.Surjective T.label) (a : A.Carrier) (ha : T.label a = Extended.separator)
    (x : ambientOrd.Carrier) :
    (∃ b : A.Carrier, A.lt b a ∧ (T.embed (extendedAmbientLeast F D HC)).embed b = x) ↔
      (Ordinal.ToType.mk.symm x).val < ClassicalBuchholz.unionBenchmark := by
  let E := T.embed (extendedAmbientLeast F D HC)
  have hMarker := extendedSyntaxMarker D HC T a ha
  constructor
  · rintro ⟨b,hb,rfl⟩
    have h := (Ordinal.ToType.mk (o:=ω₁)).symm.lt_iff_lt.mpr ((E.exact b a).mpr hb)
    change _ < (Ordinal.ToType.mk.symm (E.embed a)).val at h
    rwa [hMarker] at h
  · intro hx
    obtain ⟨b,hb⟩ := (T.imageExact (extendedAmbientLeast F D HC) surj x).mpr
      (extendedPrefixGenerated F D HC x hx)
    refine ⟨b,?_,hb⟩
    apply (E.exact b a).mp
    change ambientOrd.lt ((T.embed (extendedAmbientLeast F D HC)).embed b) _
    rw [hb]
    apply (Ordinal.ToType.mk (o:=ω₁)).symm.lt_iff_lt.mp
    change (Ordinal.ToType.mk.symm x).val < (Ordinal.ToType.mk.symm (E.embed a)).val
    rwa [hMarker]

#print axioms extendedSyntaxIso
#print axioms extendedSyntaxMarker
#print axioms extendedSyntaxBelowMarker
end
end OrdinalAnalysis.BuchholzTail
