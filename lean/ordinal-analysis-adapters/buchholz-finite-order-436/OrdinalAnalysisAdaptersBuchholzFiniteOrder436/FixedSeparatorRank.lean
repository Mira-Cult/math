import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CombinedOrdinary
import OrdinalAnalysisAdaptersBuchholzMathlib436.ExtendedBHGenerated
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail
open FiniteTrace.ClockNative
open Ordinal Set
open scoped Ordinal Cardinal
noncomputable section

/-- Exact initial segment, not just an ambient-value assignment:
every ordinal less than the actual separator occurs, with its
original raw term below the original separator in the raw order. -/
theorem fixedBelowSeparatorExact (g n : Nat) (x : ambientOrd.Carrier) :
    (∃ a : (FixedNumerical g n).Carrier,
      (FixedNumerical g n).lt a (fixedSeparatorCode g n) ∧ (fixedOrdinaryActual g n).embed a=x) ↔
    (Ordinal.ToType.mk.symm x).val< ClassicalBuchholz.unionBenchmark := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    have lt := ((fixedOrdinaryActual g n).exact a (fixedSeparatorCode g n)).mpr ha
    have e := (Ordinal.ToType.mk (o:=ω₁)).symm.lt_iff_lt.mpr lt
    change _ < (Ordinal.ToType.mk.symm ((fixedOrdinaryActual g n).embed (fixedSeparatorCode g n))).val at e
    rwa [fixedSeparatorActual] at e
  · intro hx
    obtain ⟨a,ha⟩ := (fixedOrdinaryActualImage g n x).mpr
      (extendedPrefixGenerated _ (fixedCutoffDilator g n) (fixedCutoffCountableActual g n) x hx)
    refine ⟨a,?_,ha⟩
    apply ((fixedOrdinaryActual g n).exact a (fixedSeparatorCode g n)).mp
    rw [ha]
    apply (Ordinal.ToType.mk (o:=ω₁)).symm.lt_iff_lt.mp
    change (Ordinal.ToType.mk.symm x).val <
      (Ordinal.ToType.mk.symm ((fixedOrdinaryActual g n).embed (fixedSeparatorCode g n))).val
    rwa [fixedSeparatorActual]

/-- The original numerical predecessor order at the actual marker. -/
def fixedPredecessors (g n : Nat) : RelationalOrder.{0} :=
  (FixedNumerical g n).suborder (fun a=>(FixedNumerical g n).lt a (fixedSeparatorCode g n))

/-- The target is a genuine ordinal interval. -/
def fixedBelowBenchmark : RelationalOrder.{0} :=
  ambientOrd.suborder (fun x=>(Ordinal.ToType.mk.symm x).val<ClassicalBuchholz.unionBenchmark)

def fixedPrefixIso (g n : Nat) :
    Capability.Notation.OrderIsomorphism (OrdinaryBH.Syntax.totalOrder (fixedPredecessors g n))
      (OrdinaryBH.Syntax.totalOrder fixedBelowBenchmark) where
  forward := {
    embed:=fun a=>⟨⟨(fixedOrdinaryActual g n).embed a.val.val,
      (fixedBelowSeparatorExact g n _).mp ⟨a.val.val,a.val.property,rfl⟩⟩,trivial⟩
    injective:=by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      apply (fixedOrdinaryActual g n).injective
      exact congrArg (fun z=>z.val.val) h
    exact:=fun a b=>(fixedOrdinaryActual g n).exact a.val.val b.val.val }
  inverse:=fun x=>
    let e:=(fixedBelowSeparatorExact g n x.val.val).mpr x.val.property
    ⟨⟨Classical.choose e,(Classical.choose_spec e).1⟩,trivial⟩
  leftInverse:=by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    apply (fixedOrdinaryActual g n).injective
    exact (Classical.choose_spec ((fixedBelowSeparatorExact g n ((fixedOrdinaryActual g n).embed a.val.val)).mpr
      ((fixedBelowSeparatorExact g n _).mp ⟨a.val.val,a.val.property,rfl⟩))).2
  rightInverse:=by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact (Classical.choose_spec ((fixedBelowSeparatorExact g n x.val.val).mpr x.val.property)).2

#print axioms fixedBelowSeparatorExact
#print axioms fixedPrefixIso
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
