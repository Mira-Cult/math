import OrdinalAnalysis.Capability.Operator
import FiniteOrderCollapsing.ClockNativeOperators

/-! Thin exact instances for the actual native decorated-history operators. -/
namespace OrdinalAnalysisAdapters.CollapseOperators
open OrdinalAnalysis FiniteTrace.ClockNative
open OrdinalAnalysis.Capability.Operator

def finiteSupport (g : Nat) : Capability.Operator.FiniteSupport (clockOperator g) :=
  (clockOperatorDilator g).support

theorem preserves (g : Nat) : Capability.Operator.WellOrderPreservation (clockOperator g) :=
  (clockOperatorDilator g).preserves

def dilator (g : Nat) : Capability.Operator.DilatorSpec (clockOperator g) :=
  clockOperatorDilator g

theorem supportNatural (g : Nat) :
    OperatorSupportNatural (clockOperator g) (finiteSupport g).support :=
  natural_ofFiniteSupport (finiteSupport g)

theorem supportRange (g : Nat) :
    OperatorSupportExactRange (clockOperator g) (finiteSupport g).support :=
  range_ofFiniteSupport (finiteSupport g)

theorem identity (g : Nat) : OperatorIdentityLaw (clockOperator g) :=
  identity_ofOrderFunctor (clockOperator g)

theorem composition (g : Nat) : OperatorCompositionLaw (clockOperator g) :=
  composition_ofOrderFunctor (clockOperator g)

noncomputable def higherSupport (g : Nat) :
    HigherFiniteSupport (clockHigherOrbit g) RelationalOrder.finite Capability.Operator.FiniteSupport :=
  clockHigherOrbitSupport g

theorem higherSupportNatural (g : Nat) :
    HigherSupportNatural (clockHigherOrbit g) RelationalOrder.finite
      Capability.Operator.FiniteSupport (higherSupport g).support :=
  natural_ofHigherFiniteSupport (higherSupport g)

theorem higherSupportRange (g : Nat) :
    HigherSupportExactRange (clockHigherOrbit g) RelationalOrder.finite
      Capability.Operator.FiniteSupport (higherSupport g).support :=
  range_ofHigherFiniteSupport (higherSupport g)

theorem higherIdentity (g : Nat) : HigherOperatorIdentityLaw (clockHigherOrbit g) :=
  higherIdentity_ofOperator (clockHigherOrbit g)

theorem higherComposition (g : Nat) : HigherOperatorCompositionLaw (clockHigherOrbit g) :=
  higherComposition_ofOperator (clockHigherOrbit g)

theorem higherPreserves (g : Nat) : HigherWellOrderPreservation (clockHigherOrbit g) :=
  clockHigherOrbitPreservation g

#print axioms finiteSupport
#print axioms preserves
#print axioms dilator
#print axioms supportNatural
#print axioms supportRange
#print axioms identity
#print axioms composition
#print axioms higherSupport
#print axioms higherSupportNatural
#print axioms higherSupportRange
#print axioms higherIdentity
#print axioms higherComposition
#print axioms higherPreserves
end OrdinalAnalysisAdapters.CollapseOperators
