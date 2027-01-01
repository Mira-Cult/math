-- Search terms · iterated omega exponentiation | normal functor
import OrdinalAnalysis.NormalComposition
import OrdinalAnalysis.Capability.Operator

/-! The order operator in the ACA₀ well-ordering principle and its
positive finite iterates. At stage zero the functor is definitionally
the `OrderFunctor.exponentWords` of
`OrdinalAnalysisAdaptersACA0WOP436.preservationDictionary`.
The results here are host laws on all small strict linear orders.
No iterated uniform ACA₀ proof or proof printer is asserted. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.ExponentTransfer
open OrdinalAnalysis OrdinalAnalysis.Capability.Operator

/-- Stage n applies the exponent-word construction n + 1 times. -/
def stage : Nat → OrderFunctor.{0}
  | 0 => OrderFunctor.exponentWords
  | n+1 => OrderFunctor.exponentWords.compose (stage n)

def dilator : (n : Nat) → DilatorSpec (stage n)
  | 0 => exponentDilator
  | n+1 => exponentDilator.compose (dilator n)

def marker : (n : Nat) → FunctorEmbedding OrderFunctor.idFunctor (stage n)
  | 0 => exponentNaturalMarker
  | n+1 => exponentNaturalMarker.composeMarkers (marker n)

def support (n : Nat) : FiniteSupport (stage n) := (dilator n).support

theorem normal : (n : Nat) → NormalSupportCut (stage n) (support n) (marker n)
  | 0 => exponentNormal
  | n+1 => exponentNormal.compose (normal n)

theorem initial (n : Nat) : InitialEmbeddingPreservation (stage n) :=
  (normal n).initialPreservation

theorem natural (n : Nat) : NaturalFunctorEmbedding (marker n).component :=
  natural_ofFunctorEmbedding (marker n)

theorem supportNatural (n : Nat) : OperatorSupportNatural (stage n) (support n).support :=
  natural_ofFiniteSupport (support n)

theorem supportRange (n : Nat) : OperatorSupportExactRange (stage n) (support n).support :=
  range_ofFiniteSupport (support n)

theorem identity (n : Nat) : OperatorIdentityLaw (stage n) :=
  identity_ofOrderFunctor (stage n)

theorem composition (n : Nat) : OperatorCompositionLaw (stage n) :=
  composition_ofOrderFunctor (stage n)

theorem preserves (n : Nat) : WellOrderPreservation (stage n) := (dilator n).preserves

end OrdinalAnalysisAdapters.ExponentTransfer
