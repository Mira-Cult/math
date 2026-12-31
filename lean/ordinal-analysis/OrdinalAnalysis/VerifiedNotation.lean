import OrdinalAnalysis.Capability.Notation
import OrdinalAnalysis.Operators
import OrdinalAnalysis.Realization

/-! A convenience bundle of the essential notation-system contracts.
The numerical ABI must be the intended independently specified
computation model. The bundle does not include proof reduction or any
claim of calibration against a particular theory. -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

structure VerifiedOrdinalNotation (N : OrdinalNotation.{u}) (ABI : NumericABI) where
  irrefl : Capability.Notation.OrderIrreflexive N.order
  trans : Capability.Notation.OrderTransitive N.order
  total : Capability.Notation.OrderComparable N.order
  wf : Capability.Notation.WellFoundedSpec N.order
  encoding : CodeEncoding N.Code
  pairDecoding : Capability.Realization.PairDecoding ABI
  decision : Capability.Realization.RawArithmeticDecision N.order encoding ABI pairDecoding

/-- The legal names themselves, with their verified strict linear order.
The host ordinal interpretation is the order type of its predecessor
segments; an optional Mathlib adapter can give this its Ordinal type. -/
def VerifiedOrdinalNotation.relationalOrder {N : OrdinalNotation.{u}} {ABI : NumericABI}
    (V : VerifiedOrdinalNotation N ABI) : RelationalOrder.{u} where
  Carrier := OrdinalExpr N
  lt := N.order.lt
  irrefl a := V.irrefl a.val a.property
  trans a b c := V.trans a.val b.val c.val a.property b.property c.property
  total a b := by
    rcases V.total a.val b.val a.property b.property with eq|lt|gt
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr (Or.inl lt)
    · exact Or.inr (Or.inr gt)

theorem VerifiedOrdinalNotation.relationalWF {N : OrdinalNotation.{u}} {ABI : NumericABI}
    (V : VerifiedOrdinalNotation N ABI) : WellFounded V.relationalOrder.lt := V.wf.wf

#print axioms VerifiedOrdinalNotation.relationalOrder
#print axioms VerifiedOrdinalNotation.relationalWF
end OrdinalAnalysis
