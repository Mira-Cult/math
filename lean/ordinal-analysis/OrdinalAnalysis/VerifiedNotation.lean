import OrdinalAnalysis.Capability.Notation
import OrdinalAnalysis.Operators
import OrdinalAnalysis.Realization

/-! Convenience typeclasses refining a notation presentation. A notation
and its numerical ABI are instance parameters, not global theory names.
The individual mathematical and realization contracts remain independently
available. -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

/-- Strict linearity and well-foundedness of the selected legal names. -/
class WellOrderedNotation (N : OrdinalNotation.{u}) : Prop where
  irrefl : Capability.Notation.OrderIrreflexive N.order
  trans : Capability.Notation.OrderTransitive N.order
  total : Capability.Notation.OrderComparable N.order
  wf : Capability.Notation.WellFoundedSpec N.order

/-- Additional executable numerical presentation in the nominated ABI.
The strong class projects to the weak class. ABI suitability is a
separate premise if a specific class of algorithms (e.g. PR) is required. -/
class EffectiveWellOrderedNotation (N : OrdinalNotation.{u}) (ABI : NumericABI)
    extends WellOrderedNotation N where
  encoding : CodeEncoding N.Code
  pairDecoding : Capability.Realization.PairDecoding ABI
  decision : Capability.Realization.RawArithmeticDecision N.order encoding ABI pairDecoding

/-- The legal names themselves, with their verified strict linear order.
The host ordinal interpretation is the order type of its predecessor
segments; an optional Mathlib adapter can give this its Ordinal type. -/
def WellOrderedNotation.relationalOrder (N : OrdinalNotation.{u})
    [V : WellOrderedNotation N] : RelationalOrder.{u} where
  Carrier := OrdinalExpr N
  lt := N.order.lt
  irrefl a := V.irrefl a.val a.property
  trans a b c := V.trans a.val b.val c.val a.property b.property c.property
  total a b := by
    rcases V.total a.val b.val a.property b.property with eq|lt|gt
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr (Or.inl lt)
    · exact Or.inr (Or.inr gt)

theorem WellOrderedNotation.relationalWF (N : OrdinalNotation.{u})
    [V : WellOrderedNotation N] : WellFounded (relationalOrder N).lt := V.wf.wf

/-- A consumer of the weaker interface can use an effective dictionary
installed in the local context, without knowing how comparisons execute. -/
example (N : OrdinalNotation.{u}) (ABI : NumericABI)
    [EffectiveWellOrderedNotation N ABI] :
    WellFounded (WellOrderedNotation.relationalOrder N).lt :=
  WellOrderedNotation.relationalWF N

/-- Two implementations of a single presentation and ABI need not compete
as global instances. A caller may select either value locally. -/
def EffectiveWellOrderedNotation.compareRaw (N : OrdinalNotation.{u})
    (ABI : NumericABI) [V : EffectiveWellOrderedNotation N ABI] (x y : Nat) : Nat :=
  ABI.denote V.decision.compareIndex (ABI.pairInput x y)

/-- The runtime check on typed legal names is a selected ABI-backed
operation, not a classical decision procedure. -/
def EffectiveWellOrderedNotation.compare (N : OrdinalNotation.{u})
    (ABI : NumericABI) [V : EffectiveWellOrderedNotation N ABI]
    (x y : OrdinalExpr N) : Bool :=
  compareRaw N ABI (V.encoding.encode x.val) (V.encoding.encode y.val) == 1

theorem EffectiveWellOrderedNotation.compare_exact (N : OrdinalNotation.{u})
    (ABI : NumericABI) [V : EffectiveWellOrderedNotation N ABI]
    (x y : OrdinalExpr N) :
    compare N ABI x y = true ↔ N.order.lt x y := by
  unfold compare compareRaw
  rw [beq_iff_eq, V.decision.compareExact, V.pairDecoding.roundTrip]
  constructor
  · rintro ⟨m,n,h,lt⟩
    injection h with h'
    cases h'
    exact (rawBefore_encode x.val y.val x.property y.property).mp lt
  · intro h
    exact ⟨_,_,rfl,(rawBefore_encode x.val y.val x.property y.property).mpr h⟩

/-- Select an implementation explicitly; the class need not be globally
registered just to invoke the comparison. -/
def EffectiveWellOrderedNotation.compareExplicit {N : OrdinalNotation.{u}}
    {ABI : NumericABI} (D : EffectiveWellOrderedNotation N ABI)
    (x y : OrdinalExpr N) : Bool :=
  @compare N ABI D x y

/-- The caller may choose different implementations (even with different
ABIs); exactness proves that the resulting comparisons on legal names agree. -/
theorem EffectiveWellOrderedNotation.compare_agree {N : OrdinalNotation.{u}}
    {A B : NumericABI} (DA : EffectiveWellOrderedNotation N A)
    (DB : EffectiveWellOrderedNotation N B) (x y : OrdinalExpr N) :
    compareExplicit DA x y = compareExplicit DB x y := by
  have hA := @compare_exact N A DA x y
  have hB := @compare_exact N B DB x y
  change compareExplicit DA x y = true ↔ N.order.lt x y at hA
  change compareExplicit DB x y = true ↔ N.order.lt x y at hB
  cases h₁ : compareExplicit DA x y <;> cases h₂ : compareExplicit DB x y
  · rfl
  · have ht := hB.mp h₂
    have hf := hA.mpr ht
    rw [h₁] at hf
    contradiction
  · have ht := hA.mp h₁
    have hf := hB.mpr ht
    rw [h₂] at hf
    contradiction
  · rfl

#print axioms WellOrderedNotation.relationalOrder
#print axioms WellOrderedNotation.relationalWF
#print axioms EffectiveWellOrderedNotation.compare_exact
#print axioms EffectiveWellOrderedNotation.compare_agree
end OrdinalAnalysis
