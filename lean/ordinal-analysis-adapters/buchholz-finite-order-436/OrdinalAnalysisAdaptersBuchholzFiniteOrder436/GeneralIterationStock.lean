import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralIterationModel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralSeedModel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralPrependOrder
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralObject
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open ClassicalBuchholz.GeneralNumeric
open Padding
noncomputable section
/-- Every externally specified stage of the independently generated literal
iteration is certified in the same original named Henkin arithmetic model. -/
theorem iterateOrdered (B : Base) (n : Nat) :
    Ordered (iteratePrograms n).raw (iteratePrograms n).mask B :=
  iterateOrderedOfPrepend B Seed.seedOrdered (fun {p v} o b hb=>Prepend.prependOrdered p v b hb o) n

/-- The literal generated stage well-order formula is accepted by the
original fixed-order arithmetic proof checker, including Z₂ itself. -/
theorem iterateStock {k : Nat} (hk : 2≤k) (n : Nat) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[WO (formula (iteratePrograms n).padded)]⟩ :=
  orderedStock hk (iteratePrograms n).raw (iteratePrograms n).mask
    (fun M=>iterateOrdered ⟨k,hk,M⟩ n)

theorem Z2iterateStock (n : Nat) :
    ∃ q : Pf, infer (Ctx.empty 2) q=some ⟨[],[WO (formula (iteratePrograms n).padded)]⟩ :=
  iterateStock (by decide) n

#print axioms iterateOrdered
#print axioms iterateStock
#print axioms Z2iterateStock
end
end ClassicalBuchholz.GeneralObject
