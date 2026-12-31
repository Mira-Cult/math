import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralCollapseStock
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIterationDefs
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralObject
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open ClassicalBuchholz.GeneralNumeric
open Padding
noncomputable section
/-- The individual iteration step is obtained by the actual literal
prepend and collapse transformers. The preceding bottom code is never 0. -/
theorem iterateOrderedOfPrepend (B : Base)
    (seed : Ordered omegaRawCmp omegaValid B)
    (prepend : ∀ {p : PR 2} {v : PR 1} (_o : Ordered p v B) (bottom : Nat), bottom≠0 →
      Ordered (prependTopRawCmp (pad p v)) (prependTopValid v bottom) B) :
    ∀ n, Ordered (iteratePrograms n).raw (iteratePrograms n).mask B := by
  intro n
  induction n with
  | zero => exact seed
  | succ n ih =>
    obtain h := prepend ih (iteratePrograms n).bottom (by rw [iterationBottom]; decide)
    exact collapseFromOrdered h (Aperture.Batch.encode 1 0)

theorem iterateStockOfPrepend {k : Nat} (hk : 2≤k)
    (seed : ∀ M : Henkin k, Ordered omegaRawCmp omegaValid ⟨k,hk,M⟩)
    (prepend : ∀ (M : Henkin k) {p : PR 2} {v : PR 1} (_o : Ordered p v ⟨k,hk,M⟩)
      (bottom : Nat), bottom≠0 →
      Ordered (prependTopRawCmp (pad p v)) (prependTopValid v bottom) ⟨k,hk,M⟩)
    (n : Nat) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[WO (formula (iteratePrograms n).padded)]⟩ :=
  orderedStock hk (iteratePrograms n).raw (iteratePrograms n).mask
    (fun M=>iterateOrderedOfPrepend ⟨k,hk,M⟩ (seed M) (prepend M) n)

#print axioms iterateOrderedOfPrepend
#print axioms iterateStockOfPrepend
end
end ClassicalBuchholz.GeneralObject
