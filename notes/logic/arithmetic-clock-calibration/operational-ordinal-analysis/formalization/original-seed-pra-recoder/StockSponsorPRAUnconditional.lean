import StockSponsorPRADelayedCompInput

/-!
**Search terms** · Zω | unconditional object PRA | contradiction to descent |
provesPR | certifiedPR | FomegaPR | lessPR | seed-indexed comparison | non-exhaustion

The free object variables are universally interpreted by the valuation.
Variable 0 is the bare proof and variable 1 is the stage. The comparison
uses the seed carried by the marks. No well-foundedness premise is needed.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Object
open Aperture.PRA
open Aperture.PRA.Object (Derives plain sound complete)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorSeedDomain (lessPR certifiedPR)

theorem unconditional :
    Derives plain [] targetMatrix ∧ Derives plain [] orderEmbedMatrix :=
  Delayed.afterInduction (fun _ _ _ => Static.CompInput.comprehension)

/-- The literal proof-first implication with an empty theory and context. -/
theorem descent : Aperture.PRA.Object.Derives plain [] targetMatrix :=
  unconditional.1

/-- Variable 1 is j and variable 2 is i. Comparison of marks j and i
is equivalent to i < j when variable 0 codes an accepted contradiction. -/
theorem orderEmbedding : Derives plain [] orderEmbedMatrix :=
  unconditional.2

theorem descent_model {M : Type} [Ops M] [Model M] (p n : M) (ok : at1 provesPR p = O) :
    at2 lessPR (at2 certifiedPR p (S n)) (at2 certifiedPR p n) = O := by
  let ν := fun j : Nat => if j = 0 then p else n
  have h := sound descent (fun _ a => False.elim a) ν (by simp [Aperture.PRA.Object.Assume])
  exact (readTarget ν).mp h ok

theorem nonExhaustion : Derives plain [] nonExhaustionMatrix := by
  apply complete
  intro M _ _ _ ν _
  rw [readNonExhaustion]
  intro ok
  exact (exact_residual_M _ _ ok).mp (descent_model _ _ ok)

#print axioms descent
#print axioms orderEmbedding
#print axioms descent_model
#print axioms nonExhaustion
end StockSponsor.PRA.Object
