module

public import Ramsey.Distinct
public import Ramsey.Thin

/-!
# ℤ-Ramsey ultrafilters and selectivity

This is the universal implication in the problem. The same ultrafilter
has a member with distinct distances, is selective and is a P-point.
There is no assumption or conclusion that such an ultrafilter exists.
-/

@[expose] public section

namespace Ramsey

variable {U : Ultrafilter ℤ}

/-- Selectivity of the given integer ultrafilter. -/
theorem ZRamsey.selective (hr : ZRamsey U) (hu : Nonprincipal U) : Selective U :=
  selective_of_natAbs (hr.natAbs.selective hu.natAbs)

/-- The P-point conclusion in the countable-partition formulation. -/
theorem ZRamsey.pPoint (hr : ZRamsey U) (hu : Nonprincipal U) : PPoint U :=
  (hr.selective hu).pPoint hu

/-- The P-point conclusion in the countable pseudointersection formulation. -/
theorem ZRamsey.pseudointersections (hr : ZRamsey U) (hu : Nonprincipal U) :
    HasPseudointersections U :=
  (hr.selective hu).pseudointersections

/-- The complete integer theorem. -/
theorem resolution (U : Ultrafilter ℤ) (hu : Nonprincipal U) (hr : ZRamsey U) :
    (∃ A ∈ U, DistinctDistances A) ∧ Selective U ∧ PPoint U ∧ HasPseudointersections U :=
  ⟨hr.distinctDistances hu, hr.selective hu, hr.pPoint hu, hr.pseudointersections hu⟩

end Ramsey
