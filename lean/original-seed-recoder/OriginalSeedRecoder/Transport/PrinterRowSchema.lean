import OriginalSeedRecoder.Transport.PrinterKit

/-! A literal printer tag generates the exact local visit equation.
This is valid in every original model, without standardness of the data. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

def rowInputs (K : Kit) (t : Nat) (d p q e : M) : M :=
  let i := taskN (lit t) d p q e
  let y := visit K p (at1 (K.first t) i)
  let z := visit K q (at1 (K.second t) i)
  if t < 3 ∨ 24 ≤ t then pairN i (pairN Z Z)
  else if Walk.Binary t then pairN i (pairN y z)
  else pairN i (pairN y Z)

theorem visitRow (K : Kit) (t : Nat) (d p q e : M) (bound : t ≤ 29) :
    visit K (nodeN (lit t) d p q) e = at1 (K.finish t) (rowInputs K t d p q e) := by
  by_cases h : t < 3 ∨ 24 ≤ t
  · simpa only [rowInputs,ite_eq_left h] using visitLeaf K d p q e h bound
  · have range : 3 ≤ t ∧ t < 24 := by omega
    by_cases b : Walk.Binary t
    · simpa only [rowInputs,ite_eq_right h,ite_eq_left b] using visitBinary K d p q e range b
    · simpa only [rowInputs,ite_eq_right h,ite_eq_right b] using visitUnary K d p q e range b

#print axioms visitRow
end Aperture.PRA.Finite.Printer
