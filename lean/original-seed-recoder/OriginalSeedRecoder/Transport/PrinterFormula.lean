import OriginalSeedRecoder.Transport.PrinterEquations
import OriginalSeedRecoder.Transport.PrinterKit

/-! A single branching measure shared by label reading and substitution.
    Malformed formula tags above 8 take the quantifier branch. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


def fmProfile : Profile where
  arity :=
    let t := left arg
    ltIf t (constant 3) .zero
      (eqIf t (constant 3) (constant 1) (ltIf t (constant 7) (constant 2) (constant 1)))
  left :=
    let t := left arg
    let d := right arg
    eqIf t (constant 3) d (ltIf t (constant 7) (left d) (right d))
  right :=
    let t := left arg
    eqIf t (constant 3) .zero (ltIf t (constant 7) (right (right arg)) .zero)

theorem fmArity (x : M) : fmProfile.mode x =
    less (F x) (lit 3) Z (eqv (F x) (lit 3) O (less (F x) (lit 7) (lit 2) O)) := by
  simp only [Profile.mode,fmProfile,at1,lessE,eqvE,pra_eval];rfl
theorem fmLeft (x : M) : fmProfile.L x =
    eqv (F x) (lit 3) (G x) (less (F x) (lit 7) (F (G x)) (G (G x))) := by
  simp only [Profile.L,fmProfile,at1,lessE,eqvE,pra_eval]
theorem fmRight (x : M) : fmProfile.R x =
    eqv (F x) (lit 3) Z (less (F x) (lit 7) (G (G x)) Z) := by
  simp only [Profile.R,fmProfile,at1,lessE,eqvE,pra_eval]

theorem strictData {x : M} (h : O ≤ₚ F x) : S (G x) ≤ₚ x := by
  have t := leAddRight h (G x)
  rw [O,addSucc,addZero] at t
  exact leTrans t (pairedSum x)

theorem fmSafe : fmProfile.Safe M := by
  intro x e
  rw [fmArity] at e
  rcases leOrLt (lit 3) (F x) with h|h
  · apply leTrans _ (strictData (leTrans (leLiteral (show 1 ≤ 3 by decide)) h))
    rw [fmLeft,fmRight]
    by_cases a : F x = lit 3
    · rw [eqvHit _ _ a,eqvHit _ _ a,addZ];exact leR _
    rw [eqvMiss _ _ a,eqvMiss _ _ a]
    rcases leOrLt (lit 7) (F x) with b|b
    · rw [large b,large b,addZ];exact leSucc (fieldR _)
    · rw [small b,small b];exact leSucc (pairedSum _)
  · rw [small h] at e;exact (e rfl).elim

theorem twoPositive : (lit 2 : M) ≠ Z := Equations.nz _
theorem twoNotOne : (lit 2 : M) ≠ O := fun h => absurd (litInjective 2 1 h) (by decide)

theorem fmCases (t : M) :
    t <ₚ lit 3 ∨ t = lit 3 ∨ (lit 3 <ₚ t ∧ t <ₚ lit 7) ∨ (lit 3 <ₚ t ∧ lit 7 ≤ₚ t) := by
  rcases leOrLt (lit 3) t with h|h
  · rcases ltOrEq h with h|h
    · rcases leOrLt (lit 7) t with a|a
      · exact .inr (.inr (.inr ⟨h,a⟩))
      · exact .inr (.inr (.inl ⟨h,a⟩))
    · exact .inr (.inl h.symm)
  · exact .inl h

#print axioms fmSafe
end Aperture.PRA.Finite.Printer