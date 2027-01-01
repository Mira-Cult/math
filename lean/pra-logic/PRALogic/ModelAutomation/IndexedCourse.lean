import ArithmeticCoding.IndexedCourse
import PRALogic.ModelAutomation.PackedCourse
import PRALogic.ModelAutomation.ActualParamCourse

/-! Thin model adapters for the actual public IndexedCourse syntax.
The existing PackedCourse table is definitionally the same recursion;
its proofs are reused rather than repeated. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem tableZero (p : PR 2) : at1 (tablePR p) (Z : M)=Z := FiniteTrace.PRCourse.tableZeroM p

theorem tableSucc (p : PR 2) (n : M) :
    at1 (tablePR p) (S n)=consN (at2 p n (at1 (tablePR p) n)) (at1 (tablePR p) n) :=
  FiniteTrace.PRCourse.tableSuccM p n

theorem courseExact (p : PR 2) (n : M) :
    at1 (coursePR p) n=at2 p n (at1 (tablePR p) n) := FiniteTrace.PRCourse.courseEqM p n

theorem tableDrop (p : PR 2) (k d : M) :
    run tails d (at1 (tablePR p) (S k ⊕ₚ d)) = at1 (tablePR p) (S k) := by
  have e := FiniteTrace.PRCourse.tableDropM p (S k ⊕ₚ d) d (leParts' _ _)
  change run tails d (at1 (tablePR p) (S k ⊕ₚ d))=at1 (tablePR p) (S k ⊕ₚ d ⊖ₚ d) at e
  rwa [cancelRight] at e

theorem lookupExact {k : Nat} (state time key : PR k) (xs : Fin k→M) :
    Aperture.PRA.eval (lookupPrev state time key) xs =
      head (run tails (P (Aperture.PRA.eval time xs) ⊖ₚ Aperture.PRA.eval key xs) (Aperture.PRA.eval state xs)) :=
  Parametric.lookupPrevM _ _ _ _

theorem lookupValue {k : Nat} (state time key : PR k) (xs : Fin k→M) (p : PR 2)
    (hs : Aperture.PRA.eval state xs=at1 (tablePR p) (Aperture.PRA.eval time xs))
    (hk : Aperture.PRA.eval key xs <ₚ Aperture.PRA.eval time xs) :
    Aperture.PRA.eval (lookupPrev state time key) xs = at1 (coursePR p) (Aperture.PRA.eval key xs) := by
  let a := Aperture.PRA.eval key xs
  let b := Aperture.PRA.eval time xs
  have hh : a<ₚ b := hk
  have hz : b≠Z := fun e=>noSuccZ _ (e ▸ hh)
  have e : P b ⊖ₚ a=b ⊖ₚ S a := by rw [← pos hz,subSS,predS]
  rw [lookupExact,hs]
  change Rows.slot (P b ⊖ₚ a) (FiniteTrace.PRCourse.tableM p b)=FiniteTrace.PRCourse.courseM p a
  rw [e,FiniteTrace.PRCourse.tableSlotM p b _ (Rows.reflectLt hh),Rows.reflectTwice hh]

#print axioms tableDrop
#print axioms lookupValue
end Aperture.PRA.Packed.Course
