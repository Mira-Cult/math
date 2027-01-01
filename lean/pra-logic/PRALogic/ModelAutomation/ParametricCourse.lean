import PRALogic.ModelAutomation.IndexedCourse

/-! Thin argument-order adapters to existing actual Parametric course
semantics. No additional course proof implementation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

@[pra_eval] theorem threeE {k : Nat} (p : PR 3) (a b c : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (three p a b c) v=at3 p (Aperture.PRA.eval a v) (Aperture.PRA.eval b v) (Aperture.PRA.eval c v) :=
  Parametric.threeEActual _ _ _ _ _

theorem paramTableSucc (p : PR 3) (n a : M) : at2 (paramTablePR p) (S n) a =
    consN (at3 p a n (at2 (paramTablePR p) n a)) (at2 (paramTablePR p) n a) := Parametric.tableSucc p a n

theorem paramCourseExact (p : PR 3) (n a : M) :
    at2 (paramCoursePR p) n a=at3 p a n (at2 (paramTablePR p) n a) := Parametric.courseEq p a n

theorem paramDrop (p : PR 3) (k d a : M) :
    run tails d (at2 (paramTablePR p) (S k ⊕ₚ d) a)=at2 (paramTablePR p) (S k) a := by
  have e := Parametric.tableDrop p a (S k ⊕ₚ d) d (leParts' _ _)
  change run tails d (at2 (paramTablePR p) (S k ⊕ₚ d) a)=at2 (paramTablePR p) (S k ⊕ₚ d ⊖ₚ d) a at e
  rwa [cancelRight] at e

theorem paramLookup {k : Nat} (state time key : PR k) (v : Fin k→M) (p : PR 3) (param : M)
    (hs : Aperture.PRA.eval state v=at2 (paramTablePR p) (Aperture.PRA.eval time v) param)
    (hk : Aperture.PRA.eval key v<ₚ Aperture.PRA.eval time v) :
    Aperture.PRA.eval (lookupPrev state time key) v=at2 (paramCoursePR p) (Aperture.PRA.eval key v) param := by
  rw [Parametric.lookupPrevM,hs]
  exact Parametric.previousCorrect p param _ _ hk

#print axioms paramDrop
#print axioms paramLookup
end Aperture.PRA.Packed.Course
