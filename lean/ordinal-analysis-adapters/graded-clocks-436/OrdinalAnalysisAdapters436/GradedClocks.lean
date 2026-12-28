import OrdinalAnalysis
import GradedClocks.Numerical

set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GradedClocks
open OrdinalAnalysis
open Aperture.Bridge
open Aperture.Graded

/-- The actual fixed-root all-digit-choices theorem, not a claim for
arbitrary unvalidated clock states. -/
theorem clockRoot (g d : Nat) :
    Operational.RootedAccessibility (Edge (clock g d)) (start : State Nat Nat) :=
  ⟨accessible (clockStops g d)⟩

/-- The literal rootless history order includes every natural code,
including its invalid-code initial segment. -/
noncomputable def literalAll : OrdinalAnalysis.Order Nat :=
  ⟨fun _ => True, Wide.literalOrder.lt⟩

theorem literalAll_wf : WellFoundedSpec literalAll :=
  WellFoundedSpec.ofAmbient Wide.literalOrder.wf

theorem literalAll_linear : Operational.LinearSpec literalAll :=
  ⟨fun _ _ _ _ _ _ h k => Wide.literalOrder.trans h k,
   fun a b _ _ => Wide.literalOrder.total a b⟩

/-- The actual valid-history subdomain of the same numeric order.
It is distinct from the whole rootless order above. -/
noncomputable def literalHistories : OrdinalAnalysis.Order Nat :=
  ⟨fun n => Aperture.KB.valid (capOmega true) (Aperture.KB.unpack (n+1)) = true,
   Wide.literalOrder.lt⟩

theorem literalHistories_wf : WellFoundedSpec literalHistories :=
  WellFoundedSpec.ofAmbient Wide.literalOrder.wf

def literalAllDecisions : DecisionOps literalAll where
  legalCheck _ := true
  lessCheck y x := test Wide.literal y x == 1
  legalExact _ := by simp [literalAll]
  lessExact y x _ _ := by
    change (test Wide.literal y x == 1) = true ↔ Wide.literalOrder.lt y x
    rw [Wide.literalSpec,beq_iff_eq]
    by_cases h : Wide.literalOrder.lt y x <;> simp [h]

def literalHistoryDecisions : DecisionOps literalHistories where
  legalCheck n := Aperture.Code.unary Wide.literalValid n == 1
  lessCheck y x := test Wide.literal y x == 1
  legalExact n := by
    change (Aperture.Code.unary Wide.literalValid n == 1) = true ↔ _
    rw [Wide.literalValidEq,beq_iff_eq]
    cases h : Aperture.KB.valid (capOmega true) (Aperture.KB.unpack (n+1)) <;>
      simp [literalHistories,h]
  lessExact y x _ _ := literalAllDecisions.lessExact y x trivial trivial

private theorem unaryArgs (x : Nat) :
    (fun _ : Fin 1 => x) = cons x Fin.elim0 := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem binaryArgs (x y : Nat) :
    (fun i : Fin 2 => if i.val = 0 then x else y) = cons x (cons y Fin.elim0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact Fin.cases rfl (fun k => Fin.elim0 k) j

/-- Actual PR syntax terms, not just computable host comparators. -/
def literalTypedPR :
    Operational.TypedNumericalOrder literalHistories PR (fun _ p => p.eval) id where
  legalProgram := Wide.literalValid
  compareProgram := Wide.literal
  legalExact x := by
    change Wide.literalValid.eval (fun _ => x) = 1 ↔ _
    rw [unaryArgs]
    exact beq_iff_eq.symm.trans (literalHistoryDecisions.legalExact x)
  compareExact x y hx hy := by
    change Wide.literal.eval (fun i => if i.val = 0 then x else y) = 1 ↔ _
    rw [binaryArgs]
    exact beq_iff_eq.symm.trans (literalHistoryDecisions.lessExact x y hx hy)

/-- Exact existing tree comparison, in the representation-specific
consumer rather than an invented conventional ordinal notation. -/
theorem capCeiling (g d : Nat) (full : Bool) :
    Aperture.Tree.Below (cap g d full) (capOmega full) ∧
      ¬ Aperture.Tree.Below (capOmega full) (cap g d full) :=
  capToOmega g d full

#print axioms capCeiling
#print axioms clockRoot
#print axioms literalAll_wf
#print axioms literalAll_linear
#print axioms literalHistories_wf
#print axioms literalHistoryDecisions
#print axioms literalTypedPR
end OrdinalAnalysisAdapters.GradedClocks
