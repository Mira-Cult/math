import LeanToPRA.Backend
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA.Examples
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge Aperture.Code

theorem modelAdd : Object.Derives plain [] pra_matrix[x,y]{x + y = y + x} := by
  pra_surface_model M ν
  exact addComm (ν 0) (ν 1)

theorem scopedSubstitution :
    (pra_formula[x]{forall y, x = y}).sub (fun _=>Tm.var 0) =
      pra_formula[x]{forall y, x = y} := rfl

theorem clockNotation (r : PR 2) :
    pra_formula[]{forall n, exists t, call[r](n,t) = 0} =
      Quantified.Formula.all (.ex (.matrix (.eq (.two r (.var 1) (.var 0)) .zero))) := rfl

theorem matrixVector {M : Type} [Ops M] {k : Nat} (p : PR (k+2))
    (v : Fin k → M) (o : M) :
    QF (fun i => eval p (push i (push o v))=Z) := by
  pra_qf

theorem readClock {M : Type} [Ops M] (r : PR 2) (ν : Nat → M) :
    (pra_formula[]{forall n, exists t, call[r](n,t) = 0}).holds ν ↔
      ∀ n : M, ∃ t : M, at2 r n t=Z := by
  pra_surface_read
  rfl

def quotedAdd : Compiled := pra_quote @addComm

theorem addThree (M : Type) [Ops M] [Model M] (x y z : M) :
    x ⊕ₚ (y ⊕ₚ z) = z ⊕ₚ (x ⊕ₚ y) := by
  rw [← addAssoc,addComm (x ⊕ₚ y) z]

def quotedThree : Compiled := pra_quote @addThree

theorem quotedAddExact : quotedAdd.formula=pra_matrix[x,y]{x + y = y + x} := rfl

#print axioms quotedThree
#print axioms modelAdd
#print axioms matrixVector
end LeanToPRA.Examples

namespace LeanToPRA.Examples
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge Aperture.Code

@[calculus_source] theorem firstModel (M : Type) [Ops M] [Model M] (x : M) :
    Z ⊕ₚ x = x := addZero x

theorem secondModel (M : Type) [Ops M] [Model M] (x y : M) :
    Z ⊕ₚ (x ⊕ₚ y) = y ⊕ₚ x := by
  rw [firstModel M, addComm]

pra_compile secondModel
pra_inspect secondModel
pra_compile secondModel

theorem firstCompiled : Derives plain [] firstModel_pra.formula :=
  firstModel_pra.derivation

theorem secondCompiled : Derives plain [] secondModel_pra.formula :=
  secondModel_pra.derivation

example : True := by
  fail_if_success
    let _ : Compiled := pra_quote Nat.add_comm
  trivial

#print axioms firstCompiled
#print axioms secondCompiled
end LeanToPRA.Examples

namespace LeanToPRA.Examples
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge

/-- The actual recode-descent formula schema from the original
PRALogic.Tests.ProofAutomation.recodeFormula; supplying its genuine
all-model invariant now directly yields a literal artifact. -/
def recodeQuote (check image : PR 1) (certified cmp : PR 2)
    (step : ∀ (M : Type) [Ops M] [Model M] (p n : M),
      at1 check p = O →
        at2 cmp (at1 image (at2 certified p (S n)))
          (at1 image (at2 certified p n)) = O) : Compiled :=
  pra_quote step

theorem recodeExact (check image : PR 1) (certified cmp : PR 2)
    (step : ∀ (M : Type) [Ops M] [Model M] (p n : M),
      at1 check p = O →
        at2 cmp (at1 image (at2 certified p (S n)))
          (at1 image (at2 certified p n)) = O) :
    (recodeQuote check image certified cmp step).formula =
      .imp (.eq (.one check (.var 0)) (.succ .zero))
        (.eq (.two cmp (.one image (.two certified (.var 0) (.succ (.var 1))))
          (.one image (.two certified (.var 0) (.var 1)))) (.succ .zero)) := rfl

end LeanToPRA.Examples
