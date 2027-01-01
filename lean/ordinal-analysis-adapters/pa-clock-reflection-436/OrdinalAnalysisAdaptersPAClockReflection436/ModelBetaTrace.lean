import OrdinalAnalysisAdaptersPAClockReflection436.ModelCRTCode
/-! Uniform actual PR beta receipts for any fixed primitive-recursive
row in any PRA model (including nonstandard lengths). The common
multiple and witness are computed by the literal finite folds, not
supplied as existential hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.Packed
open Aperture.PRA Aperture.Bridge Aperture.Code
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def betaC {n : Nat} (p:PR (n+1)) (N : M) (xs : Fin n→M) :=
  timesM (factorialM (S N)) (S (sumM p (S N) xs))
def betaB {n : Nat} (p:PR (n+1)) (N : M) (xs : Fin n→M) :=
  crtM p (S N) (betaC p N xs) xs

theorem commonMultiple {n : Nat} (p:PR (n+1)) (N : M) (xs : Fin n→M)
    (d:M) (dn:d≠Z) (bd:d≤ₚS N) : remM (betaC p N xs) d=Z := by
  unfold betaC
  exact multipleMulRight dn (factorialMultiple _ _ dn bd) _

theorem betaCAbove {n : Nat} (p:PR (n+1)) (N : M) (xs : Fin n→M)
    (j:M) (hj:j≤ₚN) : eval p (push j xs)<ₚbetaC p N xs := by
  have sz := sumContains p xs (S N) j (leSucc hj)
  have fp : O≤ₚfactorialM (S N) := by
    rw [←pos (factorialPositive (S N))]
    exact leSucc (leZ _)
  have mult := mulMLe O (factorialM (S N)) (S (sumM p (S N) xs)) fp
  rw [mulMOneLeft] at mult
  exact leTrans (leSucc sz) mult

theorem betaModAbove {n : Nat} (p:PR (n+1)) (N : M) (xs : Fin n→M)
    (j:M) (hj:j≤ₚN) : eval p (push j xs)<ₚindexMod (S j) (betaC p N xs) := by
  have a:=betaCAbove p N xs j hj
  have low:=mulMLe O (S j) (betaC p N xs) (leSucc (leZ j))
  rw [mulMOneLeft] at low
  rw [indexModSucc]
  exact leTrans (leTrans a low) (leStep _)

theorem betaTraceExact {n : Nat} (p:PR (n+1)) (N : M) (xs : Fin n→M)
    (j:M) (hj:j≤ₚN) :
    PALogic.PRRepresentation.Model.betaReadM (betaB p N xs) (betaC p N xs) j=
      eval p (push j xs) := by
  have h:=crtRows p xs N (betaC p N xs)
    (fun d dn h=>commonMultiple p N xs d dn (leTrans h (leStep _)))
    (S N) j (leR _) (leSucc hj)
  unfold ModEq at h
  rw [remSmall' _ _ (betaModAbove p N xs j hj)] at h
  unfold PALogic.PRRepresentation.Model.betaReadM PALogic.PRRepresentation.Model.betaModM betaB
  rw [←indexModSucc]
  exact h

theorem betaTraceExists {n : Nat} (p:PR (n+1)) (N : M) (xs : Fin n→M) :
    ∃ b c : M,∀ j,j≤ₚN →
      PALogic.PRRepresentation.Model.betaReadM b c j=eval p (push j xs) :=
  ⟨betaB p N xs,betaC p N xs,fun j hj=>betaTraceExact p N xs j hj⟩

#print axioms betaTraceExact
#print axioms betaTraceExists
end Aperture.PRA.Packed
