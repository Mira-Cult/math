import PRALogic.ProofInference

set_option autoImplicit false
namespace PRALogic.Tests.ProofInference
open Aperture.PRA.Object Aperture.PRA.Object.Automation

theorem hilbertK1 (A : Theory) (Γ : List Fm) (p q : Fm) :
    Derives A Γ (.imp p (.imp q p)) := by pra_prop

theorem hilbertK2 (A : Theory) (Γ : List Fm) (p q r : Fm) :
    Derives A Γ (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))) := by pra_prop

theorem hilbertK3 (A : Theory) (Γ : List Fm) (p q : Fm) :
    Derives A Γ (.imp (.imp q.neg p.neg) (.imp p q)) := by pra_prop

/-- Exact replacement client for the current Hilbert adapter. Neither
the generic Hilbert interface nor the existing adapter is modified. -/
def hilbertAuto (A : Theory) (Γ : List Fm) : LogicCommon.Hilbert Fm where
  derives := Derives A Γ
  imp := Fm.imp
  neg := Fm.neg
  mp := fun h k => Derives.impE h k
  k1 := fun _ _ => by pra_prop
  k2 := fun _ _ _ => by pra_prop
  k3 := fun _ _ => by pra_prop

/-- Exact local sequent used in the K2 constructor. Actual assumptions
are inferred from the visible context prefix; the opaque tail is not used. -/
theorem k2Context (A : Theory) (Γ : List Fm) (p q r : Fm) :
    Derives A (p :: (.imp p q) :: (.imp p (.imp q r)) :: Γ) r := by pra_prop

/-- Exact local sequent used in K3's classical contradiction. -/
theorem k3Context (A : Theory) (Γ : List Fm) (p q : Fm) :
    Derives A (q.neg :: p :: (.imp q.neg p.neg) :: Γ) .bot := by pra_prop

theorem conjunction (A : Theory) (Γ : List Fm) (p q : Fm) :
    Derives A (p.conj q::Γ) (q.conj p) := by pra_prop

theorem concreteEqAtoms (A : Theory) (Γ : List Fm) (t u : Tm) :
    Derives A Γ (.imp (.eq t u) (.imp (.eq t t) (.eq t u))) := by pra_prop

/-- The tactic must not invent the implication between unrelated atoms. -/
theorem rejectUnrelated (A : Theory) (Γ : List Fm) (p q : Fm)
    (d : Derives A Γ (.imp p q)) : Derives A Γ (.imp p q) := by
  fail_if_success pra_prop
  exact d

theorem rejectUnprovedEquality (A : Theory) (Γ : List Fm) (t u : Tm)
    (d : Derives A Γ (.eq t u)) : Derives A Γ (.eq t u) := by
  fail_if_success pra_prop
  exact d

#print axioms hilbertAuto
#print axioms Skeleton.conditionalRecipe
#print axioms hilbertK1
#print axioms hilbertK2
#print axioms hilbertK3
#print axioms k2Context
#print axioms k3Context
#print axioms conjunction
#print axioms concreteEqAtoms
#print axioms rejectUnrelated
#print axioms rejectUnprovedEquality
end PRALogic.Tests.ProofInference
