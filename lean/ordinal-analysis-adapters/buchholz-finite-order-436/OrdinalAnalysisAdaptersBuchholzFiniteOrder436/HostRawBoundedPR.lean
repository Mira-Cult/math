import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawRowCompare
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Code
open FiniteOrderAnalysis.HenkinBoundedPR
open ClassicalBuchholz.FullNumeric.ModelSyntax ClassicalBuchholz.RelativeNumeric.ModelSyntax
open scoped Aperture.PRA.Packed

def allNat {n : Nat} (p : PR (n+1)) (i : Nat) (args : Fin n→Nat) : Nat := eval (allBeforePR p) (push i args)
def valNat {n : Nat} (p : PR (n+1)) (i : Nat) (args : Fin n→Nat) : Nat := eval p (push i args)

theorem allNatZero {n : Nat} (p : PR (n+1)) (args : Fin n→Nat) : allNat p 0 args=1 := by
  unfold allNat allBeforePR
  rw [show (0:Nat)=Z by rfl,Equations.recZ,incE,Equations.zero]
  rfl

theorem allNatSucc {n : Nat} (p : PR (n+1)) (i : Nat) (args : Fin n→Nat) :
    allNat p (i+1) args=if allNat p i args=0 then 0 else if valNat p i args=1 then 1 else 0 := by
  unfold allNat allBeforePR
  rw [show i+1=S i by rfl,Equations.recS]
  unfold allStep
  rw [chooseE,Equations.proj]
  change cond (allNat p i args) _ _ = if allNat p i args=0 then 0 else if valNat p i args=1 then 1 else 0
  by_cases h:allNat p i args=0
  · rw [h,show (0:Nat)=Z by rfl,condZ,Equations.zero]
    rfl
  · rw [condNZ h,ite_eq_right h]
    simp only [eqIfE',incE,Equations.zero,Equations.comp,Equations.proj,valNat]
    rfl

theorem allNatExact {n : Nat} (p : PR (n+1)) (args : Fin n→Nat) (i : Nat) :
    (allNat p i args=0∨allNat p i args=1) ∧ (allNat p i args=1↔∀ j,j < i →valNat p j args=1) := by
  induction i with
  | zero =>
    rw [allNatZero]
    simp
  | succ i ih =>
    rw [allNatSucc]
    have range : (if allNat p i args=0 then 0 else if valNat p i args=1 then 1 else 0)=0 ∨
        (if allNat p i args=0 then 0 else if valNat p i args=1 then 1 else 0)=1 := by
      by_cases h:allNat p i args=0 <;> by_cases g:valNat p i args=1 <;> simp [h,g]
    refine ⟨range,?_⟩
    have e : (if allNat p i args=0 then 0 else if valNat p i args=1 then 1 else 0)=1↔allNat p i args=1∧valNat p i args=1 := by
      rcases ih.1 with h|h <;> by_cases g:valNat p i args=1 <;> simp [h,g]
    rw [e,ih.2]
    constructor
    · intro ⟨h,h'⟩ j hj
      by_cases e:j=i
      · exact e.symm ▸ h'
      · exact h j (by omega)
    · intro h
      exact ⟨fun j hj=>h j (by omega),h i (by omega)⟩

#print axioms allNatExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

