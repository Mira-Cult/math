import MarkerHenkinBranch
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code Aperture.MarkerAddress Aperture.MarkerAddress.Model
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem beforeModel (I : Interface) (q : Nat) (a b : X) :
    at2 (beforeCodePR I q) a b =
      cond (validM I q a) (cond (validM I q b) (Exec.less a b O Z) O)
        (cond (validM I q b) Z (Exec.less a (S (S Z)) (Exec.less a b O Z)
          (Exec.less b (S (S Z)) Z (at2 indexComparePR (rawN a) (rawN b))))) := by
  unfold at2 beforeCodePR
  simp only [chooseE,oneE,Exec.lessE,twoE,constModel,subE,Equations.proj,Equations.zero]
  rfl

theorem beforeInvalid (I : Interface) (q : Nat) (a b : X)
    (hc : at2 (beforeCodePR I q) a b = O) (hb : validM I q b = Z) :
    validM I q a = Z ∧ a <ₚ b := by
  rw [beforeModel,hb,condZ,condZ] at hc
  by_cases ha : validM I q a = Z
  · rw [ha,condZ] at hc
    rcases Exec.leOrLt b a with e|e
    · rw [Exec.large e] at hc
      exact False.elim (Equations.nz _ hc.symm)
    · exact ⟨ha,e⟩
  · rw [condNZ ha] at hc
    exact False.elim (Equations.nz _ hc.symm)

theorem beforeLow (I : Interface) (q : Nat) (a b : X)
    (hc : at2 (beforeCodePR I q) a b = O)
    (hb : validM I q b ≠ Z) (hl : b <ₚ S (S Z)) :
    validM I q a = Z ∨ a <ₚ b := by
  rw [beforeModel,condNZ hb,condNZ hb,Exec.small hl] at hc
  by_cases ha : validM I q a = Z
  · exact .inl ha
  · rw [condNZ ha] at hc
    rcases Exec.leOrLt (S (S Z)) a with h|h
    · rw [Exec.large h] at hc
      exact False.elim (Equations.nz _ hc.symm)
    · rw [Exec.small h] at hc
      rcases Exec.leOrLt b a with e|e
      · rw [Exec.large e] at hc
        exact False.elim (Equations.nz _ hc.symm)
      · exact .inr e

theorem beforeHigh (I : Interface) (q : Nat) (a b : X)
    (hc : at2 (beforeCodePR I q) a b = O)
    (ha : validM I q a ≠ Z) (hb : validM I q b ≠ Z)
    (hla : S (S Z) ≤ₚ a) (hlb : S (S Z) ≤ₚ b) :
    at2 indexComparePR (rawN a) (rawN b) = O := by
  rw [beforeModel,condNZ ha,condNZ hb,Exec.large hla,Exec.large hlb] at hc
  exact hc

theorem highValid (I : Interface) (q : Nat) (a : X)
    (h : validM I q a ≠ Z) (hl : S (S Z) ≤ₚ a) :
    ck I (rawN a) (lit q) ≠ Z := by
  rw [validModel,Exec.large hl] at h
  intro e; rw [e,condZ] at h; exact h rfl

#print axioms beforeHigh
end NativeLongAsk.FinitePlan.Numeric
