import L2Logic.AlphaEnvironment

/-! Alpha environments may differ arbitrarily outside the actual free
numeric variables of a formula. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls

theorem alphaEnvFreeCongr (p:L2.Form) (n:Nat) (ρ σ:Nat→Term)
    (eq:∀ i∈p.freeNumVars,ρ i=σ i) : alphaEnv ρ p n=alphaEnv σ p n := by
  induction p generalizing n ρ σ with
  | eq t u=>
    simp only [alphaEnv]
    rw [renameTermCongr t (fun i hi=>eq i (List.mem_append_left _ hi)),
        renameTermCongr u (fun i hi=>eq i (List.mem_append_right _ hi))]
  | lt t u=>
    simp only [alphaEnv]
    rw [renameTermCongr t (fun i hi=>eq i (List.mem_append_left _ hi)),
        renameTermCongr u (fun i hi=>eq i (List.mem_append_right _ hi))]
  | mem t X=>simp only [alphaEnv];rw [renameTermCongr t eq]
  | imp p q ih jh=>
    simp only [alphaEnv];rw [ih n ρ σ (fun i hi=>eq i (List.mem_append_left _ hi)),jh n ρ σ (fun i hi=>eq i (List.mem_append_right _ hi))]
  | neg p ih=>simp only [alphaEnv];rw [ih n ρ σ eq]
  | all1 X p ih=>simp only [alphaEnv];rw [ih n ρ σ eq]
  | all0 X p ih=>
    simp only [alphaEnv];apply congrArg (L2.Form.all0 n)
    apply ih
    intro i hi
    by_cases e:i=X
    · simp [updateEnv,e]
    · rw [updateEnv,updateEnv,ite_eq_right e,ite_eq_right e]
      exact eq i (by simp [L2.Form.freeNumVars,hi,e])

#print axioms alphaEnvFreeCongr
end L2Logic.ACA0.Context
