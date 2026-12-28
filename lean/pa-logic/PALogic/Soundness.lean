import PALogic.Hilbert
import PALogic.FormulaSemantics

/-! # Standard-model PA soundness and consistency -/
set_option autoImplicit false

namespace PALogic

theorem pa_sound {p : Spec.PA.Form} (h : Spec.PA.Derives p) :
    Spec.PA.SentenceTrue p := by
  induction h with
  | mp _ _ ih1 ih2 =>
    exact fun env => ih1 env (ih2 env)
  | gen x _ ih =>
    exact fun env v => ih (env.update x v)
  | k1 _ _ =>
    exact fun _ hp _ => hp
  | k2 _ _ _ =>
    exact fun _ hpqr hpq hp => hpqr hp (hpq hp)
  | k3 _ _ =>
    exact fun _ hnqnp hp => Classical.byContradiction fun hnq => hnqnp hnq hp
  | allDist _ _ _ =>
    exact fun env hall hp v => hall v (hp v)
  | allVacuous x p hx =>
    exact fun env hp v => (PAControls.holds_update_of_not_mem p x v hx env).mpr hp
  | allElim x t p hs =>
    exact fun env hall => (PAControls.holds_subst p x t hs env).mpr (hall (t.eval env))
  | eqRefl _ =>
    exact fun _ => rfl
  | eqSubst x t u p ht hu =>
    intro env heq hpt
    have h1 := (PAControls.holds_subst p x t ht env).mp hpt
    change t.eval env = u.eval env at heq
    rw [heq] at h1
    exact (PAControls.holds_subst p x u hu env).mpr h1
  | pa1 _ =>
    intro env; simp [Spec.PA.Form.holds, Spec.PA.Term.eval]
  | pa2 _ _ =>
    intro env h; simp [Spec.PA.Form.holds, Spec.PA.Term.eval] at h ⊢; omega
  | pa3 _ =>
    intro env; simp [Spec.PA.Form.holds, Spec.PA.Term.eval]
  | pa4 _ _ =>
    intro env; simp [Spec.PA.Form.holds, Spec.PA.Term.eval]; omega
  | pa5 _ =>
    intro env; simp [Spec.PA.Form.holds, Spec.PA.Term.eval]
  | pa6 _ _ =>
    intro env; simp [Spec.PA.Form.holds, Spec.PA.Term.eval, Nat.mul_succ]
  | ltZero _ =>
    intro env; simp [Spec.PA.Form.holds, Spec.PA.Term.eval]
  | ltSucc t u =>
    intro env
    rw [PATrace.iff_holds, PATrace.or_holds]
    simp only [Spec.PA.Form.holds, Spec.PA.Term.eval]
    omega
  | ind x p h0 hs =>
    intro env hp0 hps v
    have hbase : p.holds (env.update x 0) :=
      (PAControls.holds_subst p x .zero h0 env).mp hp0
    have hstep : ∀ n : Nat, p.holds (env.update x n) → p.holds (env.update x (n + 1)) := by
      intro n hn
      have hsn := (PAControls.holds_subst p x (.succ (.var x)) hs (env.update x n)).mp (hps n hn)
      simp only [Spec.PA.Term.eval, Spec.PA.Env.update, ite_true] at hsn
      rwa [PAControls.env_update_idem] at hsn
    induction v with
    | zero => exact hbase
    | succ n ih => exact hstep n ih

theorem pa_consistent : ¬ Spec.PA.Derives Spec.PA.Form.bot := by
  intro h
  exact pa_sound h PAControls.env0 rfl


end PALogic
