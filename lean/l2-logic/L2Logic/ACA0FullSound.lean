import L2Logic.ACA0Theory
import L2Logic.Semantics

/-! Standard full-model soundness of actual ACA0 with a true extra axiom
predicate, independent of reflection or any coded omega-model. -/
set_option autoImplicit false
namespace L2Logic.ACA0
open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2Logic.L2

theorem fullAxiomSound {p : L2.Form} (d : Axiom p) : L2.SentenceTrue p := by
  cases d with
  | k1 _ _ =>
    exact fun _ _ hp _ => hp
  | k2 _ _ _ =>
    exact fun _ _ hpqr hpq hp => hpqr hp (hpq hp)
  | k3 _ _ =>
    exact fun _ _ hnqnp hp => Classical.byContradiction fun hnq => hnqnp hnq hp
  | all0Dist _ _ _ =>
    exact fun env0 env1 hall hp v => hall v (hp v)
  | all0Vacuous x p hx =>
    exact fun env0 env1 hp v => (Pi11Controls.holds_update0_of_not_mem p x v hx env0 env1).mpr hp
  | all0Elim x t p hs =>
    exact fun env0 env1 hall => (Pi11Controls.holds_subst0 p x t hs env0 env1).mpr (hall (t.eval env0))
  | all1Dist _ _ _ =>
    exact fun env0 env1 hall hp S => hall S (hp S)
  | all1Vacuous X p hX =>
    exact fun env0 env1 hp S => (Pi11Controls.holds_update1_of_not_mem p X S hX env0 env1).mpr hp
  | all1Elim X Y p hs =>
    exact fun env0 env1 hall => (Pi11Controls.holds_subst1 p X Y hs env0 env1).mpr (hall (env1 Y))
  | eqRefl _ =>
    exact fun _ _ => rfl
  | eqSubst x t u p ht hu =>
    intro env0 env1 heq hpt
    have h1 := (Pi11Controls.holds_subst0 p x t ht env0 env1).mp hpt
    change t.eval env0 = u.eval env0 at heq
    rw [heq] at h1
    exact (Pi11Controls.holds_subst0 p x u hu env0 env1).mpr h1
  | pa1 _ =>
    intro env0 _; simp [L2.Form.holds, PALogic.Spec.PA.Term.eval]
  | pa2 _ _ =>
    intro env0 _ h; simp [L2.Form.holds, PALogic.Spec.PA.Term.eval] at h ⊢; omega
  | pa3 _ =>
    intro env0 _; simp [L2.Form.holds, PALogic.Spec.PA.Term.eval]
  | pa4 _ _ =>
    intro env0 _; simp [L2.Form.holds, PALogic.Spec.PA.Term.eval]; omega
  | pa5 _ =>
    intro env0 _; simp [L2.Form.holds, PALogic.Spec.PA.Term.eval]
  | pa6 _ _ =>
    intro env0 _; simp [L2.Form.holds, PALogic.Spec.PA.Term.eval, Nat.mul_succ]
  | ltZero _ =>
    intro env0 _; simp [L2.Form.holds, PALogic.Spec.PA.Term.eval]
  | ltSucc t u =>
    intro env0 env1
    rw [Pi11Controls.l2_iff_holds, Pi11Controls.l2_or_holds]
    simp only [L2.Form.holds, PALogic.Spec.PA.Term.eval]
    omega
  | ind x p _ h0 hs =>
    intro env0 env1 hp0 hps v
    have hbase : p.holds (env0.update x 0) env1 :=
      (Pi11Controls.holds_subst0 p x .zero h0 env0 env1).mp hp0
    have hstep : ∀ n : Nat,
        p.holds (env0.update x n) env1 → p.holds (env0.update x (n + 1)) env1 := by
      intro n hn
      have hsn := (Pi11Controls.holds_subst0 p x (.succ (.var x)) hs (env0.update x n) env1).mp (hps n hn)
      simp only [PALogic.Spec.PA.Term.eval, PALogic.Spec.PA.Env.update, ite_true] at hsn
      rwa [PAControls.env_update_idem] at hsn
    induction v with
    | zero => exact hbase
    | succ n ih => exact hstep n ih

  | arithComp x X p _ fresh =>
    intro env0 env1
    rw [CodedOmega.arithCA,Pi11Controls.l2_ex1_holds]
    let S : Nat → Prop := fun v => p.holds (env0.update x v) env1
    refine ⟨S,fun v=>?_⟩
    rw [Pi11Controls.l2_iff_holds]
    change (env1.update X S) X ((env0.update x v) x) ↔ p.holds (env0.update x v) (env1.update X S)
    have h : (env1.update X S) X ((env0.update x v) x) = S v := by
      simp [L2.SetEnv.update, PALogic.Spec.PA.Env.update]
    rw [h]
    exact Pi11Controls.holds_update1_of_not_mem p X S fresh (env0.update x v) env1 |>.symm

theorem fullSound {T : L2.Form→Prop} (extra : ∀ q, T q → L2.SentenceTrue q)
    {p : L2.Form} (d : Derives T p) : L2.SentenceTrue p := by
  induction d with
  | ax h => exact fullAxiomSound h
  | extra h => exact extra _ h
  | mp _ _ ih jh => exact fun a b=>ih a b (jh a b)
  | gen0 x _ ih => exact fun a b v=>ih (a.update x v) b
  | gen1 X _ ih => exact fun a b v=>ih a (b.update X v)

#print axioms fullAxiomSound
#print axioms fullSound
end L2Logic.ACA0
