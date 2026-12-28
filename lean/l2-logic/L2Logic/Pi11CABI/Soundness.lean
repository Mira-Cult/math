import L2Logic.Semantics
import L2Logic.Pi11CABI.Hilbert

/-! Standard full-model soundness and consistency of Π¹₁-CA + BI. -/
set_option autoImplicit false

namespace L2Logic
open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2

/-- Full standard-model soundness of `Π¹₁-CA + BI` over `(ℕ, Nat → Prop)`. -/
theorem pi11_cabi_sound {p : L2.Form} (h : Pi11CABI.Derives p) :
    L2.SentenceTrue p := by
  induction h with
  | mp _ _ ih1 ih2 =>
    exact fun env0 env1 => ih1 env0 env1 (ih2 env0 env1)
  | gen0 x _ ih =>
    exact fun env0 env1 v => ih (env0.update x v) env1
  | gen1 X _ ih =>
    exact fun env0 env1 S => ih env0 (env1.update X S)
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
  | ind x p h0 hs =>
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
  | pi11_ca xVar XVar YVar α _ hne hfresh =>
    intro env0 env1
    unfold L2.pi11CAAx
    rw [Pi11Controls.l2_ex1_holds]
    let S : Nat → Prop := fun v =>
      ∀ SY : Nat → Prop, α.holds (env0.update xVar v) (env1.update YVar SY)
    refine ⟨S, fun v => ?_⟩
    rw [Pi11Controls.l2_iff_holds]
    change (env1.update XVar S) XVar ((env0.update xVar v) xVar) ↔
           ∀ SY : Nat → Prop, α.holds (env0.update xVar v) ((env1.update XVar S).update YVar SY)
    have hlhs : (env1.update XVar S) XVar ((env0.update xVar v) xVar) = S v := by
      simp [L2.SetEnv.update, PALogic.Spec.PA.Env.update]
    rw [hlhs]
    constructor
    · intro hS SY
      rw [Pi11Controls.setEnv_update_comm env1 hne S SY]
      exact (Pi11Controls.holds_update1_of_not_mem α XVar S hfresh
        (env0.update xVar v) (env1.update YVar SY)).mpr (hS SY)
    · intro hSY SY
      have h1 := hSY SY
      rw [Pi11Controls.setEnv_update_comm env1 hne S SY] at h1
      exact (Pi11Controls.holds_update1_of_not_mem α XVar S hfresh
        (env0.update xVar v) (env1.update YVar SY)).mp h1
  | bi prec yVar xVar XVar ψ _ hyx hX hy hs =>
    intro env0 env1 hwf hprog
    let S : Nat → Prop := fun v => ψ.holds (env0.update xVar v) env1
    have hwfS := hwf S
    change (L2.progSetForm prec yVar xVar XVar).holds env0 (env1.update XVar S) →
           ∀ v : Nat, (env1.update XVar S) XVar ((env0.update xVar v) xVar) at hwfS
    have hprogSet : (L2.progSetForm prec yVar xVar XVar).holds env0 (env1.update XVar S) := by
      intro v hprec
      change (env1.update XVar S) XVar ((env0.update xVar v) xVar)
      have hmem_v : (env1.update XVar S) XVar ((env0.update xVar v) xVar) = S v := by
        simp [L2.SetEnv.update, PALogic.Spec.PA.Env.update]
      rw [hmem_v]
      apply hprog v
      intro w hwprec
      have hwprec' : prec.holds ((env0.update xVar v).update yVar w) (env1.update XVar S) :=
        (Pi11Controls.holds_update1_of_not_mem prec XVar S hX
          ((env0.update xVar v).update yVar w) env1).mpr hwprec
      have hSw := hprec w hwprec'
      change (env1.update XVar S) XVar (((env0.update xVar v).update yVar w) yVar) at hSw
      have hmem_w :
          (env1.update XVar S) XVar (((env0.update xVar v).update yVar w) yVar) = S w := by
        simp [L2.SetEnv.update, PALogic.Spec.PA.Env.update]
      rw [hmem_w] at hSw
      apply (Pi11Controls.holds_subst0 ψ xVar (.var yVar) hs
        ((env0.update xVar v).update yVar w) env1).mpr
      have heval_y : (PALogic.Spec.PA.Term.var yVar).eval ((env0.update xVar v).update yVar w) = w := by
        simp [PALogic.Spec.PA.Term.eval, PALogic.Spec.PA.Env.update]
      rw [heval_y, PAControls.env_update_comm (env0.update xVar v) hyx w w,
          PAControls.env_update_idem]
      exact (Pi11Controls.holds_update0_of_not_mem ψ yVar w hy
        (env0.update xVar w) env1).mpr hSw
    have hallS := hwfS hprogSet
    intro v
    have hv := hallS v
    simpa [L2.SetEnv.update, PALogic.Spec.PA.Env.update, S] using hv

/-- Consistency of `Π¹₁-CA + BI`. -/
theorem pi11_cabi_consistent : ¬ Pi11CABI.Derives L2.Form.bot := by
  intro h
  exact pi11_cabi_sound h PAControls.env0 (fun _ _ => False) rfl

end L2Logic
