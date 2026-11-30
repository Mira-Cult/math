import Init
import PALogic.MarkedTrace
import L2Logic.Spec

/-!
# `PA ↪ Π¹₁-CA + BI` Embedding, Exact Semantic Faithfulness, Soundness, & Controls

Proves for `L2Logic.L2` and `L2Logic.Pi11CABI`:
1. Syntactic embedding lemmas (`ofPA_freeNumVars`, `ofPA_freeSetVars_nil`,
   `ofPA_safeSubst0`, `ofPA_subst0`) and `pa_embeds_in_pi11_cabi`.
2. Exact semantic preservation (`ofPA_holds_iff`, `ofPA_sentenceTrue_iff`) and
   exact faithfulness for the three canonical `L2` marked-beeping sentences:
   - `infiniteMarkedBeepingSentence_exact`
   - `infiniteMarkedBeepingManyTimesSentence_exact`
   - `notEventuallySilentMarkedSentence_exact`
3. Full standard-model soundness `pi11_cabi_sound` in `(ℕ, Nat → Prop)`,
   including `Π¹₁-CA` and full `L2` Bar Induction (`BI`).
4. Consistency (`pi11_cabi_consistent`) and positive/negative deductive controls
   (`pi11_cabi_derives_finite_marked_beep`, `pi11_cabi_derives_trivial_marked_beeper`,
   `pi11_cabi_derives_notEventuallySilent_iff`,
   `pi11_cabi_not_derives_neg_infiniteMarkedBeeping`,
   `pi11_cabi_not_derives_neg_infiniteMarkedBeepingManyTimes`).
-/

set_option autoImplicit false

namespace L2Logic

open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2

namespace Pi11Controls

/-! ## 1. `PA → L2` Syntactic Embedding & Semantic Equivalence -/

theorem ofPA_freeNumVars (p : PA.Form) :
    (L2.ofPA p).freeNumVars = p.freeVars := by
  induction p with
  | eq _ _ => rfl
  | lt _ _ => rfl
  | imp p q ihp ihq => simp [L2.ofPA, L2.Form.freeNumVars, PA.Form.freeVars, ihp, ihq]
  | neg p ih => simp [L2.ofPA, L2.Form.freeNumVars, PA.Form.freeVars, ih]
  | all x p ih => simp [L2.ofPA, L2.Form.freeNumVars, PA.Form.freeVars, ih]

theorem ofPA_freeSetVars_nil (p : PA.Form) :
    (L2.ofPA p).freeSetVars = [] := by
  induction p with
  | eq _ _ => rfl
  | lt _ _ => rfl
  | imp p q ihp ihq => simp [L2.ofPA, L2.Form.freeSetVars, ihp, ihq]
  | neg p ih => simp [L2.ofPA, L2.Form.freeSetVars, ih]
  | all _ p ih => simp [L2.ofPA, L2.Form.freeSetVars, ih]

theorem ofPA_safeSubst0 (x : Nat) (s : Term) (p : PA.Form) :
    L2.SafeSubst0 x s (L2.ofPA p) ↔ PA.SafeSubst x s p := by
  induction p with
  | eq _ _ => exact Iff.rfl
  | lt _ _ => exact Iff.rfl
  | imp p q ihp ihq => exact and_congr ihp ihq
  | neg p ih => exact ih
  | all y p ih => exact or_congr Iff.rfl (and_congr Iff.rfl ih)

theorem ofPA_subst0 (p : PA.Form) (x : Nat) (s : Term) :
    L2.ofPA (p.subst x s) = (L2.ofPA p).subst0 x s := by
  induction p with
  | eq _ _ => rfl
  | lt _ _ => rfl
  | imp p q ihp ihq => simp [PA.Form.subst, L2.Form.subst0, L2.ofPA, ihp, ihq]
  | neg p ih => simp [PA.Form.subst, L2.Form.subst0, L2.ofPA, ih]
  | all y p ih =>
    by_cases h : y = x
    · simp [PA.Form.subst, L2.Form.subst0, L2.ofPA, h]
    · simp [PA.Form.subst, L2.Form.subst0, L2.ofPA, h, ih]

theorem ofPA_or (p q : PA.Form) :
    L2.ofPA (PA.Form.or p q) = L2.Form.or (L2.ofPA p) (L2.ofPA q) := rfl

theorem ofPA_iff (p q : PA.Form) :
    L2.ofPA (PA.Form.iff p q) = L2.Form.iff (L2.ofPA p) (L2.ofPA q) := rfl

theorem ofPA_inductionAx (x : Nat) (p : PA.Form) :
    L2.ofPA (PA.inductionAx x p) = L2.inductionAx x (L2.ofPA p) := by
  simp [PA.inductionAx, L2.inductionAx, L2.ofPA, ofPA_subst0]

/-! ## 2. `L2` Environment, Freshness, & Substitution Lemmas -/

theorem setEnv_update_idem (senv : SetEnv) (X : Nat) (S T : Nat → Prop) :
    (senv.update X S).update X T = senv.update X T := by
  funext Y
  by_cases hY : Y = X <;> simp [SetEnv.update, hY]

theorem setEnv_update_comm (senv : SetEnv) {X Y : Nat} (hXY : X ≠ Y) (S T : Nat → Prop) :
    (senv.update X S).update Y T = (senv.update Y T).update X S := by
  funext Z
  by_cases hX : Z = X
  · subst hX
    simp [SetEnv.update, hXY]
  · by_cases hY : Z = Y
    · subst hY
      simp [SetEnv.update, hXY.symm]
    · simp [SetEnv.update, hX, hY]

theorem holds_update0_of_not_mem (p : L2.Form) (x v : Nat)
    (hx : x ∉ p.freeNumVars) :
    ∀ (env0 : Env) (env1 : SetEnv), p.holds (env0.update x v) env1 ↔ p.holds env0 env1 := by
  induction p with
  | eq t u =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    simp [L2.Form.holds, eval_update_of_not_mem env0 t x v hx.1,
          eval_update_of_not_mem env0 u x v hx.2]
  | lt t u =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    simp [L2.Form.holds, eval_update_of_not_mem env0 t x v hx.1,
          eval_update_of_not_mem env0 u x v hx.2]
  | mem t X =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    simp [L2.Form.holds, eval_update_of_not_mem env0 t x v hx]
  | imp p q ihp ihq =>
    intro env0 env1
    simp only [L2.Form.freeNumVars, List.mem_append, not_or] at hx
    change (p.holds (env0.update x v) env1 → q.holds (env0.update x v) env1) ↔
           (p.holds env0 env1 → q.holds env0 env1)
    rw [ihp hx.1 env0 env1, ihq hx.2 env0 env1]
  | neg p ih =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    change (¬ p.holds (env0.update x v) env1) ↔ (¬ p.holds env0 env1)
    rw [ih hx env0 env1]
  | all0 y p ih =>
    intro env0 env1
    change (∀ w : Nat, p.holds ((env0.update x v).update y w) env1) ↔
           (∀ w : Nat, p.holds (env0.update y w) env1)
    by_cases hyx : y = x
    · subst hyx
      simp only [env_update_idem]
    · have hx' : x ∉ p.freeNumVars := by
        intro hmem
        apply hx
        simp [L2.Form.freeNumVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hyx]
      constructor
      · intro h w
        have hw := h w
        rw [env_update_comm env0 (Ne.symm hyx) v w] at hw
        exact (ih hx' (env0.update y w) env1).mp hw
      · intro h w
        rw [env_update_comm env0 (Ne.symm hyx) v w]
        exact (ih hx' (env0.update y w) env1).mpr (h w)
  | all1 X p ih =>
    intro env0 env1
    simp only [L2.Form.freeNumVars] at hx
    change (∀ S : Nat → Prop, p.holds (env0.update x v) (env1.update X S)) ↔
           (∀ S : Nat → Prop, p.holds env0 (env1.update X S))
    constructor
    · intro h S
      exact (ih hx env0 (env1.update X S)).mp (h S)
    · intro h S
      exact (ih hx env0 (env1.update X S)).mpr (h S)

theorem holds_update1_of_not_mem (p : L2.Form) (X : Nat) (S : Nat → Prop)
    (hX : X ∉ p.freeSetVars) :
    ∀ (env0 : Env) (env1 : SetEnv), p.holds env0 (env1.update X S) ↔ p.holds env0 env1 := by
  induction p with
  | eq t u =>
    intro _ _; exact Iff.rfl
  | lt t u =>
    intro _ _; exact Iff.rfl
  | mem t Y =>
    intro env0 env1
    have hne : Y ≠ X := by
      intro h; apply hX; subst h; simp [L2.Form.freeSetVars]
    simp [L2.Form.holds, SetEnv.update, hne]
  | imp p q ihp ihq =>
    intro env0 env1
    simp only [L2.Form.freeSetVars, List.mem_append, not_or] at hX
    change (p.holds env0 (env1.update X S) → q.holds env0 (env1.update X S)) ↔
           (p.holds env0 env1 → q.holds env0 env1)
    rw [ihp hX.1 env0 env1, ihq hX.2 env0 env1]
  | neg p ih =>
    intro env0 env1
    simp only [L2.Form.freeSetVars] at hX
    change (¬ p.holds env0 (env1.update X S)) ↔ (¬ p.holds env0 env1)
    rw [ih hX env0 env1]
  | all0 x p ih =>
    intro env0 env1
    simp only [L2.Form.freeSetVars] at hX
    change (∀ w : Nat, p.holds (env0.update x w) (env1.update X S)) ↔
           (∀ w : Nat, p.holds (env0.update x w) env1)
    constructor
    · intro h w
      exact (ih hX (env0.update x w) env1).mp (h w)
    · intro h w
      exact (ih hX (env0.update x w) env1).mpr (h w)
  | all1 Y p ih =>
    intro env0 env1
    change (∀ T : Nat → Prop, p.holds env0 ((env1.update X S).update Y T)) ↔
           (∀ T : Nat → Prop, p.holds env0 (env1.update Y T))
    by_cases hYX : Y = X
    · subst hYX
      simp only [setEnv_update_idem]
    · have hX' : X ∉ p.freeSetVars := by
        intro hmem
        apply hX
        simp [L2.Form.freeSetVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hYX]
      constructor
      · intro h T
        have hT := h T
        rw [setEnv_update_comm env1 (Ne.symm hYX) S T] at hT
        exact (ih hX' env0 (env1.update Y T)).mp hT
      · intro h T
        rw [setEnv_update_comm env1 (Ne.symm hYX) S T]
        exact (ih hX' env0 (env1.update Y T)).mpr (h T)

theorem holds_subst0 (p : L2.Form) (x : Nat) (s : Term) (hs : L2.SafeSubst0 x s p) :
    ∀ (env0 : Env) (env1 : SetEnv),
      (p.subst0 x s).holds env0 env1 ↔ p.holds (env0.update x (s.eval env0)) env1 := by
  induction p with
  | eq t u =>
    intro env0 env1
    simp [L2.Form.subst0, L2.Form.holds, eval_subst]
  | lt t u =>
    intro env0 env1
    simp [L2.Form.subst0, L2.Form.holds, eval_subst]
  | mem t X =>
    intro env0 env1
    simp [L2.Form.subst0, L2.Form.holds, eval_subst]
  | imp p q ihp ihq =>
    intro env0 env1
    obtain ⟨hsp, hsq⟩ := hs
    change ((p.subst0 x s).holds env0 env1 → (q.subst0 x s).holds env0 env1) ↔
           (p.holds (env0.update x (s.eval env0)) env1 → q.holds (env0.update x (s.eval env0)) env1)
    rw [ihp hsp env0 env1, ihq hsq env0 env1]
  | neg p ih =>
    intro env0 env1
    change (¬ (p.subst0 x s).holds env0 env1) ↔ (¬ p.holds (env0.update x (s.eval env0)) env1)
    rw [ih hs env0 env1]
  | all0 y p ih =>
    intro env0 env1
    by_cases hyx : y = x
    · subst hyx
      simp only [L2.Form.subst0, ite_true]
      change (∀ w : Nat, p.holds (env0.update y w) env1) ↔
             (∀ w : Nat, p.holds ((env0.update y (s.eval env0)).update y w) env1)
      simp only [env_update_idem]
    · rcases hs with heq | ⟨hynot, hsp⟩
      · exact False.elim (hyx heq)
      · simp only [L2.Form.subst0, if_neg hyx]
        change (∀ w : Nat, (p.subst0 x s).holds (env0.update y w) env1) ↔
               (∀ w : Nat, p.holds ((env0.update x (s.eval env0)).update y w) env1)
        constructor
        · intro h w
          have hw := (ih hsp (env0.update y w) env1).mp (h w)
          rw [eval_update_of_not_mem env0 s y w hynot,
              env_update_comm env0 hyx w (s.eval env0)] at hw
          exact hw
        · intro h w
          apply (ih hsp (env0.update y w) env1).mpr
          rw [eval_update_of_not_mem env0 s y w hynot,
              env_update_comm env0 hyx w (s.eval env0)]
          exact h w
  | all1 X p ih =>
    intro env0 env1
    change (∀ S : Nat → Prop, (p.subst0 x s).holds env0 (env1.update X S)) ↔
           (∀ S : Nat → Prop, p.holds (env0.update x (s.eval env0)) (env1.update X S))
    constructor
    · intro h S
      exact (ih hs env0 (env1.update X S)).mp (h S)
    · intro h S
      exact (ih hs env0 (env1.update X S)).mpr (h S)

theorem holds_subst1 (p : L2.Form) (X Y : Nat) (hs : L2.SafeSubst1 X Y p) :
    ∀ (env0 : Env) (env1 : SetEnv),
      (p.subst1 X Y).holds env0 env1 ↔ p.holds env0 (env1.update X (env1 Y)) := by
  induction p with
  | eq t u =>
    intro _ _; exact Iff.rfl
  | lt t u =>
    intro _ _; exact Iff.rfl
  | mem t Z =>
    intro env0 env1
    by_cases hZX : Z = X
    · subst hZX
      simp [L2.Form.subst1, L2.Form.holds, SetEnv.update]
    · simp [L2.Form.subst1, L2.Form.holds, SetEnv.update, hZX]
  | imp p q ihp ihq =>
    intro env0 env1
    obtain ⟨hsp, hsq⟩ := hs
    change ((p.subst1 X Y).holds env0 env1 → (q.subst1 X Y).holds env0 env1) ↔
           (p.holds env0 (env1.update X (env1 Y)) → q.holds env0 (env1.update X (env1 Y)))
    rw [ihp hsp env0 env1, ihq hsq env0 env1]
  | neg p ih =>
    intro env0 env1
    change (¬ (p.subst1 X Y).holds env0 env1) ↔ (¬ p.holds env0 (env1.update X (env1 Y)))
    rw [ih hs env0 env1]
  | all0 x p ih =>
    intro env0 env1
    change (∀ w : Nat, (p.subst1 X Y).holds (env0.update x w) env1) ↔
           (∀ w : Nat, p.holds (env0.update x w) (env1.update X (env1 Y)))
    constructor
    · intro h w
      exact (ih hs (env0.update x w) env1).mp (h w)
    · intro h w
      exact (ih hs (env0.update x w) env1).mpr (h w)
  | all1 Z p ih =>
    intro env0 env1
    by_cases hZX : Z = X
    · subst hZX
      simp only [L2.Form.subst1, ite_true]
      change (∀ S : Nat → Prop, p.holds env0 (env1.update Z S)) ↔
             (∀ S : Nat → Prop, p.holds env0 ((env1.update Z (env1 Y)).update Z S))
      simp only [setEnv_update_idem]
    · rcases hs with heq | ⟨hZY, hsp⟩
      · exact False.elim (hZX heq)
      · simp only [L2.Form.subst1, if_neg hZX]
        change (∀ S : Nat → Prop, (p.subst1 X Y).holds env0 (env1.update Z S)) ↔
               (∀ S : Nat → Prop, p.holds env0 ((env1.update X (env1 Y)).update Z S))
        constructor
        · intro h S
          have hS := (ih hsp env0 (env1.update Z S)).mp (h S)
          have hY : (env1.update Z S) Y = env1 Y := by simp [SetEnv.update, Ne.symm hZY]
          rw [hY, setEnv_update_comm env1 hZX S (env1 Y)] at hS
          exact hS
        · intro h S
          apply (ih hsp env0 (env1.update Z S)).mpr
          have hY : (env1.update Z S) Y = env1 Y := by simp [SetEnv.update, Ne.symm hZY]
          rw [hY, setEnv_update_comm env1 hZX S (env1 Y)]
          exact h S

theorem l2_or_holds (env0 : Env) (env1 : SetEnv) (p q : L2.Form) :
    (L2.Form.or p q).holds env0 env1 ↔ (p.holds env0 env1 ∨ q.holds env0 env1) := by
  change (¬ p.holds env0 env1 → q.holds env0 env1) ↔ (p.holds env0 env1 ∨ q.holds env0 env1)
  constructor
  · intro h
    by_cases hp : p.holds env0 env1
    · exact .inl hp
    · exact .inr (h hp)
  · intro h hnp
    rcases h with hp | hq
    · exact False.elim (hnp hp)
    · exact hq

theorem l2_and_holds (env0 : Env) (env1 : SetEnv) (p q : L2.Form) :
    (L2.Form.and p q).holds env0 env1 ↔ (p.holds env0 env1 ∧ q.holds env0 env1) := by
  change ¬ (p.holds env0 env1 → ¬ q.holds env0 env1) ↔ (p.holds env0 env1 ∧ q.holds env0 env1)
  constructor
  · intro h
    by_cases hp : p.holds env0 env1
    · by_cases hq : q.holds env0 env1
      · exact ⟨hp, hq⟩
      · exact False.elim (h (fun _ => hq))
    · exact False.elim (h (fun hp' => False.elim (hp hp')))
  · rintro ⟨hp, hq⟩ himp
    exact himp hp hq

theorem l2_iff_holds (env0 : Env) (env1 : SetEnv) (p q : L2.Form) :
    (L2.Form.iff p q).holds env0 env1 ↔ (p.holds env0 env1 ↔ q.holds env0 env1) := by
  unfold L2.Form.iff
  rw [l2_and_holds]
  change (p.holds env0 env1 → q.holds env0 env1) ∧ (q.holds env0 env1 → p.holds env0 env1) ↔ _
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem l2_ex1_holds (env0 : Env) (env1 : SetEnv) (X : Nat) (p : L2.Form) :
    (L2.Form.ex1 X p).holds env0 env1 ↔ ∃ S : Nat → Prop, p.holds env0 (env1.update X S) := by
  change ¬ (∀ S : Nat → Prop, ¬ p.holds env0 (env1.update X S)) ↔
         ∃ S : Nat → Prop, p.holds env0 (env1.update X S)
  constructor
  · intro h
    exact Classical.byContradiction fun hnex => h (fun S hp => hnex ⟨S, hp⟩)
  · rintro ⟨S, hp⟩ hall
    exact hall S hp

end Pi11Controls

/-! ## Exported Theorems -/

theorem ofPA_freeNumVars (p : PALogic.Spec.PA.Form) :
    (L2.ofPA p).freeNumVars = p.freeVars :=
  Pi11Controls.ofPA_freeNumVars p

theorem ofPA_freeSetVars_nil (p : PALogic.Spec.PA.Form) :
    (L2.ofPA p).freeSetVars = [] :=
  Pi11Controls.ofPA_freeSetVars_nil p

theorem ofPA_safeSubst0 (x : Nat) (s : PALogic.Spec.PA.Term) (p : PALogic.Spec.PA.Form) :
    L2.SafeSubst0 x s (L2.ofPA p) ↔ PALogic.Spec.PA.SafeSubst x s p :=
  Pi11Controls.ofPA_safeSubst0 x s p

theorem ofPA_subst0 (p : PALogic.Spec.PA.Form) (x : Nat) (s : PALogic.Spec.PA.Term) :
    L2.ofPA (p.subst x s) = (L2.ofPA p).subst0 x s :=
  Pi11Controls.ofPA_subst0 p x s

/-- First-order `PA.Derives` embeds faithfully into `Pi11CABI.Derives` via `L2.ofPA`. -/
theorem pa_embeds_in_pi11_cabi {p : PALogic.Spec.PA.Form} (h : PALogic.Spec.PA.Derives p) :
    Pi11CABI.Derives (L2.ofPA p) := by
  induction h with
  | mp _ _ ih1 ih2 =>
    exact Pi11CABI.Derives.mp ih1 ih2
  | gen x _ ih =>
    exact Pi11CABI.Derives.gen0 x ih
  | k1 p q =>
    exact Pi11CABI.Derives.k1 (L2.ofPA p) (L2.ofPA q)
  | k2 p q r =>
    exact Pi11CABI.Derives.k2 (L2.ofPA p) (L2.ofPA q) (L2.ofPA r)
  | k3 p q =>
    exact Pi11CABI.Derives.k3 (L2.ofPA p) (L2.ofPA q)
  | allDist x p q =>
    exact Pi11CABI.Derives.all0Dist x (L2.ofPA p) (L2.ofPA q)
  | allVacuous x p hx =>
    exact Pi11CABI.Derives.all0Vacuous x (L2.ofPA p) (by rw [ofPA_freeNumVars]; exact hx)
  | allElim x t p hs =>
    change Pi11CABI.Derives (.imp (.all0 x (L2.ofPA p)) (L2.ofPA (p.subst x t)))
    rw [ofPA_subst0]
    exact Pi11CABI.Derives.all0Elim x t (L2.ofPA p) ((ofPA_safeSubst0 x t p).mpr hs)
  | eqRefl t =>
    exact Pi11CABI.Derives.eqRefl t
  | eqSubst x t u p ht hu =>
    change Pi11CABI.Derives
      (.imp (.eq t u) (.imp (L2.ofPA (p.subst x t)) (L2.ofPA (p.subst x u))))
    simp only [ofPA_subst0]
    exact Pi11CABI.Derives.eqSubst x t u (L2.ofPA p)
      ((ofPA_safeSubst0 x t p).mpr ht) ((ofPA_safeSubst0 x u p).mpr hu)
  | pa1 t =>
    exact Pi11CABI.Derives.pa1 t
  | pa2 t u =>
    exact Pi11CABI.Derives.pa2 t u
  | pa3 t =>
    exact Pi11CABI.Derives.pa3 t
  | pa4 t u =>
    exact Pi11CABI.Derives.pa4 t u
  | pa5 t =>
    exact Pi11CABI.Derives.pa5 t
  | pa6 t u =>
    exact Pi11CABI.Derives.pa6 t u
  | ltZero t =>
    exact Pi11CABI.Derives.ltZero t
  | ltSucc t u =>
    rw [Pi11Controls.ofPA_iff, Pi11Controls.ofPA_or]
    exact Pi11CABI.Derives.ltSucc t u
  | ind x p h0 hs =>
    rw [Pi11Controls.ofPA_inductionAx]
    exact Pi11CABI.Derives.ind x (L2.ofPA p)
      ((ofPA_safeSubst0 x .zero p).mpr h0) ((ofPA_safeSubst0 x (.succ (.var x)) p).mpr hs)

theorem ofPA_holds_iff (p : PALogic.Spec.PA.Form) (env0 : PALogic.Spec.PA.Env) (env1 : L2.SetEnv) :
    (L2.ofPA p).holds env0 env1 ↔ p.holds env0 := by
  induction p generalizing env0 with
  | eq _ _ => exact Iff.rfl
  | lt _ _ => exact Iff.rfl
  | imp p q ihp ihq =>
    change ((L2.ofPA p).holds env0 env1 → (L2.ofPA q).holds env0 env1) ↔
           (p.holds env0 → q.holds env0)
    rw [ihp env0, ihq env0]
  | neg p ih =>
    change (¬ (L2.ofPA p).holds env0 env1) ↔ (¬ p.holds env0)
    rw [ih env0]
  | all x p ih =>
    change (∀ v : Nat, (L2.ofPA p).holds (env0.update x v) env1) ↔
           (∀ v : Nat, p.holds (env0.update x v))
    exact forall_congr' fun v => ih (env0.update x v)

theorem ofPA_sentenceTrue_iff (p : PALogic.Spec.PA.Form) :
    L2.SentenceTrue (L2.ofPA p) ↔ PALogic.Spec.PA.SentenceTrue p := by
  unfold L2.SentenceTrue PALogic.Spec.PA.SentenceTrue
  constructor
  · intro h env0
    exact (ofPA_holds_iff p env0 (fun _ _ => False)).mp (h env0 (fun _ _ => False))
  · intro h env0 env1
    exact (ofPA_holds_iff p env0 env1).mpr (h env0)

theorem infiniteMarkedBeepingSentence_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    L2.SentenceTrue (infiniteMarkedBeepingSentence M qMark symMark) ↔
      Spec.MarkedBeepsInfinitelyOften M qMark symMark := by
  unfold infiniteMarkedBeepingSentence
  rw [ofPA_sentenceTrue_iff, markedBeepsInfinitelyOftenForm_exact]

theorem infiniteMarkedBeepingManyTimesSentence_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    L2.SentenceTrue (infiniteMarkedBeepingManyTimesSentence M qMark symMark) ↔
      Spec.MarkedBeepsInfinitelyManyTimes M qMark symMark := by
  unfold infiniteMarkedBeepingManyTimesSentence
  rw [ofPA_sentenceTrue_iff, markedBeepsInfinitelyManyTimesForm_exact]

theorem notEventuallySilentMarkedSentence_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    L2.SentenceTrue (notEventuallySilentMarkedSentence M qMark symMark) ↔
      Spec.MarkedBeepsInfinitelyOften M qMark symMark := by
  unfold notEventuallySilentMarkedSentence
  rw [ofPA_sentenceTrue_iff, markedNotEventuallySilentForm_exact]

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

theorem pi11_cabi_derives_finite_marked_beep
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) (t : Nat)
    (h : Spec.MarkedBeepAt M qMark symMark t) :
    Pi11CABI.Derives (L2.ofPA (Spec.markedBeepAtNumeralForm M qMark symMark t)) :=
  pa_embeds_in_pi11_cabi (pa_derives_finite_marked_beep M qMark symMark t h)

theorem pi11_cabi_derives_trivial_marked_beeper :
    Pi11CABI.Derives (infiniteMarkedBeepingSentence Spec.trivialBeeper 0 false) :=
  pa_embeds_in_pi11_cabi pa_derives_trivial_marked_beeper

theorem pi11_cabi_derives_notEventuallySilent_iff
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Pi11CABI.Derives (notEventuallySilentMarkedSentence M qMark symMark) ↔
      Pi11CABI.Derives (infiniteMarkedBeepingSentence M qMark symMark) :=
  ⟨fun h => Pi11CABI.Derives.mp
      (pa_embeds_in_pi11_cabi (markedNotEventuallySilent_imp_infinitelyOften M qMark symMark)) h,
   fun h => Pi11CABI.Derives.mp
      (pa_embeds_in_pi11_cabi (markedInfinitelyOften_imp_notEventuallySilent M qMark symMark)) h⟩

theorem pi11_cabi_not_derives_neg_infiniteMarkedBeeping
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (h : Spec.MarkedBeepsInfinitelyOften M qMark symMark) :
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingSentence M qMark symMark)) := by
  intro hder
  have htrue := (infiniteMarkedBeepingSentence_exact M qMark symMark).mpr h
    PAControls.env0 (fun _ _ => False)
  exact pi11_cabi_sound hder PAControls.env0 (fun _ _ => False) htrue

theorem pi11_cabi_not_derives_neg_infiniteMarkedBeepingManyTimes
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (h : Spec.MarkedBeepsInfinitelyManyTimes M qMark symMark) :
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingManyTimesSentence M qMark symMark)) := by
  intro hder
  have htrue := (infiniteMarkedBeepingManyTimesSentence_exact M qMark symMark).mpr h
    PAControls.env0 (fun _ _ => False)
  exact pi11_cabi_sound hder PAControls.env0 (fun _ _ => False) htrue

end L2Logic
