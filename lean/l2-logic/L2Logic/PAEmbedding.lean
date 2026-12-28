import L2Logic.Semantics
import L2Logic.Pi11CABI.Hilbert
import PALogic.Hilbert

/-! PA embedding: syntax, semantic faithfulness, and derivation translation. -/
set_option autoImplicit false

namespace L2Logic
open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2

namespace Pi11Controls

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

end Pi11Controls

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

end L2Logic
