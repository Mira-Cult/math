import PALogic.FormulaLists

/-! # Standard-model formula and term evaluation -/
set_option autoImplicit false

namespace PALogic.PATrace
open Spec.PA Spec.TraceEncoding
/-! ## 2. PA Formula & Term Evaluation Helpers -/

theorem eval_num (env : Env) (n : Nat) : (Term.num n).eval env = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Term.num, Term.eval, ih]

theorem vars_num (n : Nat) : (Term.num n).vars = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Term.num, Term.vars] using ih

theorem eval_update_of_not_mem (env : Env) (t : Term) (x v : Nat)
    (hx : x ∉ t.vars) : t.eval (env.update x v) = t.eval env := by
  induction t with
  | var i =>
    have hne : i ≠ x := by
      intro h; apply hx; subst h; simp [Term.vars]
    simp [Term.eval, Env.update, hne]
  | zero => rfl
  | succ t ih =>
    simp only [Term.vars] at hx
    simp [Term.eval, ih hx]
  | add t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.eval, iht hx.1, ihu hx.2]
  | mul t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.eval, iht hx.1, ihu hx.2]

theorem eval_update_of_vars_lt (env : Env) (t : Term) (bound x v : Nat)
    (ht : ∀ w ∈ t.vars, w < bound) (hx : bound ≤ x) :
    t.eval (env.update x v) = t.eval env := by
  apply eval_update_of_not_mem
  intro hmem
  have hlt := ht x hmem
  omega

theorem top_holds (env : Env) : Form.top.holds env ↔ True := by
  simp [Form.top, Form.holds, Term.eval]

theorem bot_holds (env : Env) : Form.bot.holds env ↔ False := by
  simp [Form.bot, Form.holds, Term.eval]

theorem or_holds (env : Env) (p q : Form) :
    (Form.or p q).holds env ↔ (p.holds env ∨ q.holds env) := by
  change (¬ p.holds env → q.holds env) ↔ (p.holds env ∨ q.holds env)
  constructor
  · intro h
    by_cases hp : p.holds env
    · exact .inl hp
    · exact .inr (h hp)
  · intro h hnp
    rcases h with hp | hq
    · exact False.elim (hnp hp)
    · exact hq

theorem and_holds (env : Env) (p q : Form) :
    (Form.and p q).holds env ↔ (p.holds env ∧ q.holds env) := by
  change ¬ (p.holds env → ¬ q.holds env) ↔ (p.holds env ∧ q.holds env)
  constructor
  · intro h
    by_cases hp : p.holds env
    · by_cases hq : q.holds env
      · exact ⟨hp, hq⟩
      · exact False.elim (h (fun _ => hq))
    · exact False.elim (h (fun hp' => False.elim (hp hp')))
  · rintro ⟨hp, hq⟩ himp
    exact himp hp hq

theorem iff_holds (env : Env) (p q : Form) :
    (Form.iff p q).holds env ↔ (p.holds env ↔ q.holds env) := by
  unfold Form.iff
  rw [and_holds]
  change (p.holds env → q.holds env) ∧ (q.holds env → p.holds env) ↔ _
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem ex_holds (env : Env) (x : Nat) (p : Form) :
    (Form.ex x p).holds env ↔ ∃ v : Nat, p.holds (env.update x v) := by
  change ¬ (∀ v : Nat, ¬ p.holds (env.update x v)) ↔ ∃ v : Nat, p.holds (env.update x v)
  constructor
  · intro h
    exact Classical.byContradiction fun hnex =>
      h (fun v hp => hnex ⟨v, hp⟩)
  · rintro ⟨v, hp⟩ hall
    exact hall v hp

theorem le_holds (env : Env) (t u : Term) :
    (Form.le t u).holds env ↔ t.eval env ≤ u.eval env := by
  change t.eval env < u.eval env + 1 ↔ t.eval env ≤ u.eval env
  omega

theorem bAll_holds (env : Env) (x : Nat) (bound : Term) (p : Form)
    (hx : x ∉ bound.vars) :
    (Form.bAll x bound p).holds env ↔ ∀ v : Nat, v < bound.eval env → p.holds (env.update x v) := by
  change (∀ v : Nat, (Term.var x).eval (env.update x v) < bound.eval (env.update x v) →
      p.holds (env.update x v)) ↔ _
  constructor
  · intro h v hv
    apply h v
    rw [eval_update_of_not_mem env bound x v hx]
    simpa [Term.eval, Env.update] using hv
  · intro h v hv
    rw [eval_update_of_not_mem env bound x v hx] at hv
    simp only [Term.eval, Env.update, ite_true] at hv
    exact h v hv

theorem bEx_holds (env : Env) (x : Nat) (bound : Term) (p : Form)
    (hx : x ∉ bound.vars) :
    (Form.bEx x bound p).holds env ↔ ∃ v : Nat, v < bound.eval env ∧ p.holds (env.update x v) := by
  unfold Form.bEx
  rw [ex_holds]
  constructor
  · rintro ⟨v, hv⟩
    rw [and_holds] at hv
    obtain ⟨hlt, hp⟩ := hv
    change (Term.var x).eval (env.update x v) < bound.eval (env.update x v) at hlt
    rw [eval_update_of_not_mem env bound x v hx] at hlt
    simp only [Term.eval, Env.update, ite_true] at hlt
    exact ⟨v, hlt, hp⟩
  · rintro ⟨v, hlt, hp⟩
    refine ⟨v, (and_holds _ _ _).mpr ⟨?_, hp⟩⟩
    change (Term.var x).eval (env.update x v) < bound.eval (env.update x v)
    rw [eval_update_of_not_mem env bound x v hx]
    simpa [Term.eval, Env.update] using hlt

theorem conjList_holds (env : Env) (fs : List Form) :
    (conjList fs).holds env ↔ ∀ f ∈ fs, f.holds env := by
  induction fs with
  | nil =>
    simp [conjList, top_holds]
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp [conjList]
    | cons g gs =>
      change (Form.and f (conjList (g :: gs))).holds env ↔ _
      rw [and_holds, ih]
      constructor
      · rintro ⟨hf, hrest⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hf
        · exact hrest x hmem
      · intro h
        exact ⟨h f (.head _), fun x hx => h x (.tail _ hx)⟩

theorem conjList3_holds (env : Env) (a b c : Form) :
    (conjList [a, b, c]).holds env ↔ a.holds env ∧ b.holds env ∧ c.holds env := by
  change (Form.and a (Form.and b c)).holds env ↔ _
  rw [and_holds, and_holds]

theorem conjList4_holds (env : Env) (a b c d : Form) :
    (conjList [a, b, c, d]).holds env ↔ a.holds env ∧ b.holds env ∧ c.holds env ∧ d.holds env := by
  change (Form.and a (Form.and b (Form.and c d))).holds env ↔ _
  rw [and_holds, and_holds, and_holds]

theorem disjList_holds (env : Env) (fs : List Form) :
    (disjList fs).holds env ↔ ∃ f ∈ fs, f.holds env := by
  induction fs with
  | nil =>
    simp [disjList, bot_holds]
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp [disjList]
    | cons g gs =>
      change (Form.or f (disjList (g :: gs))).holds env ↔ _
      rw [or_holds, ih]
      constructor
      · rintro (hf | ⟨x, hx, hxh⟩)
        · exact ⟨f, .head _, hf⟩
        · exact ⟨x, .tail _ hx, hxh⟩
      · rintro ⟨x, hx, hxh⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact .inl hxh
        · exact .inr ⟨x, hmem, hxh⟩


end PALogic.PATrace

namespace PALogic.PAControls
open Spec.PA Spec.TraceEncoding PATrace
/-! ## 1. Substitution & Standard-Model Soundness Helpers -/

theorem eval_subst (env : Env) (t : Term) (x : Nat) (s : Term) :
    (t.subst x s).eval env = t.eval (env.update x (s.eval env)) := by
  induction t with
  | var j =>
    by_cases hj : j = x <;> simp [Term.subst, Term.eval, Env.update, hj]
  | zero => rfl
  | succ t ih => simp [Term.subst, Term.eval, ih]
  | add t u iht ihu => simp [Term.subst, Term.eval, iht, ihu]
  | mul t u iht ihu => simp [Term.subst, Term.eval, iht, ihu]

theorem env_update_idem (env : Env) (x v w : Nat) :
    (env.update x v).update x w = env.update x w := by
  funext y
  by_cases hy : y = x <;> simp [Env.update, hy]

theorem env_update_comm (env : Env) {x y : Nat} (hxy : x ≠ y) (v w : Nat) :
    (env.update x v).update y w = (env.update y w).update x v := by
  funext z
  by_cases hx : z = x
  · subst hx
    simp [Env.update, hxy]
  · by_cases hy : z = y
    · subst hy
      simp [Env.update, hxy.symm]
    · simp [Env.update, hx, hy]

theorem holds_update_of_not_mem (p : Form) (x v : Nat)
    (hx : x ∉ p.freeVars) : ∀ env : Env, p.holds (env.update x v) ↔ p.holds env := by
  induction p with
  | eq t u =>
    intro env
    simp only [Form.freeVars, List.mem_append, not_or] at hx
    simp [Form.holds, eval_update_of_not_mem env t x v hx.1,
          eval_update_of_not_mem env u x v hx.2]
  | lt t u =>
    intro env
    simp only [Form.freeVars, List.mem_append, not_or] at hx
    simp [Form.holds, eval_update_of_not_mem env t x v hx.1,
          eval_update_of_not_mem env u x v hx.2]
  | imp p q ihp ihq =>
    intro env
    simp only [Form.freeVars, List.mem_append, not_or] at hx
    change (p.holds (env.update x v) → q.holds (env.update x v)) ↔ (p.holds env → q.holds env)
    rw [ihp hx.1 env, ihq hx.2 env]
  | neg p ih =>
    intro env
    simp only [Form.freeVars] at hx
    change (¬ p.holds (env.update x v)) ↔ (¬ p.holds env)
    rw [ih hx env]
  | all y p ih =>
    intro env
    change (∀ w : Nat, p.holds ((env.update x v).update y w)) ↔
           (∀ w : Nat, p.holds (env.update y w))
    by_cases hyx : y = x
    · subst hyx
      simp only [env_update_idem]
    · have hx' : x ∉ p.freeVars := by
        intro hmem
        apply hx
        simp [Form.freeVars, List.mem_filter, hmem, bne_iff_ne, Ne.symm hyx]
      constructor
      · intro h w
        have hw := h w
        rw [env_update_comm env (Ne.symm hyx) v w] at hw
        exact (ih hx' (env.update y w)).mp hw
      · intro h w
        rw [env_update_comm env (Ne.symm hyx) v w]
        exact (ih hx' (env.update y w)).mpr (h w)

theorem holds_subst (p : Form) (x : Nat) (s : Term) (hs : SafeSubst x s p) :
    ∀ env : Env, (p.subst x s).holds env ↔ p.holds (env.update x (s.eval env)) := by
  induction p with
  | eq t u =>
    intro env
    simp [Form.subst, Form.holds, eval_subst]
  | lt t u =>
    intro env
    simp [Form.subst, Form.holds, eval_subst]
  | imp p q ihp ihq =>
    intro env
    obtain ⟨hsp, hsq⟩ := hs
    change ((p.subst x s).holds env → (q.subst x s).holds env) ↔
           (p.holds (env.update x (s.eval env)) → q.holds (env.update x (s.eval env)))
    rw [ihp hsp env, ihq hsq env]
  | neg p ih =>
    intro env
    change (¬ (p.subst x s).holds env) ↔ (¬ p.holds (env.update x (s.eval env)))
    rw [ih hs env]
  | all y p ih =>
    intro env
    by_cases hyx : y = x
    · subst hyx
      simp only [Form.subst, ite_true]
      change (∀ w : Nat, p.holds (env.update y w)) ↔
             (∀ w : Nat, p.holds ((env.update y (s.eval env)).update y w))
      simp only [env_update_idem]
    · rcases hs with heq | ⟨hynot, hsp⟩
      · exact False.elim (hyx heq)
      · simp only [Form.subst, ite_eq_right hyx]
        change (∀ w : Nat, (p.subst x s).holds (env.update y w)) ↔
               (∀ w : Nat, p.holds ((env.update x (s.eval env)).update y w))
        constructor
        · intro h w
          have hw := (ih hsp (env.update y w)).mp (h w)
          rw [eval_update_of_not_mem env s y w hynot,
              env_update_comm env hyx w (s.eval env)] at hw
          exact hw
        · intro h w
          apply (ih hsp (env.update y w)).mpr
          rw [eval_update_of_not_mem env s y w hynot,
              env_update_comm env hyx w (s.eval env)]
          exact h w

def env0 : Env := fun _ => 0

end PALogic.PAControls
