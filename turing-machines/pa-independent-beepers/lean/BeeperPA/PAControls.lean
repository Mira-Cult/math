import BeeperPA.PATrace

/-!
# Soundness, Consistency, and Positive Deductive Controls for `Spec.PA.Derives`

Proves:
1. Standard-model soundness (`pa_sound`) and consistency (`pa_consistent`) of
   `Spec.PA.Derives`, plus unprovability of negated true infinite-beeping
   sentences (`pa_not_derives_neg_infinitely_often`,
   `pa_not_derives_neg_infinitely_many_times`).
2. General Σ₁-completeness (`PosForm.sigma1_complete`) inside `Spec.PA.Derives`,
   yielding `pa_derives_finite_beep` for every `M`, `qBeep`, and `t` with
   `BeepAt M qBeep t`.
3. Infinite-beeping positive control `pa_derives_trivial_beeper`:
   `Spec.PA.Derives (Spec.beepsInfinitelyOftenForm Spec.trivialBeeper 0)`.
-/
set_option autoImplicit false

namespace BeeperPA

namespace PAControls
open Spec Spec.PA Spec.TraceEncoding PATrace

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
      · simp only [Form.subst, if_neg hyx]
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

/-! ## 2. Hilbert Calculus Combinators for `Spec.PA.Derives` -/

theorem imp_id (p : Form) : Derives (.imp p p) :=
  Derives.mp (Derives.mp (Derives.k2 p (.imp p p) p) (Derives.k1 p (.imp p p))) (Derives.k1 p p)

theorem imp_syl {p q r : Form} (hpq : Derives (.imp p q)) (hqr : Derives (.imp q r)) :
    Derives (.imp p r) :=
  Derives.mp (Derives.mp (Derives.k2 p q r) (Derives.mp (Derives.k1 (.imp q r) p) hqr)) hpq

theorem imp_mp_ctx {g p q : Form} (hpq : Derives (.imp g (.imp p q))) (hp : Derives (.imp g p)) :
    Derives (.imp g q) :=
  Derives.mp (Derives.mp (Derives.k2 g p q) hpq) hp

theorem imp_swap {p q r : Form} (h : Derives (.imp p (.imp q r))) :
    Derives (.imp q (.imp p r)) :=
  imp_syl (Derives.k1 q p) (Derives.mp (Derives.k2 p q r) h)

theorem ex_falso (p q : Form) : Derives (.imp (.neg p) (.imp p q)) :=
  imp_syl (Derives.k1 (.neg p) (.neg q)) (Derives.k3 p q)

theorem dne (p : Form) : Derives (.imp (.neg (.neg p)) p) :=
  have h1 := imp_syl (ex_falso (.neg p) (.neg (.neg (.neg p)))) (Derives.k3 (.neg (.neg p)) p)
  imp_mp_ctx h1 (imp_id (.neg (.neg p)))

theorem dni (p : Form) : Derives (.imp p (.neg (.neg p))) :=
  Derives.mp (Derives.k3 p (.neg (.neg p))) (dne (.neg p))

theorem contrapos {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (.neg q) (.neg p)) :=
  Derives.mp (Derives.k3 (.neg q) (.neg p)) (imp_syl (dne p) (imp_syl h (dni q)))

theorem clavius (r : Form) : Derives (.imp (.imp (.neg r) r) r) :=
  have s1 := Derives.mp (Derives.k2 (.neg r) r (.neg (.imp (.neg r) r)))
               (ex_falso r (.neg (.imp (.neg r) r)))
  have s2 := imp_syl s1 (Derives.k3 (.imp (.neg r) r) r)
  imp_mp_ctx s2 (imp_id (.imp (.neg r) r))

theorem and_intro {p q : Form} (hp : Derives p) (hq : Derives q) :
    Derives (.and p q) := by
  have h1 : Derives (.imp (.imp p (.neg q)) (.neg q)) :=
    Derives.mp (imp_swap (imp_id (.imp p (.neg q)))) hp
  exact Derives.mp (contrapos h1) (Derives.mp (dni q) hq)

theorem and_left (p q : Form) : Derives (.imp (.and p q) p) :=
  Derives.mp (Derives.k3 (.and p q) p) (imp_syl (ex_falso p (.neg q)) (dni (.imp p (.neg q))))

theorem and_right (p q : Form) : Derives (.imp (.and p q) q) :=
  Derives.mp (Derives.k3 (.and p q) q) (imp_syl (Derives.k1 (.neg q) p) (dni (.imp p (.neg q))))

theorem iff_mp {p q : Form} (h : Derives (.iff p q)) : Derives (.imp p q) :=
  Derives.mp (and_left _ _) h

theorem iff_mpr {p q : Form} (h : Derives (.iff p q)) : Derives (.imp q p) :=
  Derives.mp (and_right _ _) h

theorem or_inl_imp (p q : Form) : Derives (.imp p (.or p q)) :=
  imp_swap (ex_falso p q)

theorem or_inr_imp (p q : Form) : Derives (.imp q (.or p q)) :=
  Derives.k1 q (.neg p)

theorem or_inl {p q : Form} (hp : Derives p) : Derives (.or p q) :=
  Derives.mp (or_inl_imp p q) hp

theorem or_inr {p q : Form} (hq : Derives q) : Derives (.or p q) :=
  Derives.mp (or_inr_imp p q) hq

theorem or_elim {p q r : Form} (hp : Derives (.imp p r)) (hq : Derives (.imp q r)) :
    Derives (.imp (.or p q) r) := by
  let H := Form.or p q
  have h_npr : Derives (.imp (.neg r) (.neg p)) := contrapos hp
  have hA : Derives (.imp H (.imp (.neg r) q)) :=
    imp_swap (imp_syl h_npr (imp_swap (imp_id H)))
  have hq_lift : Derives (.imp (.imp (.neg r) q) (.imp (.neg r) r)) :=
    Derives.mp (Derives.k2 (.neg r) q r) (Derives.mp (Derives.k1 (.imp q r) (.neg r)) hq)
  exact imp_syl (imp_syl hA hq_lift) (clavius r)

theorem conjList_intro : ∀ {fs : List Form}, (∀ f ∈ fs, Derives f) → Derives (conjList fs)
  | [], _ => Derives.eqRefl .zero
  | [f], h => h f (.head _)
  | f :: _ :: _, h =>
    and_intro (h f (.head _)) (conjList_intro fun x hx => h x (.tail _ hx))

theorem disjList_intro : ∀ {fs : List Form} {f : Form}, f ∈ fs → Derives f → Derives (disjList fs)
  | [], _, hmem, _ => by cases hmem
  | [_], _, hmem, hf => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hf
    · cases hm
  | _ :: _ :: _, _, hmem, hf => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact or_inl hf
    · exact or_inr (disjList_intro hm hf)

/-! ## 3. Quantifier, Fresh Variable, Equality, and PA Arithmetic Lemmas -/

theorem safeSubst_of_vars_nil (x : Nat) {s : Term} (hs : s.vars = []) (p : Form) :
    SafeSubst x s p := by
  induction p with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q ihp ihq => exact ⟨ihp, ihq⟩
  | neg p ih => exact ih
  | all y p ih =>
    right
    rw [hs]
    exact ⟨by simp, ih⟩

theorem safeSubst_var_self (x : Nat) (p : Form) : SafeSubst x (.var x) p := by
  induction p with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q ihp ihq => exact ⟨ihp, ihq⟩
  | neg p ih => exact ih
  | all y p ih =>
    by_cases hy : y = x
    · exact .inl hy
    · exact .inr ⟨by simp [Term.vars, hy], ih⟩

theorem term_subst_var_self (t : Term) (x : Nat) : t.subst x (.var x) = t := by
  induction t with
  | var j =>
    by_cases hj : j = x <;> simp [Term.subst, hj]
  | zero => rfl
  | succ t ih => simp [Term.subst, ih]
  | add t u iht ihu => simp [Term.subst, iht, ihu]
  | mul t u iht ihu => simp [Term.subst, iht, ihu]

theorem form_subst_var_self (p : Form) (x : Nat) : p.subst x (.var x) = p := by
  induction p with
  | eq t u => simp [Form.subst, term_subst_var_self]
  | lt t u => simp [Form.subst, term_subst_var_self]
  | imp p q ihp ihq => simp [Form.subst, ihp, ihq]
  | neg p ih => simp [Form.subst, ih]
  | all y p ih =>
    by_cases hy : y = x <;> simp [Form.subst, hy, ih]

theorem term_subst_of_not_mem (t : Term) (x : Nat) (s : Term) (hx : x ∉ t.vars) :
    t.subst x s = t := by
  induction t with
  | var j =>
    have hne : j ≠ x := fun h => hx (by subst h; simp [Term.vars])
    simp [Term.subst, hne]
  | zero => rfl
  | succ t ih =>
    simp only [Term.vars] at hx
    simp [Term.subst, ih hx]
  | add t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.subst, iht hx.1, ihu hx.2]
  | mul t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.subst, iht hx.1, ihu hx.2]

@[simp] theorem term_subst_num (n x : Nat) (s : Term) :
    (Term.num n).subst x s = Term.num n :=
  term_subst_of_not_mem (.num n) x s (by rw [vars_num]; simp)

def maxVar : List Nat → Nat
  | []      => 0
  | v :: vs => max v (maxVar vs)

theorem le_maxVar {v : Nat} {vs : List Nat} (h : v ∈ vs) : v ≤ maxVar vs := by
  induction vs with
  | nil => cases h
  | cons w ws ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

def freshVar (vs : List Nat) : Nat := maxVar vs + 1

theorem freshVar_not_mem (vs : List Nat) : freshVar vs ∉ vs := by
  intro hm
  have hle := le_maxVar hm
  unfold freshVar at hle
  omega

theorem ex_intro {x : Nat} {s : Term} {p : Form} (hs : SafeSubst x s p)
    (h : Derives (p.subst x s)) : Derives (.ex x p) :=
  Derives.mp (contrapos (Derives.allElim x s (.neg p) hs)) (Derives.mp (dni (p.subst x s)) h)

theorem eq_symm {t u : Term} (h : Derives (.eq t u)) : Derives (.eq u t) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq (.var z) t
  have hsub := Derives.eqSubst z t u p trivial trivial
  have hpt : p.subst z t = Form.eq t t := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z t hz]
  have hpu : p.subst z u = Form.eq u t := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u hz]
  rw [hpt, hpu] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl t)

theorem eq_trans {t u v : Term} (htu : Derives (.eq t u)) (huv : Derives (.eq u v)) :
    Derives (.eq t v) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq t (.var z)
  have hsub := Derives.eqSubst z u v p trivial trivial
  have hpu : p.subst z u = Form.eq t u := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u hz]
  have hpv : p.subst z v = Form.eq t v := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z v hz]
  rw [hpu, hpv] at hsub
  exact Derives.mp (Derives.mp hsub huv) htu

theorem congr_succ {t u : Term} (h : Derives (.eq t u)) :
    Derives (.eq (.succ t) (.succ u)) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq (.succ t) (.succ (.var z))
  have hsub := Derives.eqSubst z t u p trivial trivial
  have hpt : p.subst z t = Form.eq (.succ t) (.succ t) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z t hz]
  have hpu : p.subst z u = Form.eq (.succ t) (.succ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u hz]
  rw [hpt, hpu] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl (.succ t))

theorem congr_add_left {t₁ t₂ : Term} (u : Term) (h : Derives (.eq t₁ t₂)) :
    Derives (.eq (.add t₁ u) (.add t₂ u)) := by
  let z := freshVar (t₁.vars ++ u.vars)
  have hmem := freshVar_not_mem (t₁.vars ++ u.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.add t₁ u) (.add (.var z) u)
  have hsub := Derives.eqSubst z t₁ t₂ p trivial trivial
  have hpt1 : p.subst z t₁ = Form.eq (.add t₁ u) (.add t₁ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₁ hmem.1,
          term_subst_of_not_mem u z t₁ hmem.2]
  have hpt2 : p.subst z t₂ = Form.eq (.add t₁ u) (.add t₂ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₂ hmem.1,
          term_subst_of_not_mem u z t₂ hmem.2]
  rw [hpt1, hpt2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_add_right (t : Term) {u₁ u₂ : Term} (h : Derives (.eq u₁ u₂)) :
    Derives (.eq (.add t u₁) (.add t u₂)) := by
  let z := freshVar (t.vars ++ u₁.vars)
  have hmem := freshVar_not_mem (t.vars ++ u₁.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.add t u₁) (.add t (.var z))
  have hsub := Derives.eqSubst z u₁ u₂ p trivial trivial
  have hpu1 : p.subst z u₁ = Form.eq (.add t u₁) (.add t u₁) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₁ hmem.1,
          term_subst_of_not_mem u₁ z u₁ hmem.2]
  have hpu2 : p.subst z u₂ = Form.eq (.add t u₁) (.add t u₂) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₂ hmem.1,
          term_subst_of_not_mem u₁ z u₂ hmem.2]
  rw [hpu1, hpu2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_add {t₁ t₂ u₁ u₂ : Term} (ht : Derives (.eq t₁ t₂)) (hu : Derives (.eq u₁ u₂)) :
    Derives (.eq (.add t₁ u₁) (.add t₂ u₂)) :=
  eq_trans (congr_add_left u₁ ht) (congr_add_right t₂ hu)

theorem congr_mul_left {t₁ t₂ : Term} (u : Term) (h : Derives (.eq t₁ t₂)) :
    Derives (.eq (.mul t₁ u) (.mul t₂ u)) := by
  let z := freshVar (t₁.vars ++ u.vars)
  have hmem := freshVar_not_mem (t₁.vars ++ u.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.mul t₁ u) (.mul (.var z) u)
  have hsub := Derives.eqSubst z t₁ t₂ p trivial trivial
  have hpt1 : p.subst z t₁ = Form.eq (.mul t₁ u) (.mul t₁ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₁ hmem.1,
          term_subst_of_not_mem u z t₁ hmem.2]
  have hpt2 : p.subst z t₂ = Form.eq (.mul t₁ u) (.mul t₂ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₂ hmem.1,
          term_subst_of_not_mem u z t₂ hmem.2]
  rw [hpt1, hpt2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_mul_right (t : Term) {u₁ u₂ : Term} (h : Derives (.eq u₁ u₂)) :
    Derives (.eq (.mul t u₁) (.mul t u₂)) := by
  let z := freshVar (t.vars ++ u₁.vars)
  have hmem := freshVar_not_mem (t.vars ++ u₁.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.mul t u₁) (.mul t (.var z))
  have hsub := Derives.eqSubst z u₁ u₂ p trivial trivial
  have hpu1 : p.subst z u₁ = Form.eq (.mul t u₁) (.mul t u₁) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₁ hmem.1,
          term_subst_of_not_mem u₁ z u₁ hmem.2]
  have hpu2 : p.subst z u₂ = Form.eq (.mul t u₁) (.mul t u₂) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₂ hmem.1,
          term_subst_of_not_mem u₁ z u₂ hmem.2]
  rw [hpu1, hpu2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_mul {t₁ t₂ u₁ u₂ : Term} (ht : Derives (.eq t₁ t₂)) (hu : Derives (.eq u₁ u₂)) :
    Derives (.eq (.mul t₁ u₁) (.mul t₂ u₂)) :=
  eq_trans (congr_mul_left u₁ ht) (congr_mul_right t₂ hu)

theorem lt_rw_left {t₁ t₂ : Term} (u : Term) (ht : Derives (.eq t₁ t₂)) :
    Derives (.imp (.lt t₁ u) (.lt t₂ u)) := by
  let z := freshVar u.vars
  have hz : z ∉ u.vars := freshVar_not_mem u.vars
  let p := Form.lt (.var z) u
  have hsub := Derives.eqSubst z t₁ t₂ p trivial trivial
  have hp1 : p.subst z t₁ = Form.lt t₁ u := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem u z t₁ hz]
  have hp2 : p.subst z t₂ = Form.lt t₂ u := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem u z t₂ hz]
  rw [hp1, hp2] at hsub
  exact Derives.mp hsub ht

theorem lt_rw_right (t : Term) {u₁ u₂ : Term} (hu : Derives (.eq u₁ u₂)) :
    Derives (.imp (.lt t u₁) (.lt t u₂)) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.lt t (.var z)
  have hsub := Derives.eqSubst z u₁ u₂ p trivial trivial
  have hp1 : p.subst z u₁ = Form.lt t u₁ := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₁ hz]
  have hp2 : p.subst z u₂ = Form.lt t u₂ := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₂ hz]
  rw [hp1, hp2] at hsub
  exact Derives.mp hsub hu

/-! ### Closed Numeral Arithmetic & Elementary PA Induction Lemmas -/

def env0 : Env := fun _ => 0

theorem num_add (m n : Nat) :
    Derives (.eq (.add (.num m) (.num n)) (.num (m + n))) := by
  induction n with
  | zero => exact Derives.pa3 (.num m)
  | succ n ih =>
    exact eq_trans (Derives.pa4 (.num m) (.num n)) (congr_succ ih)

theorem num_mul (m n : Nat) :
    Derives (.eq (.mul (.num m) (.num n)) (.num (m * n))) := by
  induction n with
  | zero => exact Derives.pa5 (.num m)
  | succ n ih =>
    have h1 := Derives.pa6 (.num m) (.num n)
    have h2 := congr_add_left (.num m) ih
    have h3 := num_add (m * n) m
    have hm : m * n + m = m * (n + 1) := by rw [Nat.mul_succ]
    rw [hm] at h3
    exact eq_trans h1 (eq_trans h2 h3)

theorem closed_term_eval (t : Term) (ht : t.vars = []) :
    Derives (.eq t (.num (t.eval env0))) := by
  induction t with
  | var i => simp [Term.vars] at ht
  | zero => exact Derives.eqRefl .zero
  | succ t ih =>
    simp only [Term.vars] at ht
    exact congr_succ (ih ht)
  | add t u iht ihu =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp ht
    exact eq_trans (congr_add (iht htu.1) (ihu htu.2)) (num_add _ _)
  | mul t u iht ihu =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp ht
    exact eq_trans (congr_mul (iht htu.1) (ihu htu.2)) (num_mul _ _)

theorem lt_succ_self (t : Term) : Derives (.lt t (.succ t)) :=
  Derives.mp (iff_mpr (Derives.ltSucc t t)) (or_inr (Derives.eqRefl t))

theorem lt_succ_of_lt {t u : Term} (h : Derives (.lt t u)) : Derives (.lt t (.succ u)) :=
  Derives.mp (iff_mpr (Derives.ltSucc t u)) (or_inl h)

theorem num_lt {m n : Nat} (h : m < n) : Derives (.lt (.num m) (.num n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : m = n
    · subst heq; exact lt_succ_self (.num m)
    · exact lt_succ_of_lt (ih (by omega))

theorem derives_closed_eq {t u : Term} (ht : t.vars = []) (hu : u.vars = [])
    (heq : t.eval env0 = u.eval env0) : Derives (.eq t u) := by
  have h1 := closed_term_eval t ht
  have h2 := closed_term_eval u hu
  rw [← heq] at h2
  exact eq_trans h1 (eq_symm h2)

theorem derives_closed_lt {t u : Term} (ht : t.vars = []) (hu : u.vars = [])
    (hlt : t.eval env0 < u.eval env0) : Derives (.lt t u) := by
  have h1 := eq_symm (closed_term_eval t ht)
  have h2 := eq_symm (closed_term_eval u hu)
  have hn := num_lt hlt
  exact Derives.mp (lt_rw_right t h2) (Derives.mp (lt_rw_left (.num (u.eval env0)) h1) hn)

theorem zero_lt_succ (t : Term) : Derives (.lt .zero (.succ t)) := by
  let p := Form.lt .zero (.succ (.var 0))
  have hbase : Derives (p.subst 0 .zero) := lt_succ_self .zero
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) :=
    imp_syl (or_inl_imp p (.eq .zero (.succ (.var 0))))
            (iff_mpr (Derives.ltSucc .zero (.succ (.var 0))))
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

theorem one_lt_succ_succ (t : Term) : Derives (.lt (.num 1) (.succ (.succ t))) := by
  let p := Form.lt (.num 1) (.succ (.succ (.var 0)))
  have hbase : Derives (p.subst 0 .zero) := lt_succ_self (.num 1)
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) :=
    imp_syl (or_inl_imp p (.eq (.num 1) (.succ (.succ (.var 0)))))
            (iff_mpr (Derives.ltSucc (.num 1) (.succ (.succ (.var 0)))))
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

theorem zero_add (t : Term) : Derives (.eq (.add .zero t) t) := by
  let p := Form.eq (.add .zero (.var 0)) (.var 0)
  have hbase : Derives (p.subst 0 .zero) := Derives.pa3 .zero
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) := by
    change Derives (.imp (.eq (.add .zero (.var 0)) (.var 0))
                         (.eq (.add .zero (.succ (.var 0))) (.succ (.var 0))))
    have hpa4 := Derives.pa4 .zero (.var 0)
    let q := Form.eq (.add .zero (.succ (.var 0))) (.succ (.var 1))
    have hsub := Derives.eqSubst 1 (.add .zero (.var 0)) (.var 0) q trivial trivial
    exact imp_mp_ctx hsub (Derives.mp (Derives.k1 _ _) hpa4)
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

theorem succ_add (t u : Term) : Derives (.eq (.add (.succ t) u) (.succ (.add t u))) := by
  let x := freshVar t.vars
  have hx : x ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq (.add (.succ t) (.var x)) (.succ (.add t (.var x)))
  have hbase : Derives (p.subst x .zero) := by
    simp only [p, Form.subst, Term.subst, ite_true, term_subst_of_not_mem t x .zero hx]
    exact eq_trans (Derives.pa3 (.succ t)) (congr_succ (eq_symm (Derives.pa3 t)))
  have hstep : Derives (.imp p (p.subst x (.succ (.var x)))) := by
    simp only [p, Form.subst, Term.subst, ite_true,
               term_subst_of_not_mem t x (.succ (.var x)) hx]
    have h1 := Derives.pa4 (.succ t) (.var x)
    have h2 := congr_succ (eq_symm (Derives.pa4 t (.var x)))
    let z := freshVar (t.vars ++ [x])
    have hz : z ∉ t.vars ∧ z ≠ x := by
      have h := freshVar_not_mem (t.vars ++ [x])
      simpa only [z, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] using h
    have hxz : x ≠ z := Ne.symm hz.2
    let q := Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.var z))
    have hsub := Derives.eqSubst z (.add (.succ t) (.var x)) (.succ (.add t (.var x))) q trivial trivial
    have hq1 : q.subst z (.add (.succ t) (.var x)) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.add (.succ t) (.var x))) := by
      simp [q, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    have hq2 : q.subst z (.succ (.add t (.var x))) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.succ (.add t (.var x)))) := by
      simp [q, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    rw [hq1, hq2] at hsub
    have hmid : Derives (.imp (.eq (.add (.succ t) (.var x)) (.succ (.add t (.var x))))
                              (.eq (.add (.succ t) (.succ (.var x))) (.succ (.succ (.add t (.var x)))))) :=
      imp_mp_ctx hsub (Derives.mp (Derives.k1 _ _) h1)
    let r := Form.eq (.add (.succ t) (.succ (.var x))) (.var z)
    have hrsub := Derives.eqSubst z (.succ (.succ (.add t (.var x)))) (.succ (.add t (.succ (.var x)))) r trivial trivial
    have hr1 : r.subst z (.succ (.succ (.add t (.var x)))) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.succ (.add t (.var x)))) := by
      simp [r, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    have hr2 : r.subst z (.succ (.add t (.succ (.var x)))) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.add t (.succ (.var x)))) := by
      simp [r, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    rw [hr1, hr2] at hrsub
    exact imp_syl hmid (Derives.mp hrsub h2)
  have hall : Derives (.all x p) :=
    Derives.mp (Derives.mp (Derives.ind x p trivial trivial) hbase) (Derives.gen x hstep)
  have helim := Derives.mp (Derives.allElim x u p trivial) hall
  simpa [p, Form.subst, Term.subst, term_subst_of_not_mem t x u hx] using helim

theorem zero_mul (t : Term) : Derives (.eq (.mul .zero t) .zero) := by
  let p := Form.eq (.mul .zero (.var 0)) .zero
  have hbase : Derives (p.subst 0 .zero) := Derives.pa5 .zero
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) := by
    change Derives (.imp (.eq (.mul .zero (.var 0)) .zero)
                         (.eq (.mul .zero (.succ (.var 0))) .zero))
    have h1 := eq_trans (Derives.pa6 .zero (.var 0)) (Derives.pa3 (.mul .zero (.var 0)))
    let q := Form.eq (.mul .zero (.succ (.var 0))) (.var 1)
    have hsub := Derives.eqSubst 1 (.mul .zero (.var 0)) .zero q trivial trivial
    exact imp_mp_ctx hsub (Derives.mp (Derives.k1 _ _) h1)
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

/-! ## 4. General Closed-Σ₁ Completeness in `Spec.PA.Derives` -/

theorem bAll_num_open (x : Nat) (K : Nat) (p : Form)
    (hp : ∀ v < K, Derives (p.subst x (.num v))) :
    Derives (.imp (.lt (.var x) (.num K)) p) := by
  induction K with
  | zero =>
    exact Derives.mp (ex_falso (.lt (.var x) .zero) p) (Derives.ltZero (.var x))
  | succ K ih =>
    have hltK : Derives (.imp (.lt (.var x) (.num K)) p) :=
      ih (fun v hv => hp v (by omega))
    have hK : Derives (p.subst x (.num K)) := hp K (Nat.lt_succ_self K)
    have hsub := Derives.eqSubst x (.num K) (.var x) p
      (safeSubst_of_vars_nil x (vars_num K) p) (safeSubst_var_self x p)
    rw [form_subst_var_self p x] at hsub
    have hsym_imp : Derives (.imp (.eq (.var x) (.num K)) (.eq (.num K) (.var x))) := by
      let z := freshVar [x]
      have hz : z ≠ x := fun h => freshVar_not_mem [x] (by simp [z, h])
      let q := Form.eq (.var z) (.var x)
      have hs := Derives.eqSubst z (.var x) (.num K) q trivial trivial
      have hq1 : q.subst z (.var x) = Form.eq (.var x) (.var x) := by
        simp [q, Form.subst, Term.subst, hz.symm]
      have hq2 : q.subst z (.num K) = Form.eq (.num K) (.var x) := by
        simp [q, Form.subst, Term.subst, hz.symm]
      rw [hq1, hq2] at hs
      exact imp_mp_ctx hs (Derives.mp (Derives.k1 _ _) (Derives.eqRefl (.var x)))
    have heqK : Derives (.imp (.eq (.var x) (.num K)) p) :=
      imp_mp_ctx (imp_syl hsym_imp hsub) (Derives.mp (Derives.k1 _ _) hK)
    exact imp_syl (iff_mp (Derives.ltSucc (.var x) (.num K))) (or_elim hltK heqK)

theorem derives_bAll_closed {x : Nat} {bnd : Term} {p : Form}
    (hb : bnd.vars = []) (hp : ∀ v < bnd.eval env0, Derives (p.subst x (.num v))) :
    Derives (.bAll x bnd p) := by
  have heq := closed_term_eval bnd hb
  have hrw := lt_rw_right (.var x) heq
  have hopen := bAll_num_open x (bnd.eval env0) p hp
  exact Derives.gen x (imp_syl hrw hopen)

theorem derives_bEx_closed {x : Nat} {bnd : Term} {p : Form}
    (hb : bnd.vars = []) {v : Nat} (hv : v < bnd.eval env0)
    (hp : Derives (p.subst x (.num v))) :
    Derives (.bEx x bnd p) := by
  have hlt : Derives (.lt (.num v) bnd) := by
    have heval : (Term.num v).eval env0 < bnd.eval env0 := by rw [eval_num]; exact hv
    exact derives_closed_lt (vars_num v) hb heval
  have hand : Derives (.and (.lt (.num v) bnd) (p.subst x (.num v))) := and_intro hlt hp
  have hbnd_sub : bnd.subst x (.num v) = bnd := by
    apply term_subst_of_not_mem
    rw [hb]; simp
  have hsub_eq : (Form.and (.lt (.var x) bnd) p).subst x (.num v) =
                 Form.and (.lt (.num v) bnd) (p.subst x (.num v)) := by
    simp [Form.and, Form.subst, Term.subst, hbnd_sub]
  rw [← hsub_eq] at hand
  exact ex_intro (safeSubst_of_vars_nil x (vars_num v) _) hand

inductive PosForm where
  | top  : PosForm
  | bot  : PosForm
  | eq   : Term → Term → PosForm
  | lt   : Term → Term → PosForm
  | and  : PosForm → PosForm → PosForm
  | or   : PosForm → PosForm → PosForm
  | bEx  : Nat → Term → PosForm → PosForm
  | bAll : Nat → Term → PosForm → PosForm
  | ex   : Nat → PosForm → PosForm

def PosForm.toForm : PosForm → Form
  | .top        => .top
  | .bot        => .bot
  | .eq t u     => .eq t u
  | .lt t u     => .lt t u
  | .and p q    => .and p.toForm q.toForm
  | .or p q     => .or p.toForm q.toForm
  | .bEx x b p  => .bEx x b p.toForm
  | .bAll x b p => .bAll x b p.toForm
  | .ex x p     => .ex x p.toForm

def PosForm.size : PosForm → Nat
  | .top        => 1
  | .bot        => 1
  | .eq _ _     => 1
  | .lt _ _     => 1
  | .and p q    => 1 + p.size + q.size
  | .or p q     => 1 + p.size + q.size
  | .bEx _ _ p  => 1 + p.size
  | .bAll _ _ p => 1 + p.size
  | .ex _ p     => 1 + p.size

def PosForm.subst (P : PosForm) (x : Nat) (s : Term) : PosForm :=
  match P with
  | .top        => .top
  | .bot        => .bot
  | .eq t u     => .eq (t.subst x s) (u.subst x s)
  | .lt t u     => .lt (t.subst x s) (u.subst x s)
  | .and p q    => .and (p.subst x s) (q.subst x s)
  | .or p q     => .or (p.subst x s) (q.subst x s)
  | .bEx y b p  => if y = x then .bEx y b p else .bEx y (b.subst x s) (p.subst x s)
  | .bAll y b p => if y = x then .bAll y b p else .bAll y (b.subst x s) (p.subst x s)
  | .ex y p     => if y = x then .ex y p else .ex y (p.subst x s)

@[simp] theorem PosForm.size_subst (P : PosForm) (x : Nat) (s : Term) :
    (P.subst x s).size = P.size := by
  induction P with
  | top | bot | eq _ _ | lt _ _ => rfl
  | and p q ihp ihq => simp [PosForm.subst, PosForm.size, ihp, ihq]
  | or p q ihp ihq => simp [PosForm.subst, PosForm.size, ihp, ihq]
  | bEx y b p ih => by_cases h : y = x <;> simp [PosForm.subst, PosForm.size, h, ih]
  | bAll y b p ih => by_cases h : y = x <;> simp [PosForm.subst, PosForm.size, h, ih]
  | ex y p ih => by_cases h : y = x <;> simp [PosForm.subst, PosForm.size, h, ih]

theorem PosForm.toForm_subst (P : PosForm) (x : Nat) (s : Term) :
    (P.subst x s).toForm = P.toForm.subst x s := by
  induction P with
  | top => rfl
  | bot => rfl
  | eq t u => rfl
  | lt t u => rfl
  | and p q ihp ihq => simp [PosForm.subst, PosForm.toForm, Form.and, Form.subst, ihp, ihq]
  | or p q ihp ihq => simp [PosForm.subst, PosForm.toForm, Form.or, Form.subst, ihp, ihq]
  | bEx y b p ih =>
    by_cases h : y = x
    · simp [PosForm.subst, PosForm.toForm, Form.bEx, Form.ex, Form.subst, h]
    · simp [PosForm.subst, PosForm.toForm, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst, h, ih]
  | bAll y b p ih =>
    by_cases h : y = x
    · simp [PosForm.subst, PosForm.toForm, Form.bAll, Form.subst, h]
    · simp [PosForm.subst, PosForm.toForm, Form.bAll, Form.subst, Term.subst, h, ih]
  | ex y p ih =>
    by_cases h : y = x <;> simp [PosForm.subst, PosForm.toForm, Form.ex, Form.subst, h, ih]

def PosForm.WellScoped : PosForm → Prop
  | .top        => True
  | .bot        => True
  | .eq _ _     => True
  | .lt _ _     => True
  | .and p q    => p.WellScoped ∧ q.WellScoped
  | .or p q     => p.WellScoped ∧ q.WellScoped
  | .bEx y b p  => y ∉ b.vars ∧ p.WellScoped
  | .bAll y b p => y ∉ b.vars ∧ p.WellScoped
  | .ex _ p     => p.WellScoped

theorem term_vars_subst_closed (t : Term) (x : Nat) {s : Term} (hs : s.vars = []) :
    ∀ v ∈ (t.subst x s).vars, v ∈ t.vars ∧ v ≠ x := by
  induction t with
  | var j =>
    intro v hv
    by_cases hj : j = x
    · simp [Term.subst, hj, hs] at hv
    · simp only [Term.subst, if_neg hj, Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact ⟨by simp [Term.vars], hj⟩
  | zero => intro _ hv; cases hv
  | succ t ih => exact ih
  | add t u iht ihu =>
    intro v hv
    simp only [Term.subst, Term.vars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (iht v hvt).1, (iht v hvt).2⟩
    · exact ⟨List.mem_append_right _ (ihu v hvu).1, (ihu v hvu).2⟩
  | mul t u iht ihu =>
    intro v hv
    simp only [Term.subst, Term.vars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (iht v hvt).1, (iht v hvt).2⟩
    · exact ⟨List.mem_append_right _ (ihu v hvu).1, (ihu v hvu).2⟩

theorem PosForm.wellScoped_subst (P : PosForm) (x : Nat) {s : Term} (hs : s.vars = [])
    (hw : P.WellScoped) : (P.subst x s).WellScoped := by
  induction P with
  | top | bot | eq _ _ | lt _ _ => trivial
  | and p q ihp ihq => exact ⟨ihp hw.1, ihq hw.2⟩
  | or p q ihp ihq => exact ⟨ihp hw.1, ihq hw.2⟩
  | bEx y b p ih =>
    by_cases h : y = x
    · simpa [PosForm.subst, h] using hw
    · simp only [PosForm.subst, if_neg h, PosForm.WellScoped]
      refine ⟨fun hm => hw.1 (term_vars_subst_closed b x hs y hm).1, ih hw.2⟩
  | bAll y b p ih =>
    by_cases h : y = x
    · simpa [PosForm.subst, h] using hw
    · simp only [PosForm.subst, if_neg h, PosForm.WellScoped]
      refine ⟨fun hm => hw.1 (term_vars_subst_closed b x hs y hm).1, ih hw.2⟩
  | ex y p ih =>
    by_cases h : y = x
    · simpa [PosForm.subst, h] using hw
    · simpa [PosForm.subst, h, PosForm.WellScoped] using ih hw

theorem freeVars_subst_closed (p : Form) (x : Nat) {s : Term} (hs : s.vars = []) :
    ∀ v ∈ (p.subst x s).freeVars, v ∈ p.freeVars ∧ v ≠ x := by
  induction p with
  | eq t u =>
    intro v hv
    simp only [Form.subst, Form.freeVars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (term_vars_subst_closed t x hs v hvt).1,
             (term_vars_subst_closed t x hs v hvt).2⟩
    · exact ⟨List.mem_append_right _ (term_vars_subst_closed u x hs v hvu).1,
             (term_vars_subst_closed u x hs v hvu).2⟩
  | lt t u =>
    intro v hv
    simp only [Form.subst, Form.freeVars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (term_vars_subst_closed t x hs v hvt).1,
             (term_vars_subst_closed t x hs v hvt).2⟩
    · exact ⟨List.mem_append_right _ (term_vars_subst_closed u x hs v hvu).1,
             (term_vars_subst_closed u x hs v hvu).2⟩
  | imp p q ihp ihq =>
    intro v hv
    simp only [Form.subst, Form.freeVars, List.mem_append] at hv
    rcases hv with hvp | hvq
    · exact ⟨List.mem_append_left _ (ihp v hvp).1, (ihp v hvp).2⟩
    · exact ⟨List.mem_append_right _ (ihq v hvq).1, (ihq v hvq).2⟩
  | neg p ih => exact ih
  | all y p ih =>
    intro v hv
    by_cases hy : y = x
    · subst hy
      simp only [Form.subst, ite_true, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
      exact ⟨by simp [Form.freeVars, List.mem_filter, bne_iff_ne, hv.1, hv.2], hv.2⟩
    · simp only [Form.subst, if_neg hy, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
      have hp := ih v hv.1
      exact ⟨by simp [Form.freeVars, List.mem_filter, bne_iff_ne, hp.1, hv.2], hp.2⟩

theorem subst_closed_of_subset_singleton {p : Form} {x : Nat} {s : Term}
    (hs : s.vars = []) (hp : ∀ v ∈ p.freeVars, v = x) :
    (p.subst x s).freeVars = [] := by
  cases hfv : (p.subst x s).freeVars with
  | nil => rfl
  | cons v vs =>
    have hmem : v ∈ (p.subst x s).freeVars := by rw [hfv]; exact .head _
    obtain ⟨hvp, hne⟩ := freeVars_subst_closed p x hs v hmem
    exact False.elim (hne (hp v hvp))

theorem PosForm.sigma1_complete (P : PosForm)
    (hcl : P.toForm.freeVars = []) (hw : P.WellScoped)
    (htrue : P.toForm.holds env0) : Derives P.toForm := by
  match P with
  | .top => exact Derives.eqRefl .zero
  | .bot =>
    rw [PosForm.toForm, bot_holds] at htrue
    exact False.elim htrue
  | .eq t u =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp hcl
    exact derives_closed_eq htu.1 htu.2 htrue
  | .lt t u =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp hcl
    exact derives_closed_lt htu.1 htu.2 htrue
  | .and p q =>
    simp only [PosForm.toForm, Form.and, Form.freeVars, List.append_eq_nil_iff] at hcl
    rw [PosForm.toForm, and_holds] at htrue
    exact and_intro (PosForm.sigma1_complete p hcl.1 hw.1 htrue.1)
                    (PosForm.sigma1_complete q hcl.2 hw.2 htrue.2)
  | .or p q =>
    simp only [PosForm.toForm, Form.or, Form.freeVars, List.append_eq_nil_iff] at hcl
    rw [PosForm.toForm, or_holds] at htrue
    rcases htrue with hp | hq
    · exact or_inl (PosForm.sigma1_complete p hcl.1 hw.1 hp)
    · exact or_inr (PosForm.sigma1_complete q hcl.2 hw.2 hq)
  | .ex x p =>
    rw [PosForm.toForm, ex_holds] at htrue
    obtain ⟨v, hv⟩ := htrue
    have hsub_cl : (p.subst x (.num v)).toForm.freeVars = [] := by
      rw [PosForm.toForm_subst]
      apply subst_closed_of_subset_singleton (vars_num v)
      intro w hw
      by_cases hwx : w = x
      · exact hwx
      · have hmem : w ∈ (Form.ex x p.toForm).freeVars := by
          simp [Form.ex, Form.freeVars, List.mem_filter, hw, bne_iff_ne, hwx]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    have hsub_true : (p.subst x (.num v)).toForm.holds env0 := by
      rw [PosForm.toForm_subst]
      apply (holds_subst p.toForm x (.num v) (safeSubst_of_vars_nil x (vars_num v) _) env0).mpr
      simpa [eval_num] using hv
    have ih := PosForm.sigma1_complete (p.subst x (.num v)) hsub_cl
                 (PosForm.wellScoped_subst p x (vars_num v) hw) hsub_true
    rw [PosForm.toForm_subst] at ih
    exact ex_intro (safeSubst_of_vars_nil x (vars_num v) _) ih
  | .bEx x bnd p =>
    obtain ⟨hxb, hwp⟩ := hw
    have hbnd_cl : bnd.vars = [] := by
      cases hbv : bnd.vars with
      | nil => rfl
      | cons w ws =>
        have hw_mem : w ∈ bnd.vars := by rw [hbv]; exact .head _
        have hne : w ≠ x := fun h => hxb (h ▸ hw_mem)
        have hmem : w ∈ (Form.bEx x bnd p.toForm).freeVars := by
          simp [Form.bEx, Form.ex, Form.and, Form.freeVars, List.mem_filter,
                List.mem_append, hw_mem, bne_iff_ne, hne]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    rw [PosForm.toForm, bEx_holds env0 x bnd p.toForm hxb] at htrue
    obtain ⟨v, hvlt, hv⟩ := htrue
    have hsub_cl : (p.subst x (.num v)).toForm.freeVars = [] := by
      rw [PosForm.toForm_subst]
      apply subst_closed_of_subset_singleton (vars_num v)
      intro w hw
      by_cases hwx : w = x
      · exact hwx
      · have hmem : w ∈ (Form.bEx x bnd p.toForm).freeVars := by
          simp [Form.bEx, Form.ex, Form.and, Form.freeVars, List.mem_filter,
                List.mem_append, hw, bne_iff_ne, hwx]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    have hsub_true : (p.subst x (.num v)).toForm.holds env0 := by
      rw [PosForm.toForm_subst]
      apply (holds_subst p.toForm x (.num v) (safeSubst_of_vars_nil x (vars_num v) _) env0).mpr
      simpa [eval_num] using hv
    have ih := PosForm.sigma1_complete (p.subst x (.num v)) hsub_cl
                 (PosForm.wellScoped_subst p x (vars_num v) hwp) hsub_true
    rw [PosForm.toForm_subst] at ih
    exact derives_bEx_closed hbnd_cl hvlt ih
  | .bAll x bnd p =>
    obtain ⟨hxb, hwp⟩ := hw
    have hbnd_cl : bnd.vars = [] := by
      cases hbv : bnd.vars with
      | nil => rfl
      | cons w ws =>
        have hw_mem : w ∈ bnd.vars := by rw [hbv]; exact .head _
        have hne : w ≠ x := fun h => hxb (h ▸ hw_mem)
        have hmem : w ∈ (Form.bAll x bnd p.toForm).freeVars := by
          simp [Form.bAll, Form.freeVars, List.mem_filter,
                List.mem_append, hw_mem, bne_iff_ne, hne]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    rw [PosForm.toForm, bAll_holds env0 x bnd p.toForm hxb] at htrue
    apply derives_bAll_closed hbnd_cl
    intro v hvlt
    have hsub_cl : (p.subst x (.num v)).toForm.freeVars = [] := by
      rw [PosForm.toForm_subst]
      apply subst_closed_of_subset_singleton (vars_num v)
      intro w hw
      by_cases hwx : w = x
      · exact hwx
      · have hmem : w ∈ (Form.bAll x bnd p.toForm).freeVars := by
          simp [Form.bAll, Form.freeVars, List.mem_filter,
                List.mem_append, hw, bne_iff_ne, hwx]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    have hsub_true : (p.subst x (.num v)).toForm.holds env0 := by
      rw [PosForm.toForm_subst]
      apply (holds_subst p.toForm x (.num v) (safeSubst_of_vars_nil x (vars_num v) _) env0).mpr
      simpa [eval_num] using htrue v hvlt
    have ih := PosForm.sigma1_complete (p.subst x (.num v)) hsub_cl
                 (PosForm.wellScoped_subst p x (vars_num v) hwp) hsub_true
    rwa [PosForm.toForm_subst] at ih
termination_by P.size
decreasing_by all_goals (simp [PosForm.size]; try omega)

/-! ### `PosForm` Presentation of `beepAtForm` -/

def posDisjList : List PosForm → PosForm
  | []      => .bot
  | [f]     => f
  | f :: fs => .or f (posDisjList fs)

def posConjList : List PosForm → PosForm
  | []      => .top
  | [f]     => f
  | f :: fs => .and f (posConjList fs)

theorem posDisjList_toForm (ps : List PosForm) :
    (posDisjList ps).toForm = disjList (ps.map PosForm.toForm) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs => simp [posDisjList, disjList, PosForm.toForm, ih]

theorem posConjList_toForm (ps : List PosForm) :
    (posConjList ps).toForm = conjList (ps.map PosForm.toForm) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs => simp [posConjList, conjList, PosForm.toForm, ih]

theorem posDisjList_wellScoped {ps : List PosForm} (h : ∀ p ∈ ps, p.WellScoped) :
    (posDisjList ps).WellScoped := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (.head _)
    | cons q qs => exact ⟨h p (.head _), ih fun x hx => h x (.tail _ hx)⟩

theorem posConjList_wellScoped {ps : List PosForm} (h : ∀ p ∈ ps, p.WellScoped) :
    (posConjList ps).WellScoped := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (.head _)
    | cons q qs => exact ⟨h p (.head _), ih fun x hx => h x (.tail _ hx)⟩

def posBetaForm (b c idx val : Term) : PosForm :=
  let modTerm := .add (.num 1) (.mul (.add idx (.num 1)) c)
  .and (.lt val modTerm)
    (.bEx 11 (.succ b) (.eq b (.add (.mul (.var 11) modTerm) val)))

def posTransArmForm (q : Nat) (readBit : Bool) (tr : Trans) : PosForm :=
  let s    := Term.var 12
  let l    := Term.var 13
  let s'   := Term.var 16
  let l'   := Term.var 17
  let r'   := Term.var 18
  let u    := Term.var 20
  let v    := Term.var 21
  let bitL := Term.var 22
  let bitR := Term.var 23
  let wTerm := Term.num (bitNat tr.write)
  let two := Term.num 2
  let tapeEq :=
    match tr.dir with
    | .R => PosForm.and (.eq l' (.add (.mul two l) wTerm)) (.eq r' v)
    | .L => PosForm.and (.eq l' u)
              (.eq r' (.add (.mul two (.add (.mul two v) wTerm)) bitL))
  posConjList
    [ .eq s (.num (q + 1))
    , .eq bitR (.num (bitNat readBit))
    , .eq s' (.num (optStateNat tr.next))
    , tapeEq ]

def posTableArms : Nat → Table → List PosForm
  | _, [] => []
  | q, (tr0, tr1) :: rest =>
    posTransArmForm q false tr0 :: posTransArmForm q true tr1 :: posTableArms (q + 1) rest

theorem posTransArmForm_toForm (q : Nat) (b : Bool) (tr : Trans) :
    (posTransArmForm q b tr).toForm = transArmForm q b tr := by
  unfold posTransArmForm transArmForm
  rw [posConjList_toForm]
  cases tr.dir <;> rfl

theorem posTableArms_map (q : Nat) (T : Table) :
    (posTableArms q T).map PosForm.toForm = tableArms q T := by
  induction T generalizing q with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨tr0, tr1⟩ := row
    simp [posTableArms, tableArms, posTransArmForm_toForm, ih (q + 1)]

theorem posTableArms_wellScoped (q : Nat) (T : Table) :
    ∀ p ∈ posTableArms q T, p.WellScoped := by
  induction T generalizing q with
  | nil => intro _ h; cases h
  | cons row rest ih =>
    obtain ⟨tr0, tr1⟩ := row
    intro p hp
    simp only [posTableArms, List.mem_cons] at hp
    rcases hp with rfl | rfl | hm
    · unfold posTransArmForm
      apply posConjList_wellScoped
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · cases tr0.dir <;> exact ⟨trivial, trivial⟩
    · unfold posTransArmForm
      apply posConjList_wellScoped
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · cases tr1.dir <;> exact ⟨trivial, trivial⟩
    · exact ih (q + 1) p hm

def posStepForm3 (M : Machine) : PosForm :=
  let s := Term.var 12; let l := Term.var 13; let r := Term.var 14
  let s' := Term.var 16; let l' := Term.var 17; let r' := Term.var 18
  let u := Term.var 20; let v := Term.var 21; let bitL := Term.var 22; let bitR := Term.var 23
  let two := Term.num 2
  let haltSink := posConjList [.eq s .zero, .eq s' .zero, .eq l' l, .eq r' r]
  let outOfBounds := posConjList [.lt (.num (M.table.length + 1)) (.succ s), .eq s' .zero, .eq l' l, .eq r' r]
  .bEx 20 (.succ l) <| .bEx 21 (.succ r) <| .bEx 22 two <| .bEx 23 two <|
    posConjList
      [ .eq l (.add (.mul two u) bitL)
      , .eq r (.add (.mul two v) bitR)
      , posDisjList (haltSink :: outOfBounds :: posTableArms 0 M.table) ]

theorem posStepForm3_toForm (M : Machine) :
    (posStepForm3 M).toForm = stepForm3 M := by
  unfold posStepForm3 stepForm3
  simp only [PosForm.toForm, posConjList_toForm, posDisjList_toForm, List.map, posTableArms_map]
  rfl

theorem posStepForm3_wellScoped (M : Machine) : (posStepForm3 M).WellScoped := by
  unfold posStepForm3 PosForm.WellScoped
  refine ⟨by simp [Term.vars], by simp [Term.vars], by simp [vars_num], by simp [vars_num], ?_⟩
  apply posConjList_wellScoped
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · trivial
  · trivial
  · apply posDisjList_wellScoped
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hm
    · apply posConjList_wellScoped; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> trivial
    · apply posConjList_wellScoped; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> trivial
    · exact posTableArms_wellScoped 0 M.table q hm

def posBeepAtForm (M : Machine) (qBeep : Nat) (tTerm : Term) : PosForm :=
  let bs := Term.var 2; let cs := Term.var 3
  let bl := Term.var 4; let cl := Term.var 5
  let br := Term.var 6; let cr := Term.var 7
  let tSucc := Term.succ tTerm
  let rowBnd := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add cs (.add cl cr)))))
  let init3 := posConjList
    [ posBetaForm bs cs .zero (.num (M.entry + 1))
    , posBetaForm bl cl .zero .zero
    , posBetaForm br cr .zero .zero ]
  let decode3 (idx : Term) (base : Nat) : PosForm :=
    posConjList
      [ posBetaForm bs cs idx (.var base)
      , posBetaForm bl cl idx (.var (base + 1))
      , posBetaForm br cr idx (.var (base + 2)) ]
  let steps3 :=
    PosForm.bAll 10 tSucc <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <|
        posConjList [decode3 (.var 10) 12, decode3 (.succ (.var 10)) 16, posStepForm3 M]
  let final3 := posBetaForm bs cs tSucc (.num (qBeep + 1))
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <|
    posConjList [init3, steps3, final3]

theorem posBeepAtForm_toForm (M : Machine) (qBeep : Nat) (tTerm : Term) :
    (posBeepAtForm M qBeep tTerm).toForm = beepAtForm M qBeep tTerm := by
  unfold posBeepAtForm beepAtForm posBetaForm betaForm
  simp only [PosForm.toForm, posConjList_toForm, List.map, posStepForm3_toForm]

theorem posBeepAtForm_wellScoped (M : Machine) (qBeep : Nat) (tTerm : Term)
    (ht : tTerm.vars = []) : (posBeepAtForm M qBeep tTerm).WellScoped := by
  have hrowBnd_not (k : Nat) (hk : 12 ≤ k) :
      k ∉ (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ (.succ tTerm))
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))).vars := by
    simp only [Term.vars, vars_num, ht, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl) <;> omega
  have hbeta_ws (b c idx val : Term) (hb : 11 ∉ b.vars) : (posBetaForm b c idx val).WellScoped :=
    ⟨trivial, hb, trivial⟩
  unfold posBeepAtForm PosForm.WellScoped
  apply posConjList_wellScoped
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · apply posConjList_wellScoped
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
  · refine ⟨by simp [Term.vars, ht],
            hrowBnd_not 12 (by decide), hrowBnd_not 13 (by decide), hrowBnd_not 14 (by decide),
            hrowBnd_not 16 (by decide), hrowBnd_not 17 (by decide), hrowBnd_not 18 (by decide), ?_⟩
    apply posConjList_wellScoped
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · apply posConjList_wellScoped
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
    · apply posConjList_wellScoped
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
    · exact posStepForm3_wellScoped M
  · exact hbeta_ws _ _ _ _ (by simp [Term.vars])

/-! ### Free-Variable Closure of `beepAtNumeralForm` -/

theorem freeVars_conjList_subset {fs : List Form} {v : Nat}
    (hv : v ∈ (conjList fs).freeVars) : ∃ f ∈ fs, v ∈ f.freeVars := by
  induction fs with
  | nil => simp [conjList, Form.top, Form.freeVars, Term.vars] at hv
  | cons f fs ih =>
    cases fs with
    | nil => exact ⟨f, .head _, hv⟩
    | cons g gs =>
      change v ∈ (Form.and f (conjList (g :: gs))).freeVars at hv
      simp only [Form.and, Form.freeVars, List.mem_append] at hv
      rcases hv with hvf | hvrest
      · exact ⟨f, .head _, hvf⟩
      · obtain ⟨h, hmem, hvh⟩ := ih hvrest
        exact ⟨h, .tail _ hmem, hvh⟩

theorem freeVars_disjList_subset {fs : List Form} {v : Nat}
    (hv : v ∈ (disjList fs).freeVars) : ∃ f ∈ fs, v ∈ f.freeVars := by
  induction fs with
  | nil => simp [disjList, Form.bot, Form.freeVars, Term.vars] at hv
  | cons f fs ih =>
    cases fs with
    | nil => exact ⟨f, .head _, hv⟩
    | cons g gs =>
      change v ∈ (Form.or f (disjList (g :: gs))).freeVars at hv
      simp only [Form.or, Form.freeVars, List.mem_append] at hv
      rcases hv with hvf | hvrest
      · exact ⟨f, .head _, hvf⟩
      · obtain ⟨h, hmem, hvh⟩ := ih hvrest
        exact ⟨h, .tail _ hmem, hvh⟩

theorem freeVars_bEx_subset {x : Nat} {bnd : Term} {p : Form} {v : Nat}
    (hv : v ∈ (Form.bEx x bnd p).freeVars) :
    v ≠ x ∧ (v ∈ bnd.vars ∨ v ∈ p.freeVars) := by
  simp only [Form.bEx, Form.ex, Form.and, Form.freeVars, List.mem_filter,
             List.mem_append, Term.vars, List.mem_cons, List.not_mem_nil, or_false,
             bne_iff_ne] at hv
  obtain ⟨hsrc, hne⟩ := hv
  refine ⟨hne, ?_⟩
  rcases hsrc with (rfl | hb) | hp
  · exact False.elim (hne rfl)
  · exact .inl hb
  · exact .inr hp

theorem freeVars_bAll_subset {x : Nat} {bnd : Term} {p : Form} {v : Nat}
    (hv : v ∈ (Form.bAll x bnd p).freeVars) :
    v ≠ x ∧ (v ∈ bnd.vars ∨ v ∈ p.freeVars) := by
  simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append,
             Term.vars, List.mem_cons, List.not_mem_nil, or_false, bne_iff_ne] at hv
  obtain ⟨hsrc, hne⟩ := hv
  refine ⟨hne, ?_⟩
  rcases hsrc with (rfl | hb) | hp
  · exact False.elim (hne rfl)
  · exact .inl hb
  · exact .inr hp

theorem freeVars_betaForm_subset {b c idx val : Term} {v : Nat}
    (hv : v ∈ (betaForm b c idx val).freeVars) :
    v ∈ b.vars ∨ v ∈ c.vars ∨ v ∈ idx.vars ∨ v ∈ val.vars := by
  unfold betaForm at hv
  simp only [Form.and, Form.freeVars, List.mem_append] at hv
  rcases hv with hlt | hbex
  · simp only [Term.vars, vars_num, List.nil_append, List.append_nil, List.mem_append] at hlt
    rcases hlt with hval | hidx | hc
    · exact .inr (.inr (.inr hval))
    · exact .inr (.inr (.inl hidx))
    · exact .inr (.inl hc)
  · obtain ⟨hne11, hsrc⟩ := freeVars_bEx_subset hbex
    rcases hsrc with hb | heq
    · exact .inl hb
    · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append, List.append_nil,
                 List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with hb | ((rfl | (hidx | hc)) | hval)
      · exact .inl hb
      · exact False.elim (hne11 rfl)
      · exact .inr (.inr (.inl hidx))
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inr hval))

theorem freeVars_transArmForm_subset {q : Nat} {b : Bool} {tr : Trans} {v : Nat}
    (hv : v ∈ (transArmForm q b tr).freeVars) :
    v ∈ ([12, 13, 16, 17, 18, 20, 21, 22, 23] : List Nat) := by
  unfold transArmForm at hv
  obtain ⟨f, hmem, hvf⟩ := freeVars_conjList_subset hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · simp [Form.freeVars, Term.vars, vars_num] at hvf; simp [hvf]
  · simp [Form.freeVars, Term.vars, vars_num] at hvf; simp [hvf]
  · simp [Form.freeVars, Term.vars, vars_num] at hvf; simp [hvf]
  · cases hdir : tr.dir
    · rw [hdir] at hvf
      simp only [Form.and, Form.freeVars, Term.vars, vars_num, List.nil_append,
                 List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
      rcases hvf with (rfl | rfl) | (rfl | rfl | rfl) <;> simp
    · rw [hdir] at hvf
      simp only [Form.and, Form.freeVars, Term.vars, vars_num, List.nil_append,
                 List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
      rcases hvf with (rfl | rfl) | (rfl | rfl) <;> simp

theorem freeVars_tableArms_subset {q : Nat} {T : Table} {f : Form} {v : Nat}
    (hf : f ∈ tableArms q T) (hv : v ∈ f.freeVars) :
    v ∈ ([12, 13, 16, 17, 18, 20, 21, 22, 23] : List Nat) := by
  induction T generalizing q with
  | nil => cases hf
  | cons row rest ih =>
    obtain ⟨tr0, tr1⟩ := row
    simp only [tableArms, List.mem_cons] at hf
    rcases hf with rfl | rfl | hm
    · exact freeVars_transArmForm_subset hv
    · exact freeVars_transArmForm_subset hv
    · exact ih hm

theorem freeVars_stepForm3_subset {M : Machine} {v : Nat}
    (hv : v ∈ (stepForm3 M).freeVars) :
    v ∈ ([12, 13, 14, 16, 17, 18] : List Nat) := by
  unfold stepForm3 at hv
  obtain ⟨hne20, hs20⟩ := freeVars_bEx_subset hv
  rcases hs20 with hv13 | hv21
  · simp [Term.vars] at hv13; simp [hv13]
  · obtain ⟨hne21, hs21⟩ := freeVars_bEx_subset hv21
    rcases hs21 with hv14 | hv22
    · simp [Term.vars] at hv14; simp [hv14]
    · obtain ⟨hne22, hs22⟩ := freeVars_bEx_subset hv22
      rcases hs22 with hnil | hv23
      · simp [vars_num] at hnil
      · obtain ⟨hne23, hs23⟩ := freeVars_bEx_subset hv23
        rcases hs23 with hnil | hconj
        · simp [vars_num] at hnil
        · obtain ⟨f, hmem, hvf⟩ := freeVars_conjList_subset hconj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append,
                       List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
            rcases hvf with rfl | rfl | rfl
            · simp
            · exact False.elim (hne20 rfl)
            · exact False.elim (hne22 rfl)
          · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append,
                       List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
            rcases hvf with rfl | rfl | rfl
            · simp
            · exact False.elim (hne21 rfl)
            · exact False.elim (hne23 rfl)
          · obtain ⟨g, hgmem, hvg⟩ := freeVars_disjList_subset hvf
            simp only [List.mem_cons] at hgmem
            rcases hgmem with rfl | rfl | htable
            · obtain ⟨h, hhmem, hvh⟩ := freeVars_conjList_subset hvg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hhmem
              rcases hhmem with rfl | rfl | rfl | rfl
              · simp [Form.freeVars, Term.vars] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
            · obtain ⟨h, hhmem, hvh⟩ := freeVars_conjList_subset hvg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hhmem
              rcases hhmem with rfl | rfl | rfl | rfl
              · simp [Form.le, Form.freeVars, Term.vars, vars_num] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
            · have hin := freeVars_tableArms_subset htable hvg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
              rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · simp
              · simp
              · exact False.elim (hne20 rfl)
              · exact False.elim (hne21 rfl)
              · exact False.elim (hne22 rfl)
              · exact False.elim (hne23 rfl)

theorem beepAtNumeralForm_closed (M : Machine) (qBeep t : Nat) :
    (beepAtNumeralForm M qBeep t).freeVars = [] := by
  cases hfv : (beepAtNumeralForm M qBeep t).freeVars with
  | nil => rfl
  | cons v vs =>
    exfalso
    have hv : v ∈ (beepAtNumeralForm M qBeep t).freeVars := by rw [hfv]; exact .head _
    unfold beepAtNumeralForm beepAtForm at hv
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨hv, hne2⟩, hne3⟩, hne4⟩, hne5⟩, hne6⟩, hne7⟩
    have not27 : v ∉ ([2, 3, 4, 5, 6, 7] : List Nat) := by
      simp [hne2, hne3, hne4, hne5, hne6, hne7]
    obtain ⟨part, hpmem, hvp⟩ := freeVars_conjList_subset hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
    rcases hpmem with rfl | rfl | rfl
    · obtain ⟨b, hbmem, hvb⟩ := freeVars_conjList_subset hvp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
      rcases hbmem with rfl | rfl | rfl <;>
      · have hsub := freeVars_betaForm_subset hvb
        simp only [Term.vars, vars_num, List.mem_cons, List.not_mem_nil, or_false] at hsub
        rcases hsub with rfl | rfl <;> exact not27 (by simp)
    · obtain ⟨hne10, hs10⟩ := freeVars_bAll_subset hvp
      rcases hs10 with hnil | hs12
      · simp [Term.vars, vars_num] at hnil
      · have rowBnd_sub {w : Nat}
            (hw : w ∈ (Term.add (.num (M.table.length + 2))
              (.add (.num 1) (.mul (.succ (.succ (.num t)))
                (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))).vars) :
            w ∈ ([2, 3, 4, 5, 6, 7] : List Nat) := by
          simp only [Term.vars, vars_num, List.nil_append,
                     List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> simp
        obtain ⟨hne12, hs12⟩ := freeVars_bEx_subset hs12
        rcases hs12 with hb | hs13; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne13, hs13⟩ := freeVars_bEx_subset hs13
        rcases hs13 with hb | hs14; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne14, hs14⟩ := freeVars_bEx_subset hs14
        rcases hs14 with hb | hs16; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne16, hs16⟩ := freeVars_bEx_subset hs16
        rcases hs16 with hb | hs17; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne17, hs17⟩ := freeVars_bEx_subset hs17
        rcases hs17 with hb | hs18; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne18, hs18⟩ := freeVars_bEx_subset hs18
        rcases hs18 with hb | hconj; · exact not27 (rowBnd_sub hb)
        obtain ⟨subf, hsmem, hvs⟩ := freeVars_conjList_subset hconj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmem
        rcases hsmem with rfl | rfl | rfl
        · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
          rcases hdmem with rfl | rfl | rfl <;>
          · have hsub := freeVars_betaForm_subset hvd
            simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl
            · exact not27 (by simp)
            · exact not27 (by simp)
            · exact hne10 rfl
            · omega
        · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
          rcases hdmem with rfl | rfl | rfl <;>
          · have hsub := freeVars_betaForm_subset hvd
            simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl
            · exact not27 (by simp)
            · exact not27 (by simp)
            · exact hne10 rfl
            · omega
        · have hin := freeVars_stepForm3_subset hvs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
          rcases hin with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · have hsub := freeVars_betaForm_subset hvp
      simp only [Term.vars, vars_num, List.mem_cons, List.not_mem_nil, or_false] at hsub
      rcases hsub with rfl | rfl <;> exact not27 (by simp)

/-! ## 5. Helper Lemmas for `pa_derives_trivial_beeper` -/

def noAll0 : Form → Prop
  | .eq _ _  => True
  | .lt _ _  => True
  | .imp p q => noAll0 p ∧ noAll0 q
  | .neg p   => noAll0 p
  | .all y p => y ≠ 0 ∧ noAll0 p

theorem safeSubst_var0_of_noAll0 {x : Nat} {f : Form} (hf : noAll0 f) :
    SafeSubst x (.var 0) f := by
  induction f with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q ihp ihq => exact ⟨ihp hf.1, ihq hf.2⟩
  | neg p ih => exact ih hf
  | all y p ih => exact .inr ⟨by simp [Term.vars, hf.1], ih hf.2⟩

theorem noAll0_conjList {fs : List Form} (h : ∀ f ∈ fs, noAll0 f) : noAll0 (conjList fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    cases fs with
    | nil => exact h f (.head _)
    | cons g gs => exact ⟨h f (.head _), ih fun x hx => h x (.tail _ hx)⟩

theorem noAll0_disjList {fs : List Form} (h : ∀ f ∈ fs, noAll0 f) : noAll0 (disjList fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    cases fs with
    | nil => exact h f (.head _)
    | cons g gs => exact ⟨h f (.head _), ih fun x hx => h x (.tail _ hx)⟩

theorem noAll0_bEx {x : Nat} {b : Term} {p : Form} (hx : x ≠ 0) (hp : noAll0 p) :
    noAll0 (.bEx x b p) :=
  ⟨hx, trivial, hp⟩

theorem safeSubst_beepAt_var0 (M : Machine) (qBeep : Nat) :
    SafeSubst 1 (.var 0) (beepAtForm M qBeep (.var 1)) := by
  have noAll0_beta (b c idx val : Term) : noAll0 (betaForm b c idx val) :=
    ⟨trivial, noAll0_bEx (by decide) trivial⟩
  have noAll0_arms (q : Nat) (T : Table) : ∀ f ∈ tableArms q T, noAll0 f := by
    induction T generalizing q with
    | nil => intro _ h; cases h
    | cons row rest ih =>
      obtain ⟨tr0, tr1⟩ := row
      intro f hf
      simp only [tableArms, List.mem_cons] at hf
      rcases hf with rfl | rfl | hm
      · unfold transArmForm; apply noAll0_conjList
        intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · trivial
        · cases tr0.dir <;> exact ⟨trivial, trivial⟩
      · unfold transArmForm; apply noAll0_conjList
        intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · trivial
        · cases tr1.dir <;> exact ⟨trivial, trivial⟩
      · exact ih (q + 1) f hm
  apply safeSubst_var0_of_noAll0
  unfold beepAtForm
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  apply noAll0_conjList
  intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply noAll0_conjList; intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
  · refine ⟨by decide, trivial,
            noAll0_bEx (by decide) <| noAll0_bEx (by decide) <| noAll0_bEx (by decide) <|
            noAll0_bEx (by decide) <| noAll0_bEx (by decide) <| noAll0_bEx (by decide) ?_⟩
    apply noAll0_conjList; intro g hg; simp at hg; rcases hg with rfl | rfl | rfl
    · apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
    · apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
    · unfold stepForm3
      refine noAll0_bEx (by decide) <| noAll0_bEx (by decide) <|
             noAll0_bEx (by decide) <| noAll0_bEx (by decide) ?_
      apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl
      · trivial
      · trivial
      · apply noAll0_disjList; intro k hk; simp only [List.mem_cons] at hk
        rcases hk with rfl | rfl | hm
        · apply noAll0_conjList; intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> trivial
        · apply noAll0_conjList; intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> trivial
        · exact noAll0_arms 0 M.table k hm
  · exact noAll0_beta _ _ _ _

theorem subst_conjList (fs : List Form) (x : Nat) (s : Term) :
    (conjList fs).subst x s = conjList (fs.map (fun f => f.subst x s)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => rfl
    | cons g gs => simp [conjList, Form.and, Form.subst, ih]

theorem subst_disjList (fs : List Form) (x : Nat) (s : Term) :
    (disjList fs).subst x s = disjList (fs.map (fun f => f.subst x s)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => rfl
    | cons g gs => simp [disjList, Form.or, Form.subst, ih]

theorem subst_ex_ne {x y : Nat} (hne : y ≠ x) (s : Term) (p : Form) :
    (Form.ex y p).subst x s = Form.ex y (p.subst x s) := by
  simp [Form.ex, Form.subst, hne]

theorem subst_bEx_ne {x y : Nat} (hne : y ≠ x) (bnd s : Term) (p : Form) :
    (Form.bEx y bnd p).subst x s = Form.bEx y (bnd.subst x s) (p.subst x s) := by
  simp [Form.bEx, Form.ex, Form.and, Form.subst, Term.subst, hne]

theorem subst_stepForm3_low (M : Machine) {x : Nat} (hx : x < 12) (s : Term) :
    (stepForm3 M).subst x s = stepForm3 M := by
  have hnot_arm : ∀ (q : Nat) (b : Bool) (tr : Trans),
      (transArmForm q b tr).subst x s = transArmForm q b tr := by
    intro q b tr
    unfold transArmForm
    rw [subst_conjList]
    have h12 : (12 : Nat) ≠ x := by omega
    have h13 : (13 : Nat) ≠ x := by omega
    have h16 : (16 : Nat) ≠ x := by omega
    have h17 : (17 : Nat) ≠ x := by omega
    have h18 : (18 : Nat) ≠ x := by omega
    have h20 : (20 : Nat) ≠ x := by omega
    have h21 : (21 : Nat) ≠ x := by omega
    have h22 : (22 : Nat) ≠ x := by omega
    have h23 : (23 : Nat) ≠ x := by omega
    cases tr.dir <;>
      simp [Form.and, Form.subst, Term.subst,
            h12, h13, h16, h17, h18, h20, h21, h22, h23]
  have hnot_arms : ∀ (q : Nat) (T : Table),
      (tableArms q T).map (fun f => f.subst x s) = tableArms q T := by
    intro q T
    induction T generalizing q with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨tr0, tr1⟩ := row
      simp [tableArms, hnot_arm, ih (q + 1)]
  have h12 : (12 : Nat) ≠ x := by omega
  have h13 : (13 : Nat) ≠ x := by omega
  have h14 : (14 : Nat) ≠ x := by omega
  have h16 : (16 : Nat) ≠ x := by omega
  have h17 : (17 : Nat) ≠ x := by omega
  have h18 : (18 : Nat) ≠ x := by omega
  have h20 : (20 : Nat) ≠ x := by omega
  have h21 : (21 : Nat) ≠ x := by omega
  have h22 : (22 : Nat) ≠ x := by omega
  have h23 : (23 : Nat) ≠ x := by omega
  unfold stepForm3
  simp [Form.bEx, Form.ex, Form.and, Form.le, Form.subst, Term.subst,
        subst_conjList, subst_disjList, hnot_arms,
        h12, h13, h14, h16, h17, h18, h20, h21, h22, h23]

theorem beepAtForm_subst_var0 (M : Machine) (qBeep : Nat) :
    (beepAtForm M qBeep (.var 1)).subst 1 (.var 0) = beepAtForm M qBeep (.var 0) := by
  unfold beepAtForm betaForm
  simp [Form.ex, Form.bAll, Form.bEx, Form.and, Form.subst, Term.subst,
        subst_conjList, subst_stepForm3_low M (by decide : 1 < 12)]

theorem derives_betaForm_one_one (idx : Term) (h11 : 11 ∉ idx.vars) :
    Derives (betaForm (.num 1) (.num 1) idx (.num 1)) := by
  let modTerm := Term.add (.num 1) (.mul (.add idx (.num 1)) (.num 1))
  have h_idx1 : Derives (.eq (.add idx (.num 1)) (.succ idx)) :=
    eq_trans (Derives.pa4 idx .zero) (congr_succ (Derives.pa3 idx))
  have h_mul1 : Derives (.eq (.mul (.add idx (.num 1)) (.num 1)) (.succ idx)) := by
    have p1 := Derives.pa6 (.add idx (.num 1)) .zero
    have p2 := congr_add (Derives.pa5 (.add idx (.num 1))) h_idx1
    exact eq_trans p1 (eq_trans p2 (zero_add (.succ idx)))
  have h_add1 : Derives (.eq (.add (.num 1) (.succ idx)) (.succ (.succ idx))) := by
    have s1 := Derives.pa4 (.num 1) idx
    have s2 := congr_succ (eq_trans (succ_add .zero idx) (congr_succ (zero_add idx)))
    exact eq_trans s1 s2
  have h_mod : Derives (.eq modTerm (.succ (.succ idx))) :=
    eq_trans (congr_add_right (.num 1) h_mul1) h_add1
  have h_lt : Derives (.lt (.num 1) modTerm) :=
    Derives.mp (lt_rw_right (.num 1) (eq_symm h_mod)) (one_lt_succ_succ idx)
  have h_qbnd : Derives (.lt .zero (.succ (.num 1))) := zero_lt_succ (.num 1)
  have h_qeq : Derives (.eq (.num 1) (.add (.mul .zero modTerm) (.num 1))) :=
    eq_symm (eq_trans (congr_add_left (.num 1) (zero_mul modTerm)) (zero_add (.num 1)))
  have h_qand : Derives (.and (.lt .zero (.succ (.num 1)))
                              (.eq (.num 1) (.add (.mul .zero modTerm) (.num 1)))) :=
    and_intro h_qbnd h_qeq
  have hmod_not11 : 11 ∉ modTerm.vars := by
    simp [modTerm, Term.vars, vars_num, h11]
  have hsub : (Form.and (.lt (.var 11) (.succ (.num 1)))
                (.eq (.num 1) (.add (.mul (.var 11) modTerm) (.num 1)))).subst 11 .zero =
              Form.and (.lt .zero (.succ (.num 1)))
                (.eq (.num 1) (.add (.mul .zero modTerm) (.num 1))) := by
    simp [Form.and, Form.subst, Term.subst,
          term_subst_of_not_mem modTerm 11 .zero hmod_not11]
  rw [← hsub] at h_qand
  exact and_intro h_lt (ex_intro (safeSubst_of_vars_nil 11 rfl _) h_qand)

theorem derives_betaForm_zero_zero (idx : Term) (h11 : 11 ∉ idx.vars) :
    Derives (betaForm .zero .zero idx .zero) := by
  let modTerm := Term.add (.num 1) (.mul (.add idx (.num 1)) .zero)
  have h_mod : Derives (.eq modTerm (.num 1)) :=
    eq_trans (congr_add_right (.num 1) (Derives.pa5 (.add idx (.num 1)))) (Derives.pa3 (.num 1))
  have h_lt : Derives (.lt .zero modTerm) :=
    Derives.mp (lt_rw_right .zero (eq_symm h_mod)) (zero_lt_succ .zero)
  have h_qbnd : Derives (.lt .zero (.succ .zero)) := zero_lt_succ .zero
  have h_qeq : Derives (.eq .zero (.add (.mul .zero modTerm) .zero)) :=
    eq_symm (eq_trans (Derives.pa3 (.mul .zero modTerm)) (zero_mul modTerm))
  have h_qand : Derives (.and (.lt .zero (.succ .zero))
                              (.eq .zero (.add (.mul .zero modTerm) .zero))) :=
    and_intro h_qbnd h_qeq
  have hmod_not11 : 11 ∉ modTerm.vars := by
    simp [modTerm, Term.vars, vars_num, h11]
  have hsub : (Form.and (.lt (.var 11) (.succ .zero))
                (.eq .zero (.add (.mul (.var 11) modTerm) .zero))).subst 11 .zero =
              Form.and (.lt .zero (.succ .zero))
                (.eq .zero (.add (.mul .zero modTerm) .zero)) := by
    simp [Form.and, Form.subst, Term.subst,
          term_subst_of_not_mem modTerm 11 .zero hmod_not11]
  rw [← hsub] at h_qand
  exact and_intro h_lt (ex_intro (safeSubst_of_vars_nil 11 rfl _) h_qand)

theorem derives_bEx_witness {x : Nat} {bnd w : Term} {p : Form}
    (hw_closed : w.vars = []) (hx_bnd : x ∉ bnd.vars)
    (hlt : Derives (.lt w bnd)) (hp : Derives (p.subst x w)) :
    Derives (.bEx x bnd p) := by
  have hand : Derives (.and (.lt w bnd) (p.subst x w)) := and_intro hlt hp
  have hsub : (Form.and (.lt (.var x) bnd) p).subst x w =
              Form.and (.lt w bnd) (p.subst x w) := by
    simp [Form.and, Form.subst, Term.subst, term_subst_of_not_mem bnd x w hx_bnd]
  rw [← hsub] at hand
  exact ex_intro (safeSubst_of_vars_nil x hw_closed _) hand

def stepClosedTrivial : Form :=
  ((((((stepForm3 trivialBeeper).subst 12 (.num 1)).subst 13 .zero).subst 14 .zero).subst 16 (.num 1)).subst 17 .zero).subst 18 .zero

theorem derives_stepClosedTrivial : Derives stepClosedTrivial := by
  let P0 := posStepForm3 trivialBeeper
  let P1 := P0.subst 12 (.num 1)
  let P2 := P1.subst 13 .zero
  let P3 := P2.subst 14 .zero
  let P4 := P3.subst 16 (.num 1)
  let P5 := P4.subst 17 .zero
  let P6 := P5.subst 18 .zero
  have hP_toForm : P6.toForm = stepClosedTrivial := by
    simp only [P6, P5, P4, P3, P2, P1, P0, stepClosedTrivial,
               PosForm.toForm_subst, posStepForm3_toForm]
  have hws0 : P0.WellScoped := posStepForm3_wellScoped trivialBeeper
  have hws1 : P1.WellScoped := PosForm.wellScoped_subst P0 12 (s := .num 1) (vars_num 1) hws0
  have hws2 : P2.WellScoped := PosForm.wellScoped_subst P1 13 (s := .zero) rfl hws1
  have hws3 : P3.WellScoped := PosForm.wellScoped_subst P2 14 (s := .zero) rfl hws2
  have hws4 : P4.WellScoped := PosForm.wellScoped_subst P3 16 (s := .num 1) (vars_num 1) hws3
  have hws5 : P5.WellScoped := PosForm.wellScoped_subst P4 17 (s := .zero) rfl hws4
  have hws6 : P6.WellScoped := PosForm.wellScoped_subst P5 18 (s := .zero) rfl hws5
  have hcl : P6.toForm.freeVars = [] := by
    rw [hP_toForm]; rfl
  have htrue : P6.toForm.holds env0 := by
    let F0 := stepForm3 trivialBeeper
    let F1 := F0.subst 12 (.num 1)
    let F2 := F1.subst 13 .zero
    let F3 := F2.subst 14 .zero
    let F4 := F3.subst 16 (.num 1)
    let F5 := F4.subst 17 .zero
    rw [hP_toForm]
    change (F5.subst 18 .zero).holds env0
    rw [holds_subst F5 18 .zero (safeSubst_of_vars_nil 18 (s := .zero) rfl F5) env0]
    rw [holds_subst F4 17 .zero (safeSubst_of_vars_nil 17 (s := .zero) rfl F4)]
    rw [holds_subst F3 16 (.num 1) (safeSubst_of_vars_nil 16 (vars_num 1) F3)]
    rw [holds_subst F2 14 .zero (safeSubst_of_vars_nil 14 (s := .zero) rfl F2)]
    rw [holds_subst F1 13 .zero (safeSubst_of_vars_nil 13 (s := .zero) rfl F1)]
    rw [holds_subst F0 12 (.num 1) (safeSubst_of_vars_nil 12 (vars_num 1) F0)]
    simp only [Term.eval, eval_num]
    exact (stepForm3_exact trivialBeeper _ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩
      (by simp [Env.update]) (by simp [Env.update]) (by simp [Env.update])
      (by simp [Env.update]) (by simp [Env.update]) (by simp [Env.update])).mpr rfl
  rw [← hP_toForm]
  exact PosForm.sigma1_complete P6 hcl hws6 htrue

end PAControls

/-! ## Exported Theorems -/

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

theorem pa_not_derives_neg_infinitely_often (M : Spec.Machine) (qBeep : Nat)
    (h : Spec.BeepsInfinitelyOften M qBeep) :
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M qBeep)) := by
  intro hder
  have htrue := (beepsInfinitelyOftenForm_exact M qBeep).mpr h PAControls.env0
  exact pa_sound hder PAControls.env0 htrue

theorem pa_not_derives_neg_infinitely_many_times (M : Spec.Machine) (qBeep : Nat)
    (h : Spec.BeepsInfinitelyManyTimes M qBeep) :
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M qBeep)) := by
  intro hder
  have htrue := (beepsInfinitelyManyTimesForm_exact M qBeep).mpr h PAControls.env0
  exact pa_sound hder PAControls.env0 htrue

theorem pa_derives_finite_beep (M : Spec.Machine) (qBeep t : Nat)
    (h : Spec.BeepAt M qBeep t) :
    Spec.PA.Derives (Spec.beepAtNumeralForm M qBeep t) := by
  have htrue : (Spec.beepAtNumeralForm M qBeep t).holds PAControls.env0 :=
    (beepAtNumeralForm_exact M qBeep t).mpr h PAControls.env0
  have hcl : (Spec.beepAtNumeralForm M qBeep t).freeVars = [] :=
    PAControls.beepAtNumeralForm_closed M qBeep t
  have hpos := PAControls.posBeepAtForm_toForm M qBeep (.num t)
  change Spec.PA.Derives (Spec.beepAtForm M qBeep (.num t))
  rw [← hpos]
  apply PAControls.PosForm.sigma1_complete
  · rw [hpos]; exact hcl
  · exact PAControls.posBeepAtForm_wellScoped M qBeep (.num t) (PATrace.vars_num t)
  · rw [hpos]; exact htrue

theorem pa_derives_trivial_beeper :
    Spec.PA.Derives (Spec.beepsInfinitelyOftenForm Spec.trivialBeeper 0) := by
  open Spec Spec.PA Spec.TraceEncoding PATrace PAControls in
  apply Derives.gen 0
  have hs1 : SafeSubst 1 (.var 0) (.and (.le (.var 0) (.var 1)) (beepAtForm trivialBeeper 0 (.var 1))) :=
    ⟨trivial, safeSubst_beepAt_var0 trivialBeeper 0⟩
  apply ex_intro hs1
  have hsub1 : (Form.and (.le (.var 0) (.var 1)) (beepAtForm trivialBeeper 0 (.var 1))).subst 1 (.var 0) =
               Form.and (.le (.var 0) (.var 0)) (beepAtForm trivialBeeper 0 (.var 0)) := by
    simp [Form.and, Form.le, Form.subst, Term.subst, beepAtForm_subst_var0]
  rw [hsub1]
  apply and_intro (lt_succ_self (.var 0))
  unfold beepAtForm
  apply ex_intro (safeSubst_of_vars_nil 2 (vars_num 1) _)
  simp only [subst_ex_ne (by decide : (3 : Nat) ≠ 2), subst_ex_ne (by decide : (4 : Nat) ≠ 2),
             subst_ex_ne (by decide : (5 : Nat) ≠ 2), subst_ex_ne (by decide : (6 : Nat) ≠ 2),
             subst_ex_ne (by decide : (7 : Nat) ≠ 2)]
  apply ex_intro (safeSubst_of_vars_nil 3 (vars_num 1) _)
  simp only [subst_ex_ne (by decide : (4 : Nat) ≠ 3), subst_ex_ne (by decide : (5 : Nat) ≠ 3),
             subst_ex_ne (by decide : (6 : Nat) ≠ 3), subst_ex_ne (by decide : (7 : Nat) ≠ 3)]
  apply ex_intro (safeSubst_of_vars_nil 4 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (5 : Nat) ≠ 4), subst_ex_ne (by decide : (6 : Nat) ≠ 4),
             subst_ex_ne (by decide : (7 : Nat) ≠ 4)]
  apply ex_intro (safeSubst_of_vars_nil 5 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (6 : Nat) ≠ 5), subst_ex_ne (by decide : (7 : Nat) ≠ 5)]
  apply ex_intro (safeSubst_of_vars_nil 6 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (7 : Nat) ≠ 6)]
  apply ex_intro (safeSubst_of_vars_nil 7 (s := .zero) rfl _)
  let tSucc := Term.succ (.var 0)
  let rowBnd0 := Term.add (.num 3)
    (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.num 1) (.add .zero .zero)))))
  have hrowBnd_not (k : Nat) (hk : 12 ≤ k) : k ∉ rowBnd0.vars := by
    simp [rowBnd0, tSucc, Term.vars, vars_num]
    omega
  let tailTerm := Term.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.num 1) (.add .zero .zero))))
  have hrow_eq : Derives (.eq rowBnd0 (.succ (.succ (.succ (.add .zero tailTerm))))) := by
    change Derives (.eq (.add (.succ (.succ (.succ .zero))) tailTerm)
                        (.succ (.succ (.succ (.add .zero tailTerm)))))
    have s1 := succ_add (.succ (.succ .zero)) tailTerm
    have s2 := congr_succ (succ_add (.succ .zero) tailTerm)
    have s3 := congr_succ (congr_succ (succ_add .zero tailTerm))
    exact eq_trans s1 (eq_trans s2 s3)
  have h0_lt_bnd : Derives (.lt .zero rowBnd0) :=
    Derives.mp (lt_rw_right .zero (eq_symm hrow_eq))
               (zero_lt_succ (.succ (.succ (.add .zero tailTerm))))
  have h1_lt_bnd : Derives (.lt (.num 1) rowBnd0) :=
    Derives.mp (lt_rw_right (.num 1) (eq_symm hrow_eq))
               (one_lt_succ_succ (.succ (.add .zero tailTerm)))
  let stepClosedForm := stepClosedTrivial
  have hstep_der : Derives stepClosedForm := derives_stepClosedTrivial
  have hbody_eq :
      (((((((conjList
        [ conjList
            [ betaForm (.var 2) (.var 3) .zero (.num 1)
            , betaForm (.var 4) (.var 5) .zero .zero
            , betaForm (.var 6) (.var 7) .zero .zero ]
        , Form.bAll 10 tSucc <|
            .bEx 12 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 13 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 14 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 16 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 17 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 18 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
              conjList
                [ conjList
                    [ betaForm (.var 2) (.var 3) (.var 10) (.var 12)
                    , betaForm (.var 4) (.var 5) (.var 10) (.var 13)
                    , betaForm (.var 6) (.var 7) (.var 10) (.var 14) ]
                , conjList
                    [ betaForm (.var 2) (.var 3) (.succ (.var 10)) (.var 16)
                    , betaForm (.var 4) (.var 5) (.succ (.var 10)) (.var 17)
                    , betaForm (.var 6) (.var 7) (.succ (.var 10)) (.var 18) ]
                , stepForm3 trivialBeeper ]
        , betaForm (.var 2) (.var 3) tSucc (.num 1) ]).subst 2 (.num 1)).subst 3 (.num 1)).subst 4 .zero).subst 5 .zero).subst 6 .zero).subst 7 .zero)
      =
      conjList
        [ conjList
            [ betaForm (.num 1) (.num 1) .zero (.num 1)
            , betaForm .zero .zero .zero .zero
            , betaForm .zero .zero .zero .zero ]
        , Form.bAll 10 tSucc <|
            .bEx 12 rowBnd0 <| .bEx 13 rowBnd0 <| .bEx 14 rowBnd0 <|
            .bEx 16 rowBnd0 <| .bEx 17 rowBnd0 <| .bEx 18 rowBnd0 <|
              conjList
                [ conjList
                    [ betaForm (.num 1) (.num 1) (.var 10) (.var 12)
                    , betaForm .zero .zero (.var 10) (.var 13)
                    , betaForm .zero .zero (.var 10) (.var 14) ]
                , conjList
                    [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.var 16)
                    , betaForm .zero .zero (.succ (.var 10)) (.var 17)
                    , betaForm .zero .zero (.succ (.var 10)) (.var 18) ]
                , stepForm3 trivialBeeper ]
        , betaForm (.num 1) (.num 1) tSucc (.num 1) ] := by
    simp [rowBnd0, tSucc, betaForm, Form.bAll, Form.bEx, Form.ex, Form.and,
          Form.subst, Term.subst, subst_conjList,
          subst_stepForm3_low trivialBeeper (by decide : 2 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 3 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 4 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 5 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 6 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 7 < 12)]
  refine Eq.mpr (congrArg Derives hbody_eq) ?_
  apply conjList_intro
  intro part hpart; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpart
  rcases hpart with rfl | rfl | rfl
  · apply conjList_intro
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact derives_betaForm_one_one .zero (by simp [Term.vars])
    · exact derives_betaForm_zero_zero .zero (by simp [Term.vars])
    · exact derives_betaForm_zero_zero .zero (by simp [Term.vars])
  · apply Derives.gen 10
    apply Derives.mp (Derives.k1 _ _)
    have hsub_rowBnd (k : Nat) (hk : 12 ≤ k) (w : Term) : rowBnd0.subst k w = rowBnd0 :=
      term_subst_of_not_mem rowBnd0 k w (hrowBnd_not k hk)
    apply derives_bEx_witness (w := .num 1) (vars_num 1) (hrowBnd_not 12 (by decide)) h1_lt_bnd
    simp only [subst_bEx_ne (by decide : (13 : Nat) ≠ 12), subst_bEx_ne (by decide : (14 : Nat) ≠ 12),
               subst_bEx_ne (by decide : (16 : Nat) ≠ 12), subst_bEx_ne (by decide : (17 : Nat) ≠ 12),
               subst_bEx_ne (by decide : (18 : Nat) ≠ 12), hsub_rowBnd 12 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 13 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (14 : Nat) ≠ 13), subst_bEx_ne (by decide : (16 : Nat) ≠ 13),
               subst_bEx_ne (by decide : (17 : Nat) ≠ 13), subst_bEx_ne (by decide : (18 : Nat) ≠ 13),
               hsub_rowBnd 13 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 14 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (16 : Nat) ≠ 14), subst_bEx_ne (by decide : (17 : Nat) ≠ 14),
               subst_bEx_ne (by decide : (18 : Nat) ≠ 14), hsub_rowBnd 14 (by decide)]
    apply derives_bEx_witness (w := .num 1) (vars_num 1) (hrowBnd_not 16 (by decide)) h1_lt_bnd
    simp only [subst_bEx_ne (by decide : (17 : Nat) ≠ 16), subst_bEx_ne (by decide : (18 : Nat) ≠ 16),
               hsub_rowBnd 16 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 17 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (18 : Nat) ≠ 17), hsub_rowBnd 17 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 18 (by decide)) h0_lt_bnd
    have hinner_eq :
        (((((((conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 10) (.var 12)
              , betaForm .zero .zero (.var 10) (.var 13)
              , betaForm .zero .zero (.var 10) (.var 14) ]
          , conjList
              [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.var 16)
              , betaForm .zero .zero (.succ (.var 10)) (.var 17)
              , betaForm .zero .zero (.succ (.var 10)) (.var 18) ]
          , stepForm3 trivialBeeper ]).subst 12 (.num 1)).subst 13 .zero).subst 14 .zero).subst 16 (.num 1)).subst 17 .zero).subst 18 .zero)
        =
        conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 10) (.num 1)
              , betaForm .zero .zero (.var 10) .zero
              , betaForm .zero .zero (.var 10) .zero ]
          , conjList
              [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.num 1)
              , betaForm .zero .zero (.succ (.var 10)) .zero
              , betaForm .zero .zero (.succ (.var 10)) .zero ]
          , stepClosedForm ] := by
      simp [stepClosedForm, stepClosedTrivial, betaForm, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, subst_conjList]
    refine Eq.mpr (congrArg Derives hinner_eq) ?_
    apply conjList_intro
    intro sub hsub; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl | rfl
    · apply conjList_intro
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact derives_betaForm_one_one (.var 10) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 10) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 10) (by simp [Term.vars])
    · apply conjList_intro
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact derives_betaForm_one_one (.succ (.var 10)) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.succ (.var 10)) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.succ (.var 10)) (by simp [Term.vars])
    · exact hstep_der
  · exact derives_betaForm_one_one tSucc (by simp [tSucc, Term.vars])

#print axioms pa_sound
#print axioms pa_consistent
#print axioms pa_not_derives_neg_infinitely_often
#print axioms pa_not_derives_neg_infinitely_many_times
#print axioms pa_derives_trivial_beeper
#print axioms pa_derives_finite_beep

end BeeperPA
