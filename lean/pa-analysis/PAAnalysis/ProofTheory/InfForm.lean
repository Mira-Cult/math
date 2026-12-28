import PAAnalysis.Compatibility.PA

/-!
# Closed Infinitary NNF Formulas, PA Translation, Substitution, and Soundness

Self-contained (`import Init` only) representation of closed infinitary negation-normal-form
formulas `InfForm` over `Nat`, involutive De Morgan negation, uniform syntactic rank `RankLe`,
semantic truth `holdsInf`, translation from `BeeperPA.Spec.PA.Form`, capture-avoiding
substitution equivalence, and soundness of `BeeperPA.Spec.PA.Derives` in standard `Nat`.
-/

set_option autoImplicit false

namespace BeeperPA.CutElim

open BeeperPA.Spec
open BeeperPA.Spec.PA

/-! ## 1. Closed Infinitary NNF Formulas (`InfForm`) -/

inductive InfForm where
  | lit : Bool → InfForm
  | and : InfForm → InfForm → InfForm
  | or  : InfForm → InfForm → InfForm
  | all : (Nat → InfForm) → InfForm
  | ex  : (Nat → InfForm) → InfForm

namespace InfForm

def neg : InfForm → InfForm
  | .lit b   => .lit (!b)
  | .and A B => .or A.neg B.neg
  | .or  A B => .and A.neg B.neg
  | .all f   => .ex (fun n => (f n).neg)
  | .ex  f   => .all (fun n => (f n).neg)

@[simp] theorem neg_neg : (A : InfForm) → A.neg.neg = A
  | .lit b   => by simp [neg]
  | .and A B => by simp [neg, neg_neg A, neg_neg B]
  | .or  A B => by simp [neg, neg_neg A, neg_neg B]
  | .all f   => by simp [neg]; funext n; exact neg_neg (f n)
  | .ex  f   => by simp [neg]; funext n; exact neg_neg (f n)

def holdsInf : InfForm → Prop
  | .lit b   => b = true
  | .and A B => A.holdsInf ∧ B.holdsInf
  | .or  A B => A.holdsInf ∨ B.holdsInf
  | .all f   => ∀ n : Nat, (f n).holdsInf
  | .ex  f   => ∃ n : Nat, (f n).holdsInf

theorem holdsInf_neg : (A : InfForm) → (A.neg.holdsInf ↔ ¬ A.holdsInf)
  | .lit b => by cases b <;> simp [neg, holdsInf]
  | .and A B => by
    simp only [neg, holdsInf, holdsInf_neg A, holdsInf_neg B]
    constructor
    · rintro (hA | hB) ⟨h1, h2⟩
      · exact hA h1
      · exact hB h2
    · intro h
      by_cases hA : A.holdsInf
      · exact .inr (fun hB => h ⟨hA, hB⟩)
      · exact .inl hA
  | .or A B => by
    simp only [neg, holdsInf, holdsInf_neg A, holdsInf_neg B]
    constructor
    · rintro ⟨hA, hB⟩ (h1 | h2)
      · exact hA h1
      · exact hB h2
    · intro h
      exact ⟨fun hA => h (.inl hA), fun hB => h (.inr hB)⟩
  | .all f => by
    simp only [neg, holdsInf]
    constructor
    · rintro ⟨n, hn⟩ hall
      exact (holdsInf_neg (f n)).mp hn (hall n)
    · intro h
      exact Classical.byContradiction fun hno =>
        h fun n => Classical.byContradiction fun hfn =>
          hno ⟨n, (holdsInf_neg (f n)).mpr hfn⟩
  | .ex f => by
    simp only [neg, holdsInf]
    constructor
    · rintro hall ⟨n, hn⟩
      exact (holdsInf_neg (f n)).mp (hall n) hn
    · intro h n
      exact (holdsInf_neg (f n)).mpr fun hn => h ⟨n, hn⟩

end InfForm

/-! ## 2. Uniform Finite Formula Rank (`RankLe`) -/

inductive RankLe : Nat → InfForm → Prop
  | lit (r : Nat) (b : Bool) : RankLe r (.lit b)
  | and {r : Nat} {A B : InfForm} : RankLe r A → RankLe r B → RankLe (r + 1) (.and A B)
  | or  {r : Nat} {A B : InfForm} : RankLe r A → RankLe r B → RankLe (r + 1) (.or A B)
  | all {r : Nat} {f : Nat → InfForm} : (∀ n : Nat, RankLe r (f n)) → RankLe (r + 1) (.all f)
  | ex  {r : Nat} {f : Nat → InfForm} : (∀ n : Nat, RankLe r (f n)) → RankLe (r + 1) (.ex f)

theorem RankLe_mono {r1 r2 : Nat} {A : InfForm} (h : r1 ≤ r2) (hr : RankLe r1 A) :
    RankLe r2 A := by
  induction hr generalizing r2 with
  | lit _ b => exact .lit r2 b
  | and _ _ ihA ihB =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .and (ihA (by omega)) (ihB (by omega))
  | or _ _ ihA ihB =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .or (ihA (by omega)) (ihB (by omega))
  | all _ ihf =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .all (fun n => ihf n (by omega))
  | ex _ ihf =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .ex (fun n => ihf n (by omega))

theorem RankLe_neg {r : Nat} {A : InfForm} (hr : RankLe r A) : RankLe r A.neg := by
  induction hr with
  | lit r b => exact .lit r (!b)
  | and _ _ ihA ihB => exact .or ihA ihB
  | or _ _ ihA ihB => exact .and ihA ihB
  | all _ ihf => exact .ex ihf
  | ex _ ihf => exact .all ihf

/-! ## 3. Translation from `PA.Form` to `InfForm` & Substitution Lemmas -/

def paRank : Form → Nat
  | .eq _ _  => 0
  | .lt _ _  => 0
  | .neg p   => paRank p
  | .imp p q => max (paRank p) (paRank q) + 1
  | .all _ p => paRank p + 1

def translate (env : Env) : Form → InfForm
  | .eq t u  => .lit (decide (t.eval env = u.eval env))
  | .lt t u  => .lit (decide (t.eval env < u.eval env))
  | .neg p   => (translate env p).neg
  | .imp p q => .or (translate env p).neg (translate env q)
  | .all x p => .all (fun v => translate (env.update x v) p)

theorem RankLe_translate : (p : Form) → (env : Env) → RankLe (paRank p) (translate env p)
  | .eq _ _, _ => .lit 0 _
  | .lt _ _, _ => .lit 0 _
  | .neg p, env => RankLe_neg (RankLe_translate p env)
  | .imp p q, env =>
    .or (RankLe_mono (Nat.le_max_left _ _) (RankLe_neg (RankLe_translate p env)))
        (RankLe_mono (Nat.le_max_right _ _) (RankLe_translate q env))
  | .all x p, env => .all (fun v => RankLe_translate p (env.update x v))

theorem translate_holds : (p : Form) → (env : Env) →
    ((translate env p).holdsInf ↔ p.holds env)
  | .eq t u, env => by simp [translate, InfForm.holdsInf, Form.holds]
  | .lt t u, env => by simp [translate, InfForm.holdsInf, Form.holds]
  | .neg p, env => by
    simp [translate, InfForm.holdsInf_neg, Form.holds, translate_holds p env]
  | .imp p q, env => by
    simp only [translate, InfForm.holdsInf, InfForm.holdsInf_neg, Form.holds,
      translate_holds p env, translate_holds q env]
    constructor
    · rintro (hnp | hq) hp
      · exact absurd hp hnp
      · exact hq
    · intro hpq
      by_cases hp : p.holds env
      · exact .inr (hpq hp)
      · exact .inl hp
  | .all x p, env => by
    simp only [translate, InfForm.holdsInf, Form.holds]
    exact ⟨fun h v => (translate_holds p (env.update x v)).mp (h v),
           fun h v => (translate_holds p (env.update x v)).mpr (h v)⟩

/-! ### Environment Congruence and Capture-Avoiding Substitution -/

theorem env_update_self (env : Env) (x v1 v2 : Nat) :
    (env.update x v1).update x v2 = env.update x v2 := by
  funext y
  unfold Env.update
  by_cases hy : y = x <;> simp [hy]

theorem env_update_comm (env : Env) {x y : Nat} (hne : x ≠ y) (vx vy : Nat) :
    (env.update x vx).update y vy = (env.update y vy).update x vx := by
  funext z
  unfold Env.update
  by_cases hzx : z = x
  · subst hzx; simp [hne]
  · by_cases hzy : z = y
    · subst hzy; simp [hzx]
    · simp [hzx, hzy]

theorem term_eval_congr : (t : Term) → {env1 env2 : Env} →
    (∀ v ∈ t.vars, env1 v = env2 v) → t.eval env1 = t.eval env2
  | .var i, _, _, h => h i (by simp [Term.vars])
  | .zero, _, _, _ => rfl
  | .succ t, _, _, h => congrArg (· + 1) (term_eval_congr t h)
  | .add t u, _, _, h =>
    have ht := term_eval_congr t (fun v hv => h v (List.mem_append_left _ hv))
    have hu := term_eval_congr u (fun v hv => h v (List.mem_append_right _ hv))
    by simp [Term.eval, ht, hu]
  | .mul t u, _, _, h =>
    have ht := term_eval_congr t (fun v hv => h v (List.mem_append_left _ hv))
    have hu := term_eval_congr u (fun v hv => h v (List.mem_append_right _ hv))
    by simp [Term.eval, ht, hu]

theorem term_eval_update_not_mem (t : Term) (env : Env) {x : Nat} (hx : x ∉ t.vars) (val : Nat) :
    t.eval (env.update x val) = t.eval env := by
  apply term_eval_congr
  intro v hv
  unfold Env.update
  have hne : v ≠ x := fun heq => hx (heq ▸ hv)
  simp [hne]

theorem term_eval_subst (env : Env) (x : Nat) (s : Term) : (t : Term) →
    (t.subst x s).eval env = t.eval (env.update x (s.eval env))
  | .var j => by
    simp only [Term.subst]
    by_cases h : j = x <;> simp [h, Term.eval, Env.update]
  | .zero => rfl
  | .succ t => congrArg (· + 1) (term_eval_subst env x s t)
  | .add t u => by
    simp [Term.subst, Term.eval, term_eval_subst env x s t, term_eval_subst env x s u]
  | .mul t u => by
    simp [Term.subst, Term.eval, term_eval_subst env x s t, term_eval_subst env x s u]

theorem translate_congr : (p : Form) → {env1 env2 : Env} →
    (∀ v ∈ p.freeVars, env1 v = env2 v) → translate env1 p = translate env2 p
  | .eq t u, _, _, h => by
    have ht := term_eval_congr t (fun v hv => h v (List.mem_append_left _ hv))
    have hu := term_eval_congr u (fun v hv => h v (List.mem_append_right _ hv))
    simp [translate, ht, hu]
  | .lt t u, _, _, h => by
    have ht := term_eval_congr t (fun v hv => h v (List.mem_append_left _ hv))
    have hu := term_eval_congr u (fun v hv => h v (List.mem_append_right _ hv))
    simp [translate, ht, hu]
  | .neg p, _, _, h => congrArg InfForm.neg (translate_congr p h)
  | .imp p q, _, _, h => by
    have hp := translate_congr p (fun v hv => h v (List.mem_append_left _ hv))
    have hq := translate_congr q (fun v hv => h v (List.mem_append_right _ hv))
    simp [translate, hp, hq]
  | .all x p, env1, env2, h => by
    simp only [translate]
    congr 1; funext val
    apply translate_congr p
    intro v hv
    unfold Env.update
    by_cases hvx : v = x
    · simp [hvx]
    · simp only [hvx, ↓reduceIte]
      apply h v
      simp only [Form.freeVars, List.mem_filter, bne_iff_ne]
      exact ⟨hv, hvx⟩

theorem form_holds_congr (p : Form) {env1 env2 : Env}
    (h : ∀ v ∈ p.freeVars, env1 v = env2 v) : p.holds env1 ↔ p.holds env2 := by
  rw [← translate_holds p env1, ← translate_holds p env2, translate_congr p h]

theorem translate_subst : (p : Form) → (env : Env) → {x : Nat} → {s : Term} →
    SafeSubst x s p →
    translate env (p.subst x s) = translate (env.update x (s.eval env)) p
  | .eq t u, env, x, s, _ => by
    simp [Form.subst, translate, term_eval_subst]
  | .lt t u, env, x, s, _ => by
    simp [Form.subst, translate, term_eval_subst]
  | .neg p, env, x, s, hs => by
    simp [Form.subst, translate, translate_subst p env hs]
  | .imp p q, env, x, s, ⟨hp, hq⟩ => by
    simp [Form.subst, translate, translate_subst p env hp, translate_subst q env hq]
  | .all y p, env, x, s, hs => by
    simp only [Form.subst]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, translate]
      congr 1; funext val
      rw [env_update_self]
    · simp only [hyx, ↓reduceIte, translate]
      rcases hs with rfl | ⟨hynot, hsp⟩
      · exact absurd rfl hyx
      · congr 1; funext val
        rw [translate_subst p (env.update y val) hsp]
        rw [term_eval_update_not_mem s env hynot val]
        rw [env_update_comm env hyx val (s.eval env)]

theorem form_holds_subst {p : Form} {env : Env} {x : Nat} {s : Term} (hs : SafeSubst x s p) :
    (p.subst x s).holds env ↔ p.holds (env.update x (s.eval env)) := by
  rw [← translate_holds, ← translate_holds, translate_subst p env hs]

/-! ### Derived Connective Translations (`or`, `and`, `ex`, `bAll`, `top`, `bot`, `le`) -/

@[simp] theorem translate_top (env : Env) : translate env Form.top = .lit true := rfl

@[simp] theorem translate_bot (env : Env) : translate env Form.bot = .lit false := rfl

@[simp] theorem translate_le (env : Env) (t u : Term) :
    translate env (.le t u) = .lit (decide (t.eval env < u.eval env + 1)) := rfl

@[simp] theorem translate_or (env : Env) (p q : Form) :
    translate env (.or p q) = .or (translate env p) (translate env q) := by
  simp [Form.or, translate]

@[simp] theorem translate_and (env : Env) (p q : Form) :
    translate env (.and p q) = .and (translate env p) (translate env q) := by
  simp [Form.and, translate, InfForm.neg]

@[simp] theorem translate_ex (env : Env) (x : Nat) (p : Form) :
    translate env (.ex x p) = .ex (fun v => translate (env.update x v) p) := by
  simp [Form.ex, translate, InfForm.neg]

theorem translate_bAll (env : Env) (x : Nat) (bound : Term) (p : Form)
    (hx : x ∉ bound.vars) :
    translate env (.bAll x bound p) =
      .all (fun n => .or (.lit (!decide (n < bound.eval env)))
        (translate (env.update x n) p)) := by
  simp only [Form.bAll, translate, InfForm.neg]
  congr 1; funext n
  have hvar : (Term.var x).eval (env.update x n) = n := by simp [Term.eval, Env.update]
  have hbnd : bound.eval (env.update x n) = bound.eval env :=
    term_eval_update_not_mem bound env hx n
  rw [hvar, hbnd]

/-! ## 4. Standard Soundness of `PA.Derives` in `Nat` -/

theorem pa_sound {p : Form} (h : Derives p) : SentenceTrue p := by
  induction h with
  | mp _ _ ih1 ih2 => intro env; exact ih1 env (ih2 env)
  | gen x _ ih => intro env val; exact ih (env.update x val)
  | k1 _ _ => intro _ hp _; exact hp
  | k2 _ _ _ => intro _ h1 h2 hp; exact h1 hp (h2 hp)
  | k3 p q =>
    intro env hnn hp
    exact Classical.byContradiction fun hnq => hnn hnq hp
  | allDist _ _ _ => intro _ h1 h2 v; exact h1 v (h2 v)
  | allVacuous x p hx =>
    intro env hp val
    refine (form_holds_congr p ?_).mp hp
    intro v hv
    unfold Env.update
    have hne : v ≠ x := fun heq => hx (heq ▸ hv)
    simp [hne]
  | allElim x t p hs =>
    intro env hall
    exact (form_holds_subst hs).mpr (hall (t.eval env))
  | eqRefl _ => intro _; rfl
  | eqSubst x t u p ht hu =>
    intro env heq hpt
    have h1 := (form_holds_subst ht).mp hpt
    change t.eval env = u.eval env at heq
    rw [heq] at h1
    exact (form_holds_subst hu).mpr h1
  | pa1 t => intro env h; simp [Form.holds, Term.eval] at h
  | pa2 t u => intro env h; simp [Form.holds, Term.eval] at h; exact h
  | pa3 t => intro env; simp [Form.holds, Term.eval]
  | pa4 t u => intro env; simp [Form.holds, Term.eval]; omega
  | pa5 t => intro env; simp [Form.holds, Term.eval]
  | pa6 t u => intro env; simp [Form.holds, Term.eval, Nat.mul_succ]
  | ltZero t => intro env h; simp [Form.holds, Term.eval] at h
  | ltSucc t u =>
    intro env h
    apply h
    · intro hlt hnot
      change t.eval env < u.eval env + 1 at hlt
      change ¬ (t.eval env < u.eval env) at hnot
      change t.eval env = u.eval env
      omega
    · intro hor
      change (¬ (t.eval env < u.eval env) → t.eval env = u.eval env) at hor
      change t.eval env < u.eval env + 1
      by_cases hlt : t.eval env < u.eval env
      · omega
      · have heq := hor hlt
        omega
  | ind x p h0 hs =>
    intro env hbase hstep val
    induction val with
    | zero =>
      have := (form_holds_subst h0).mp hbase
      simpa [Term.eval] using this
    | succ m ih =>
      have hsm := hstep m ih
      have := (form_holds_subst hs).mp hsm
      simpa [Term.eval, Env.update, env_update_self] using this

end BeeperPA.CutElim
