import TMLibPA.PAPairArithmetic
import TMLibPA.PAFreeInstantiate

/-!
# Fast Sequent / Natural-Deduction Engine for `BeeperPA.Spec.PA.Derives`

Provides a lightweight context judgment `Prov Γ p := Derives (impList Γ p)` over the exact
pinned Hilbert calculus `BeeperPA.Spec.PA.Derives` (zero new axioms, zero `sorry`, zero
`native_decide`), including:
- Structural rules (`ofDerives`, `assume`, `weakHead`, `weakSub`, `cut`, `impI`, `impE`, `ded`)
- All propositional connectives (`and`, `or`, `iff`, `neg`, `bot`, `em`, `byContra`, `cases`,
  `conjList`, `disjList`)
- First-order and bounded quantifiers (`allI/E`, `exI/E`, `bAllI/E`, `bExI/E`)
- Equality, order, elementary arithmetic, subtraction gap, and `0`/`S y` case analysis in context
- Ordinary induction (`indOn`, `indOnTerm`), strong/course-of-values induction (`strongIndOn`,
  `strongIndOnTerm`), and least-number principle (`leastNum`) in arbitrary contexts
- Lightweight structural freshness and substitution lemmas.
-/
namespace PAKit.ND

open BeeperPA.Spec.PA BeeperPA.Spec.TraceEncoding BeeperPA.PAControls
open TMLibPA.CertifiedArithmetic TMLibPA.QuantifierBounds TMLibPA.RelationalLet
open TMLibPA.LeastOrigin TMLibPA.Euclidean TMLibPA.BetaWrite TMLibPA.BetaAppend
open TMLibPA.BetaGrowingProjection TMLibPA.PAPairArithmetic

set_option autoImplicit false

/-! ## 1. Lightweight Freshness & Substitution Infrastructure -/

def FreshInCtx (x : Nat) (Γ : List Form) : Prop := ∀ f ∈ Γ, x ∉ f.freeVars

def freshInB (x : Nat) (p : Form) : Bool := !p.freeVars.contains x
def freshInCtxB (x : Nat) (Γ : List Form) : Bool := Γ.all (freshInB x)

theorem freshInB_exact (x : Nat) (p : Form) : freshInB x p = true ↔ x ∉ p.freeVars := by
  simp [freshInB]

theorem freshInCtxB_exact (x : Nat) (Γ : List Form) :
    freshInCtxB x Γ = true ↔ FreshInCtx x Γ := by
  simp [freshInCtxB, FreshInCtx, freshInB_exact]

theorem freshInCtx_nil (x : Nat) : FreshInCtx x [] := fun _ h => nomatch h

theorem freshInCtx_cons {x : Nat} {a : Form} {Γ : List Form}
    (ha : x ∉ a.freeVars) (hΓ : FreshInCtx x Γ) : FreshInCtx x (a :: Γ) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | h
  · exact ha
  · exact hΓ f h

theorem freshInCtx_of_sub {x : Nat} {Γ Δ : List Form}
    (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : FreshInCtx x Δ) : FreshInCtx x Γ :=
  fun f hf => hΔ f (hsub f hf)

theorem term_vars_num : (n : Nat) → (Term.num n).vars = []
  | 0 => rfl
  | n + 1 => term_vars_num n

theorem not_mem_num_vars (x n : Nat) : x ∉ (Term.num n).vars := by
  rw [term_vars_num]; simp

theorem term_subst_num (x : Nat) (s : Term) : (n : Nat) → (Term.num n).subst x s = .num n
  | 0 => rfl
  | n + 1 => congrArg Term.succ (term_subst_num x s n)

theorem term_subst_of_not_free (t : Term) (x : Nat) (s : Term) (hx : x ∉ t.vars) :
    t.subst x s = t :=
  term_subst_of_not_mem t x s hx

theorem form_subst_of_not_free (p : Form) (x : Nat) (s : Term) (hx : x ∉ p.freeVars) :
    p.subst x s = p :=
  form_subst_fixed x s p hx

theorem subst_and (p q : Form) (x : Nat) (s : Term) :
    (Form.and p q).subst x s = .and (p.subst x s) (q.subst x s) := rfl

theorem subst_or (p q : Form) (x : Nat) (s : Term) :
    (Form.or p q).subst x s = .or (p.subst x s) (q.subst x s) := rfl

theorem subst_iff (p q : Form) (x : Nat) (s : Term) :
    (Form.iff p q).subst x s = .iff (p.subst x s) (q.subst x s) := rfl

theorem subst_le (a b : Term) (x : Nat) (s : Term) :
    (Form.le a b).subst x s = .le (a.subst x s) (b.subst x s) := rfl

theorem subst_bot (x : Nat) (s : Term) : Form.bot.subst x s = .bot := rfl
theorem subst_top (x : Nat) (s : Term) : Form.top.subst x s = .top := rfl

theorem subst_bAll_ne {x y : Nat} (hne : y ≠ x) (bnd s : Term) (p : Form) :
    (Form.bAll y bnd p).subst x s = .bAll y (bnd.subst x s) (p.subst x s) := by
  simp [Form.bAll, Form.subst, Term.subst, hne]

theorem not_mem_freeVars_neg {x : Nat} {p : Form} (h : x ∉ p.freeVars) :
    x ∉ (Form.neg p).freeVars := h

theorem not_mem_freeVars_imp {x : Nat} {p q : Form} (hp : x ∉ p.freeVars) (hq : x ∉ q.freeVars) :
    x ∉ (Form.imp p q).freeVars := by
  simp [Form.freeVars, hp, hq]

theorem not_mem_freeVars_or {x : Nat} {p q : Form} (hp : x ∉ p.freeVars) (hq : x ∉ q.freeVars) :
    x ∉ (Form.or p q).freeVars := not_mem_freeVars_imp hp hq

theorem not_mem_freeVars_and {x : Nat} {p q : Form} (hp : x ∉ p.freeVars) (hq : x ∉ q.freeVars) :
    x ∉ (Form.and p q).freeVars := not_mem_freeVars_imp hp hq

theorem not_mem_freeVars_iff {x : Nat} {p q : Form} (hp : x ∉ p.freeVars) (hq : x ∉ q.freeVars) :
    x ∉ (Form.iff p q).freeVars :=
  not_mem_freeVars_and (not_mem_freeVars_imp hp hq) (not_mem_freeVars_imp hq hp)

theorem not_mem_freeVars_all_self (x : Nat) (p : Form) : x ∉ (Form.all x p).freeVars := by
  simp [Form.freeVars]

theorem not_mem_freeVars_ex_self (x : Nat) (p : Form) : x ∉ (Form.ex x p).freeVars := by
  simp [Form.ex, Form.freeVars]

theorem not_mem_freeVars_all {x y : Nat} {p : Form} (h : x = y ∨ x ∉ p.freeVars) :
    x ∉ (Form.all y p).freeVars := by
  rcases h with rfl | hp
  · exact not_mem_freeVars_all_self x p
  · simp [Form.freeVars, hp]

theorem not_mem_freeVars_ex {x y : Nat} {p : Form} (h : x = y ∨ x ∉ p.freeVars) :
    x ∉ (Form.ex y p).freeVars := not_mem_freeVars_all h

theorem not_mem_freeVars_bAll {x y : Nat} {bnd : Term} {p : Form}
    (h : x = y ∨ (x ∉ bnd.vars ∧ x ∉ p.freeVars)) :
    x ∉ (Form.bAll y bnd p).freeVars := by
  rcases h with rfl | ⟨hb, hp⟩
  · simp [Form.bAll, Form.freeVars]
  · simp [Form.bAll, Form.freeVars, Term.vars, hb, hp]

theorem not_mem_freeVars_bEx {x y : Nat} {bnd : Term} {p : Form}
    (h : x = y ∨ (x ∉ bnd.vars ∧ x ∉ p.freeVars)) :
    x ∉ (Form.bEx y bnd p).freeVars := by
  rcases h with rfl | ⟨hb, hp⟩
  · simp [Form.bEx, Form.ex, Form.freeVars]
  · simp [Form.bEx, Form.ex, Form.and, Form.freeVars, Term.vars, hb, hp]

theorem not_mem_vars_subst_term {x y : Nat} {s : Term} (hs : y ∉ s.vars) :
    ∀ a : Term, y ∉ a.vars → y ∉ (a.subst x s).vars := by
  intro a ha
  induction a with
  | var z =>
    simp only [Term.vars, List.mem_singleton] at ha
    by_cases hzx : z = x
    · subst hzx; simpa [Term.subst] using hs
    · simp [Term.subst, Term.vars, hzx, ha]
  | zero => simp [Term.subst, Term.vars]
  | succ a ih => exact ih ha
  | add a b iha ihb =>
    simp only [Term.vars, List.mem_append, not_or] at ha
    simp only [Term.subst, Term.vars, List.mem_append, not_or]
    exact ⟨iha ha.1, ihb ha.2⟩
  | mul a b iha ihb =>
    simp only [Term.vars, List.mem_append, not_or] at ha
    simp only [Term.subst, Term.vars, List.mem_append, not_or]
    exact ⟨iha ha.1, ihb ha.2⟩

theorem not_mem_freeVars_subst {x y : Nat} {s : Term} {p : Form}
    (hx : y ∉ p.freeVars ∨ y = x) (hs : y ∉ s.vars) :
    y ∉ (p.subst x s).freeVars := by
  rcases hx with hnp | rfl
  · induction p with
    | eq t u =>
      simp only [Form.freeVars, List.mem_append, not_or] at hnp
      simp only [Form.subst, Form.freeVars, List.mem_append, not_or]
      exact ⟨not_mem_vars_subst_term hs t hnp.1, not_mem_vars_subst_term hs u hnp.2⟩
    | lt t u =>
      simp only [Form.freeVars, List.mem_append, not_or] at hnp
      simp only [Form.subst, Form.freeVars, List.mem_append, not_or]
      exact ⟨not_mem_vars_subst_term hs t hnp.1, not_mem_vars_subst_term hs u hnp.2⟩
    | imp a b iha ihb =>
      simp only [Form.freeVars, List.mem_append, not_or] at hnp
      simp only [Form.subst, Form.freeVars, List.mem_append, not_or]
      exact ⟨iha hnp.1, ihb hnp.2⟩
    | neg a iha => exact iha hnp
    | all z a iha =>
      by_cases hzx : z = x
      · subst hzx; simpa [Form.subst] using hnp
      · simp only [Form.subst, if_neg hzx]
        by_cases hzy : y = z
        · subst hzy; simp [Form.freeVars]
        · have hyna : y ∉ a.freeVars := by
            intro hm; apply hnp; simp [Form.freeVars, List.mem_filter, hm, hzy]
          simp [Form.freeVars, iha hyna]
  · exact subst_removes_bound y p s hs

theorem safe_zero (x : Nat) (p : Form) : SafeSubst x .zero p :=
  safeSubst_of_vars_nil x rfl p

theorem safe_num (x n : Nat) (p : Form) : SafeSubst x (.num n) p :=
  safeSubst_of_vars_nil x (term_vars_num n) p

theorem safe_self (x : Nat) (p : Form) : SafeSubst x (.var x) p :=
  safeSubst_var_self x p

theorem safe_succ_self (x : Nat) (p : Form) : SafeSubst x (.succ (.var x)) p :=
  safe_successor_self x p

theorem safe_of_check {x : Nat} {t : Term} {p : Form} (h : safeCheck x t p = true) :
    SafeSubst x t p :=
  (safeCheck_exact x t p).mp h

theorem safe_and {x : Nat} {s : Term} {p q : Form}
    (hp : SafeSubst x s p) (hq : SafeSubst x s q) : SafeSubst x s (.and p q) := ⟨hp, hq⟩

theorem safe_or {x : Nat} {s : Term} {p q : Form}
    (hp : SafeSubst x s p) (hq : SafeSubst x s q) : SafeSubst x s (.or p q) := ⟨hp, hq⟩

theorem safe_iff {x : Nat} {s : Term} {p q : Form}
    (hp : SafeSubst x s p) (hq : SafeSubst x s q) : SafeSubst x s (.iff p q) :=
  ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩

theorem safe_bAll {x y : Nat} {bnd s : Term} {p : Form}
    (h : y = x ∨ (y ∉ s.vars ∧ SafeSubst x s p)) : SafeSubst x s (.bAll y bnd p) := by
  rcases h with rfl | ⟨hy, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hy, trivial, hp⟩

theorem safe_bEx {x y : Nat} {bnd s : Term} {p : Form}
    (h : y = x ∨ (y ∉ s.vars ∧ SafeSubst x s p)) : SafeSubst x s (.bEx y bnd p) := by
  rcases h with rfl | ⟨hy, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hy, trivial, hp⟩

/-! ## 2. Context Judgment `Prov Γ p` and Structural Core -/

def impList : List Form → Form → Form
  | [], p => p
  | h :: Γ, p => .imp h (impList Γ p)

abbrev Prov (Γ : List Form) (p : Form) : Prop := Derives (impList Γ p)

theorem impList_freeVars {Γ : List Form} {p : Form} {x : Nat}
    (hΓ : FreshInCtx x Γ) (hp : x ∉ p.freeVars) : x ∉ (impList Γ p).freeVars := by
  induction Γ with
  | nil => exact hp
  | cons a Γ ih =>
    simp only [impList, Form.freeVars, List.mem_append, not_or]
    exact ⟨hΓ a List.mem_cons_self, ih (fun f hf => hΓ f (List.mem_cons_of_mem _ hf))⟩

theorem ofDerives {Γ : List Form} {p : Form} (h : Derives p) : Prov Γ p := by
  induction Γ with
  | nil => exact h
  | cons _ _ ih => exact weaken _ ih

theorem weakHead {Γ : List Form} {h p : Form} (hp : Prov Γ p) : Prov (h :: Γ) p :=
  weaken h hp

theorem assumeHead {Γ : List Form} {p : Form} : Prov (p :: Γ) p := by
  induction Γ with
  | nil => exact imp_id p
  | cons a Γ ih => exact imp_swap (weaken a ih)

theorem assume {Γ : List Form} {p : Form} (hp : p ∈ Γ) : Prov Γ p := by
  induction Γ with
  | nil => cases hp
  | cons a Γ ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact assumeHead
    · exact weakHead (ih h)

theorem swapHead {Γ : List Form} {a b p : Form} (h : Prov (a :: b :: Γ) p) :
    Prov (b :: a :: Γ) p :=
  imp_swap h

private theorem imp_dist_ctx (a : Form) {A B C : Form} (h : Derives (.imp A (.imp B C))) :
    Derives (.imp (.imp a A) (.imp (.imp a B) (.imp a C))) :=
  imp_syl (postComp a h) (Derives.k2 a B C)

private theorem impList_k2 (Γ : List Form) (p q : Form) :
    Derives (.imp (impList Γ (.imp p q)) (.imp (impList Γ p) (impList Γ q))) := by
  induction Γ with
  | nil => exact imp_id (.imp p q)
  | cons a Γ ih => exact imp_dist_ctx a ih

theorem impE {Γ : List Form} {p q : Form}
    (hpq : Prov Γ (.imp p q)) (hp : Prov Γ p) : Prov Γ q :=
  Derives.mp (Derives.mp (impList_k2 Γ p q) hpq) hp

private theorem swap_imp_rule (a b c : Form) :
    Derives (.imp (.imp a (.imp b c)) (.imp b (.imp a c))) :=
  imp_swap (imp_syl (Derives.k1 b a) (imp_swap (Derives.k2 a b c)))

private theorem impList_push_imp (Γ : List Form) (p q : Form) :
    Derives (.imp (impList (p :: Γ) q) (impList Γ (.imp p q))) := by
  induction Γ with
  | nil => exact imp_id (.imp p q)
  | cons a Γ ih =>
    exact imp_syl (swap_imp_rule p a (impList Γ q)) (postComp a ih)

private theorem impList_pull_imp (Γ : List Form) (p q : Form) :
    Derives (.imp (impList Γ (.imp p q)) (impList (p :: Γ) q)) := by
  induction Γ with
  | nil => exact imp_id (.imp p q)
  | cons a Γ ih =>
    exact imp_syl (postComp a ih) (swap_imp_rule a p (impList Γ q))

theorem impI {Γ : List Form} {p q : Form} (h : Prov (p :: Γ) q) : Prov Γ (.imp p q) :=
  Derives.mp (impList_push_imp Γ p q) h

theorem impUnI {Γ : List Form} {p q : Form} (h : Prov Γ (.imp p q)) : Prov (p :: Γ) q :=
  Derives.mp (impList_pull_imp Γ p q) h

theorem ded {Γ : List Form} {p q : Form} : Prov (p :: Γ) q ↔ Prov Γ (.imp p q) :=
  ⟨impI, impUnI⟩

theorem lift1 {Γ : List Form} {p q : Form} (h : Derives (.imp p q)) (hp : Prov Γ p) : Prov Γ q :=
  impE (ofDerives h) hp

theorem lift2 {Γ : List Form} {p q r : Form} (h : Derives (.imp p (.imp q r)))
    (hp : Prov Γ p) (hq : Prov Γ q) : Prov Γ r :=
  impE (impE (ofDerives h) hp) hq

theorem cut {Γ : List Form} {p q : Form} (hp : Prov Γ p) (hq : Prov (p :: Γ) q) : Prov Γ q :=
  impE (impI hq) hp

theorem weakSub {Γ Δ : List Form} {p : Form} (hsub : ∀ f ∈ Γ, f ∈ Δ) (h : Prov Γ p) : Prov Δ p := by
  induction Γ generalizing p with
  | nil => exact ofDerives h
  | cons a Γ ih =>
    have h1 : Prov Δ (.imp a p) := ih (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) (impI h)
    exact impE h1 (assume (hsub a List.mem_cons_self))

theorem weakAppendR {Γ Δ : List Form} {p : Form} (h : Prov Γ p) : Prov (Γ ++ Δ) p :=
  weakSub (fun _ hf => List.mem_append_left _ hf) h

theorem weakAppendL {Γ Δ : List Form} {p : Form} (h : Prov Γ p) : Prov (Δ ++ Γ) p :=
  weakSub (fun _ hf => List.mem_append_right _ hf) h

/-! ## 3. Propositional Connectives in Context -/

theorem topI {Γ : List Form} : Prov Γ .top := ofDerives (Derives.eqRefl .zero)

theorem botE {Γ : List Form} {q : Form} (h : Prov Γ .bot) : Prov Γ q :=
  lift2 (ex_falso (.eq .zero .zero) q) h (ofDerives (Derives.eqRefl .zero))

theorem negE {Γ : List Form} {p q : Form} (hnp : Prov Γ (.neg p)) (hp : Prov Γ p) : Prov Γ q :=
  lift2 (ex_falso p q) hnp hp

theorem negI {Γ : List Form} {p : Form} (h : Prov (p :: Γ) .bot) : Prov Γ (.neg p) :=
  impE (lift1 (contraRule p .bot) (impI h))
    (ofDerives (Derives.mp (dni (.eq .zero .zero)) (Derives.eqRefl .zero)))

theorem negI_contra {Γ : List Form} {p q : Form}
    (hq : Prov (p :: Γ) q) (hnq : Prov (p :: Γ) (.neg q)) : Prov Γ (.neg p) :=
  negI (negE hnq hq)

theorem dneCtx {Γ : List Form} {p : Form} (h : Prov Γ (.neg (.neg p))) : Prov Γ p :=
  lift1 (dne p) h

theorem dniCtx {Γ : List Form} {p : Form} (h : Prov Γ p) : Prov Γ (.neg (.neg p)) :=
  lift1 (dni p) h

theorem byContra {Γ : List Form} {p : Form} (h : Prov (.neg p :: Γ) .bot) : Prov Γ p :=
  dneCtx (negI h)

theorem em {Γ : List Form} (p : Form) : Prov Γ (.or p (.neg p)) :=
  impI assumeHead

theorem andI {Γ : List Form} {p q : Form} (hp : Prov Γ p) (hq : Prov Γ q) : Prov Γ (.and p q) :=
  lift2 (and_curry p q) hp hq

theorem andEL {Γ : List Form} {p q : Form} (h : Prov Γ (.and p q)) : Prov Γ p :=
  lift1 (and_left p q) h

theorem andER {Γ : List Form} {p q : Form} (h : Prov Γ (.and p q)) : Prov Γ q :=
  lift1 (and_right p q) h

theorem orIL {Γ : List Form} {p q : Form} (hp : Prov Γ p) : Prov Γ (.or p q) :=
  lift1 (or_inl_imp p q) hp

theorem orIR {Γ : List Form} {p q : Form} (hq : Prov Γ q) : Prov Γ (.or p q) :=
  lift1 (or_inr_imp p q) hq

theorem orE {Γ : List Form} {p q r : Form}
    (hor : Prov Γ (.or p q)) (hp : Prov (p :: Γ) r) (hq : Prov (q :: Γ) r) : Prov Γ r := by
  apply byContra
  have h1 : Prov (.neg r :: Γ) (.neg p) :=
    negI (negE (weakHead assumeHead) (impE (weakHead (weakHead (impI hp))) assumeHead))
  have h2 : Prov (.neg r :: Γ) q := impE (weakHead hor) h1
  exact negE assumeHead (impE (weakHead (impI hq)) h2)

theorem casesForm {Γ : List Form} (p : Form) {q : Form}
    (hp : Prov (p :: Γ) q) (hnp : Prov (.neg p :: Γ) q) : Prov Γ q :=
  orE (em p) hp hnp

theorem iffI {Γ : List Form} {p q : Form}
    (hpq : Prov (p :: Γ) q) (hqp : Prov (q :: Γ) p) : Prov Γ (.iff p q) :=
  andI (impI hpq) (impI hqp)

theorem iffEL {Γ : List Form} {p q : Form} (h : Prov Γ (.iff p q)) (hp : Prov Γ p) : Prov Γ q :=
  impE (andEL h) hp

theorem iffER {Γ : List Form} {p q : Form} (h : Prov Γ (.iff p q)) (hq : Prov Γ q) : Prov Γ p :=
  impE (andER h) hq

theorem conjListI {Γ : List Form} : {fs : List Form} → (∀ f ∈ fs, Prov Γ f) → Prov Γ (conjList fs)
  | [], _ => topI
  | [f], h => h f List.mem_cons_self
  | f :: _ :: _, h =>
    andI (h f List.mem_cons_self) (conjListI (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem conjListE {Γ : List Form} : {fs : List Form} → {f : Form} →
    f ∈ fs → Prov Γ (conjList fs) → Prov Γ f
  | [], _, hf, _ => nomatch hf
  | [a], f, hf, h => by
    have heq : f = a := List.mem_singleton.mp hf
    subst heq
    exact h
  | _ :: _ :: _, _, hf, h => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact andEL h
    · exact conjListE hm (andER h)

theorem disjListI {Γ : List Form} : {fs : List Form} → {f : Form} →
    f ∈ fs → Prov Γ f → Prov Γ (disjList fs)
  | [], _, hf, _ => nomatch hf
  | [a], f, hf, h => by
    have heq : f = a := List.mem_singleton.mp hf
    subst heq
    exact h
  | _ :: _ :: _, _, hf, h => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact orIL h
    · exact orIR (disjListI hm h)

theorem disjListE {Γ : List Form} {q : Form} : {fs : List Form} →
    Prov Γ (disjList fs) → (∀ f ∈ fs, Prov (f :: Γ) q) → Prov Γ q
  | [], h, _ => botE h
  | [a], h, hall => cut h (hall a List.mem_cons_self)
  | a :: b :: rest, h, hall =>
    orE h (hall a List.mem_cons_self)
      (disjListE assumeHead (fun f hf => weakSub (by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        (hall f (List.mem_cons_of_mem _ hf))))

/-! ## 4. First-Order and Bounded Quantifiers in Context -/

private theorem impList_all_push (x : Nat) (Γ : List Form) (p : Form)
    (hΓ : FreshInCtx x Γ) :
    Derives (.imp (.all x (impList Γ p)) (impList Γ (.all x p))) := by
  induction Γ with
  | nil => exact imp_id (.all x p)
  | cons b Γ ih =>
    have hb : x ∉ b.freeVars := hΓ b List.mem_cons_self
    have hΓ' : FreshInCtx x Γ := fun f hf => hΓ f (List.mem_cons_of_mem _ hf)
    have s1 := Derives.allDist x b (impList Γ p)
    have s2 : Derives (.imp (.all x (.imp b (impList Γ p))) (.imp b (.all x (impList Γ p)))) :=
      imp_syl s1 (preComp (.all x (impList Γ p)) (Derives.allVacuous x b hb))
    exact imp_syl s2 (postComp b (ih hΓ'))

private theorem impList_allI (x : Nat) (Γ : List Form) (p : Form)
    (hΓ : FreshInCtx x Γ) (h : Prov Γ p) : Prov Γ (.all x p) :=
  Derives.mp (impList_all_push x Γ p hΓ) (Derives.gen x h)

theorem allI {Γ : List Form} (x : Nat) {p : Form} (hΓ : FreshInCtx x Γ)
    (hp : Prov Γ p) : Prov Γ (.all x p) :=
  impList_allI x Γ p hΓ hp

theorem allE {Γ : List Form} (x : Nat) (t : Term) (p : Form) (hs : SafeSubst x t p)
    (h : Prov Γ (.all x p)) : Prov Γ (p.subst x t) :=
  lift1 (Derives.allElim x t p hs) h

theorem allE_eq {Γ : List Form} (x : Nat) (t : Term) (p q : Form)
    (hs : SafeSubst x t p) (heq : p.subst x t = q) (h : Prov Γ (.all x p)) : Prov Γ q :=
  heq ▸ allE x t p hs h

theorem allE_self {Γ : List Form} (x : Nat) (p : Form) (h : Prov Γ (.all x p)) : Prov Γ p :=
  allE_eq x (.var x) p p (safe_self x p) (form_subst_var_self p x) h

theorem exI {Γ : List Form} (x : Nat) (t : Term) (p : Form) (hs : SafeSubst x t p)
    (h : Prov Γ (p.subst x t)) : Prov Γ (.ex x p) :=
  lift1 (ex_enter x t p hs) h

theorem exI_eq {Γ : List Form} (x : Nat) (t : Term) (p q : Form)
    (hs : SafeSubst x t p) (heq : p.subst x t = q) (h : Prov Γ q) : Prov Γ (.ex x p) :=
  exI x t p hs (heq.symm ▸ h)

theorem exI_self {Γ : List Form} (x : Nat) (p : Form) (h : Prov Γ p) : Prov Γ (.ex x p) :=
  exI_eq x (.var x) p p (safe_self x p) (form_subst_var_self p x) h

theorem exE {Γ : List Form} (x : Nat) {p q : Form}
    (hΓ : FreshInCtx x Γ) (hq : x ∉ q.freeVars)
    (hex : Prov Γ (.ex x p)) (hbody : Prov (p :: Γ) q) : Prov Γ q := by
  apply byContra
  have h1 : Prov (.neg q :: Γ) (.neg p) :=
    negI (negE (weakHead assumeHead) (weakSub (by
      intro f hf; rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))
  have h2 : Prov (.neg q :: Γ) (.all x (.neg p)) :=
    allI x (freshInCtx_cons hq hΓ) h1
  exact negE (weakHead hex) h2

theorem bAllI {Γ : List Form} (x : Nat) (bnd : Term) {p : Form}
    (hΓ : FreshInCtx x Γ) (hbody : Prov (.lt (.var x) bnd :: Γ) p) :
    Prov Γ (.bAll x bnd p) :=
  allI x hΓ (impI hbody)

theorem bAllE {Γ : List Form} (x : Nat) (bnd t : Term) (p : Form)
    (hb : x ∉ bnd.vars) (hs : SafeSubst x t p)
    (hall : Prov Γ (.bAll x bnd p)) (hlt : Prov Γ (.lt t bnd)) : Prov Γ (p.subst x t) := by
  have h1 := allE x t (.imp (.lt (.var x) bnd) p) ⟨trivial, hs⟩ hall
  have hsub : (Form.imp (.lt (.var x) bnd) p).subst x t = .imp (.lt t bnd) (p.subst x t) := by
    simp [Form.subst, Term.subst, term_subst_of_not_free bnd x t hb]
  rw [hsub] at h1
  exact impE h1 hlt

theorem bAllE_self {Γ : List Form} (x : Nat) (bnd : Term) (p : Form)
    (hall : Prov Γ (.bAll x bnd p)) (hlt : Prov Γ (.lt (.var x) bnd)) : Prov Γ p :=
  impE (allE_self x (.imp (.lt (.var x) bnd) p) hall) hlt

theorem bExI {Γ : List Form} (x : Nat) (bnd t : Term) (p : Form)
    (hb : x ∉ bnd.vars) (hs : SafeSubst x t p)
    (hlt : Prov Γ (.lt t bnd)) (hp : Prov Γ (p.subst x t)) : Prov Γ (.bEx x bnd p) := by
  have hsub : (Form.and (.lt (.var x) bnd) p).subst x t = .and (.lt t bnd) (p.subst x t) := by
    simp [Form.and, Form.subst, Term.subst, term_subst_of_not_free bnd x t hb]
  exact exI_eq x t (.and (.lt (.var x) bnd) p) (.and (.lt t bnd) (p.subst x t))
    ⟨trivial, hs⟩ hsub (andI hlt hp)

theorem bExE {Γ : List Form} (x : Nat) (bnd : Term) {p q : Form}
    (hΓ : FreshInCtx x Γ) (hq : x ∉ q.freeVars)
    (hex : Prov Γ (.bEx x bnd p)) (hbody : Prov (.lt (.var x) bnd :: p :: Γ) q) : Prov Γ q :=
  exE x hΓ hq hex (cut (andEL assumeHead) (cut (andER (weakHead assumeHead)) (weakSub (by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2))) hbody)))

/-! ## 5. Equality, Order, and Arithmetic in Context -/

theorem eqRefl {Γ : List Form} (t : Term) : Prov Γ (.eq t t) := ofDerives (Derives.eqRefl t)

theorem eqSymm {Γ : List Form} {a b : Term} (h : Prov Γ (.eq a b)) : Prov Γ (.eq b a) :=
  lift1 (eq_symm_imp a b) h

theorem eqTrans {Γ : List Form} {a b c : Term}
    (hab : Prov Γ (.eq a b)) (hbc : Prov Γ (.eq b c)) : Prov Γ (.eq a c) :=
  lift2 (eq_trans_imp a b c) hab hbc

theorem eqSubstCtx {Γ : List Form} (x : Nat) (t u : Term) (p : Form)
    (ht : SafeSubst x t p) (hu : SafeSubst x u p)
    (heq : Prov Γ (.eq t u)) (hp : Prov Γ (p.subst x t)) : Prov Γ (p.subst x u) :=
  lift2 (Derives.eqSubst x t u p ht hu) heq hp

theorem eqSubstCtx_symm {Γ : List Form} (x : Nat) (t u : Term) (p : Form)
    (ht : SafeSubst x t p) (hu : SafeSubst x u p)
    (heq : Prov Γ (.eq u t)) (hp : Prov Γ (p.subst x t)) : Prov Γ (p.subst x u) :=
  eqSubstCtx x t u p ht hu (eqSymm heq) hp

theorem congrSucc {Γ : List Form} {a b : Term} (h : Prov Γ (.eq a b)) :
    Prov Γ (.eq (.succ a) (.succ b)) :=
  lift1 (succ_eq_imp a b) h

theorem congrAddL {Γ : List Form} {a b : Term} (c : Term) (h : Prov Γ (.eq a b)) :
    Prov Γ (.eq (.add a c) (.add b c)) :=
  lift1 (add_cong_left_imp a b c) h

theorem congrAddR {Γ : List Form} (c : Term) {a b : Term} (h : Prov Γ (.eq a b)) :
    Prov Γ (.eq (.add c a) (.add c b)) :=
  lift1 (add_cong_right_imp c a b) h

theorem congrAdd {Γ : List Form} {a b c d : Term}
    (hab : Prov Γ (.eq a b)) (hcd : Prov Γ (.eq c d)) :
    Prov Γ (.eq (.add a c) (.add b d)) :=
  eqTrans (congrAddL c hab) (congrAddR b hcd)

theorem congrMulL {Γ : List Form} {a b : Term} (c : Term) (h : Prov Γ (.eq a b)) :
    Prov Γ (.eq (.mul a c) (.mul b c)) :=
  lift1 (mul_cong_left_imp a b c) h

theorem congrMulR {Γ : List Form} (c : Term) {a b : Term} (h : Prov Γ (.eq a b)) :
    Prov Γ (.eq (.mul c a) (.mul c b)) :=
  lift1 (mul_cong_right_imp c a b) h

theorem congrMul {Γ : List Form} {a b c d : Term}
    (hab : Prov Γ (.eq a b)) (hcd : Prov Γ (.eq c d)) :
    Prov Γ (.eq (.mul a c) (.mul b d)) :=
  eqTrans (congrMulL c hab) (congrMulR b hcd)

theorem ltRwL {Γ : List Form} {a a' : Term} (b : Term)
    (heq : Prov Γ (.eq a a')) (hlt : Prov Γ (.lt a b)) : Prov Γ (.lt a' b) :=
  lift2 (lt_tr_left_assumption a a' b) heq hlt

theorem ltRwR {Γ : List Form} (a : Term) {b b' : Term}
    (heq : Prov Γ (.eq b b')) (hlt : Prov Γ (.lt a b)) : Prov Γ (.lt a b') :=
  lift2 (lt_tr_right_assumption a b b') heq hlt

theorem leRwL {Γ : List Form} {a a' : Term} (b : Term)
    (heq : Prov Γ (.eq a a')) (hle : Prov Γ (.le a b)) : Prov Γ (.le a' b) :=
  ltRwL (.succ b) heq hle

theorem leRwR {Γ : List Form} (a : Term) {b b' : Term}
    (heq : Prov Γ (.eq b b')) (hle : Prov Γ (.le a b)) : Prov Γ (.le a b') :=
  ltRwR a (congrSucc heq) hle

theorem succNeZero {Γ : List Form} (t : Term) : Prov Γ (.neg (.eq (.succ t) .zero)) :=
  ofDerives (Derives.pa1 t)

theorem succInj {Γ : List Form} {a b : Term} (h : Prov Γ (.eq (.succ a) (.succ b))) :
    Prov Γ (.eq a b) :=
  lift1 (Derives.pa2 a b) h

theorem addZero {Γ : List Form} (t : Term) : Prov Γ (.eq (.add t .zero) t) :=
  ofDerives (Derives.pa3 t)

theorem addSucc {Γ : List Form} (t u : Term) : Prov Γ (.eq (.add t (.succ u)) (.succ (.add t u))) :=
  ofDerives (Derives.pa4 t u)

theorem mulZero {Γ : List Form} (t : Term) : Prov Γ (.eq (.mul t .zero) .zero) :=
  ofDerives (Derives.pa5 t)

theorem mulSucc {Γ : List Form} (t u : Term) : Prov Γ (.eq (.mul t (.succ u)) (.add (.mul t u) t)) :=
  ofDerives (Derives.pa6 t u)

theorem zeroAdd {Γ : List Form} (t : Term) : Prov Γ (.eq (.add .zero t) t) :=
  ofDerives (zero_add t)

theorem succAdd {Γ : List Form} (t u : Term) : Prov Γ (.eq (.add (.succ t) u) (.succ (.add t u))) :=
  ofDerives (succ_add t u)

theorem addComm {Γ : List Form} (t u : Term) : Prov Γ (.eq (.add t u) (.add u t)) :=
  ofDerives (add_comm_derived t u)

theorem addAssoc {Γ : List Form} (a b c : Term) :
    Prov Γ (.eq (.add (.add a b) c) (.add a (.add b c))) :=
  ofDerives (add_assoc_explicit a b c)

theorem addCancelR {Γ : List Form} {a b c : Term} (h : Prov Γ (.eq (.add a c) (.add b c))) :
    Prov Γ (.eq a b) :=
  lift1 (add_cancel_right a b c) h

theorem addCancelL {Γ : List Form} {a b c : Term} (h : Prov Γ (.eq (.add c a) (.add c b))) :
    Prov Γ (.eq a b) :=
  lift1 (add_cancel_left a b c) h

theorem zeroMul {Γ : List Form} (t : Term) : Prov Γ (.eq (.mul .zero t) .zero) :=
  ofDerives (zero_mul t)

theorem succMul {Γ : List Form} (t u : Term) : Prov Γ (.eq (.mul (.succ t) u) (.add (.mul t u) u)) :=
  ofDerives (succ_mul_left t u)

theorem mulComm {Γ : List Form} (t u : Term) : Prov Γ (.eq (.mul t u) (.mul u t)) :=
  ofDerives (mul_comm_explicit t u)

theorem mulAssoc {Γ : List Form} (a b c : Term) :
    Prov Γ (.eq (.mul (.mul a b) c) (.mul a (.mul b c))) :=
  ofDerives (mul_assoc_explicit a b c)

theorem mulAddL {Γ : List Form} (m a b : Term) :
    Prov Γ (.eq (.mul m (.add a b)) (.add (.mul m a) (.mul m b))) :=
  ofDerives (mul_add_second m a b)

theorem mulAddR {Γ : List Form} (a b m : Term) :
    Prov Γ (.eq (.mul (.add a b) m) (.add (.mul a m) (.mul b m))) :=
  ofDerives (add_mul_first a b m)

theorem ltZeroCtx {Γ : List Form} (t : Term) : Prov Γ (.neg (.lt t .zero)) :=
  ofDerives (Derives.ltZero t)

theorem ltSuccIff {Γ : List Form} (t u : Term) :
    Prov Γ (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) :=
  ofDerives (Derives.ltSucc t u)

theorem ltSuccE {Γ : List Form} {t u : Term} {q : Form}
    (h : Prov Γ (.lt t (.succ u)))
    (hlt : Prov (.lt t u :: Γ) q) (heq : Prov (.eq t u :: Γ) q) : Prov Γ q :=
  orE (iffEL (ltSuccIff t u) h) hlt heq

theorem leOfLt {Γ : List Form} {a b : Term} (h : Prov Γ (.lt a b)) : Prov Γ (.le a b) :=
  iffER (ltSuccIff a b) (orIL h)

theorem leOfEq {Γ : List Form} {a b : Term} (h : Prov Γ (.eq a b)) : Prov Γ (.le a b) :=
  iffER (ltSuccIff a b) (orIR h)

theorem leRefl {Γ : List Form} (a : Term) : Prov Γ (.le a a) := leOfEq (eqRefl a)

theorem ltSuccSelf {Γ : List Form} (a : Term) : Prov Γ (.lt a (.succ a)) :=
  ofDerives (lt_succ_self a)

theorem ltIrrefl {Γ : List Form} (a : Term) : Prov Γ (.neg (.lt a a)) :=
  ofDerives (lt_irreflexive a)

theorem ltTransCtx {Γ : List Form} {a b c : Term}
    (hab : Prov Γ (.lt a b)) (hbc : Prov Γ (.lt b c)) : Prov Γ (.lt a c) :=
  lift2 (ltTrans a b c) hab hbc

theorem leTransCtx {Γ : List Form} {a b c : Term}
    (hab : Prov Γ (.le a b)) (hbc : Prov Γ (.le b c)) : Prov Γ (.le a c) :=
  lift2 (leTrans a b c) hab hbc

theorem leLtTransCtx {Γ : List Form} {a b c : Term}
    (hab : Prov Γ (.le a b)) (hbc : Prov Γ (.lt b c)) : Prov Γ (.lt a c) :=
  lift2 (le_lt_trans a b c) hab hbc

theorem ltLeTransCtx {Γ : List Form} {a b c : Term}
    (hab : Prov Γ (.lt a b)) (hbc : Prov Γ (.le b c)) : Prov Γ (.lt a c) :=
  lift2 (lt_le_trans a b c) hab hbc

theorem ltAsym {Γ : List Form} {a b : Term} (h : Prov Γ (.lt a b)) : Prov Γ (.neg (.lt b a)) :=
  negI (negE (ltIrrefl a) (ltTransCtx (weakHead h) assumeHead))

theorem leAntisym {Γ : List Form} {a b : Term}
    (hab : Prov Γ (.le a b)) (hba : Prov Γ (.le b a)) : Prov Γ (.eq a b) :=
  ltSuccE hab
    (botE (negE (ltIrrefl a) (ltLeTransCtx assumeHead (weakHead hba))))
    assumeHead

theorem succLtSucc {Γ : List Form} {a b : Term} (h : Prov Γ (.lt a b)) :
    Prov Γ (.lt (.succ a) (.succ b)) :=
  lift1 (strictS a b) h

theorem succLtCancel {Γ : List Form} {a b : Term} (h : Prov Γ (.lt (.succ a) (.succ b))) :
    Prov Γ (.lt a b) :=
  lift1 (succ_lt_cancel a b) h

theorem succLeOfLt {Γ : List Form} {a b : Term} (h : Prov Γ (.lt a b)) :
    Prov Γ (.le (.succ a) b) :=
  succLtSucc h

theorem ltOfSuccLe {Γ : List Form} {a b : Term} (h : Prov Γ (.le (.succ a) b)) :
    Prov Γ (.lt a b) :=
  succLtCancel h

theorem zeroLtSucc {Γ : List Form} (a : Term) : Prov Γ (.lt .zero (.succ a)) :=
  ofDerives (zero_lt_succ a)

theorem zeroLe {Γ : List Form} (a : Term) : Prov Γ (.le .zero a) := zeroLtSucc a

theorem triCases {Γ : List Form} (a b : Term) {q : Form}
    (hlt : Prov (.lt a b :: Γ) q) (heq : Prov (.eq a b :: Γ) q) (hgt : Prov (.lt b a :: Γ) q) :
    Prov Γ q :=
  orE (ofDerives (tri_total a b)) hlt (orE assumeHead (weakSub (by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) heq) (weakSub (by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hgt))

theorem leOrGt {Γ : List Form} (a b : Term) {q : Form}
    (hle : Prov (.le a b :: Γ) q) (hgt : Prov (.lt b a :: Γ) q) : Prov Γ q :=
  triCases a b
    (cut (leOfLt assumeHead) (weakSub (by
      intro f hf; rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hle))
    (cut (leOfEq assumeHead) (weakSub (by
      intro f hf; rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hle))
    hgt

theorem leftLeAdd {Γ : List Form} (a b : Term) : Prov Γ (.le a (.add a b)) :=
  ofDerives (left_le_add a b)

theorem rightLeAdd {Γ : List Form} (a b : Term) : Prov Γ (.le b (.add a b)) :=
  ofDerives (right_le_add a b)

theorem addLeAddL {Γ : List Form} (c : Term) {a b : Term} (h : Prov Γ (.le a b)) :
    Prov Γ (.le (.add c a) (.add c b)) :=
  lift1 (shift_le a b c) h

theorem addLeAddR {Γ : List Form} {a b : Term} (c : Term) (h : Prov Γ (.le a b)) :
    Prov Γ (.le (.add a c) (.add b c)) :=
  leRwL (.add b c) (addComm c a) (leRwR (.add c a) (addComm c b) (addLeAddL c h))

theorem mulLeMulL {Γ : List Form} (c : Term) {a b : Term} (h : Prov Γ (.le a b)) :
    Prov Γ (.le (.mul c a) (.mul c b)) :=
  lift1 (scaled_le a b c) h

theorem mulLeMulR {Γ : List Form} {a b : Term} (c : Term) (h : Prov Γ (.le a b)) :
    Prov Γ (.le (.mul a c) (.mul b c)) :=
  leRwL (.mul b c) (mulComm c a) (leRwR (.mul c a) (mulComm c b) (mulLeMulL c h))

theorem subExists {Γ : List Form} (d : Nat) {a b : Term}
    (ha : d ∉ a.vars) (hb : d ∉ b.vars) (h : Prov Γ (.le a b)) :
    Prov Γ (.ex d (.eq (.add a (.var d)) b)) :=
  lift1 (add_difference d a b ha hb) h

theorem numLt {Γ : List Form} {m n : Nat} (h : m < n) : Prov Γ (.lt (.num m) (.num n)) :=
  ofDerives (num_lt h)

theorem numLe {Γ : List Form} {m n : Nat} (h : m ≤ n) : Prov Γ (.le (.num m) (.num n)) :=
  numLt (Nat.lt_succ_of_le h)

theorem numNeq {Γ : List Form} {m n : Nat} (h : m ≠ n) : Prov Γ (.neg (.eq (.num m) (.num n))) := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact negI (negE (ltIrrefl (.num n)) (ltRwL (.num n) assumeHead (numLt hlt)))
  · exact negI (negE (ltIrrefl (.num n)) (ltRwR (.num n) assumeHead (numLt hgt)))

theorem closedEq {Γ : List Form} {t u : Term} (ht : t.vars = []) (hu : u.vars = [])
    (he : t.eval env0 = u.eval env0) : Prov Γ (.eq t u) :=
  ofDerives (derives_closed_eq ht hu he)

theorem closedLt {Γ : List Form} {t u : Term} (ht : t.vars = []) (hu : u.vars = [])
    (he : t.eval env0 < u.eval env0) : Prov Γ (.lt t u) :=
  ofDerives (derives_closed_lt ht hu he)

/-! ## 6. Induction, Strong Induction, `0`/`S y` Case Split, and Least-Number Principle -/

theorem indOn {Γ : List Form} (x : Nat) (p : Form)
    (hΓ : FreshInCtx x Γ)
    (hbase : Prov Γ (p.subst x .zero))
    (hstep : Prov (p :: Γ) (p.subst x (.succ (.var x)))) :
    Prov Γ (.all x p) := by
  have hax := ofDerives (Γ := Γ) (Derives.ind x p (safe_zero x p) (safe_succ_self x p))
  exact impE (impE hax hbase) (allI x hΓ (impI hstep))

theorem indOnTerm {Γ : List Form} (x : Nat) (t : Term) (p : Form)
    (hΓ : FreshInCtx x Γ) (ht : SafeSubst x t p)
    (hbase : Prov Γ (p.subst x .zero))
    (hstep : Prov (p :: Γ) (p.subst x (.succ (.var x)))) :
    Prov Γ (p.subst x t) :=
  allE x t p ht (indOn x p hΓ hbase hstep)

/-- Case analysis on any term `t` inside PA: either `t = 0` or `∃ y, t = S y`. -/
theorem casesNat {Γ : List Form} (y : Nat) (t : Term) {q : Form}
    (hyt : y ∉ t.vars) (hyΓ : FreshInCtx y Γ) (hyq : y ∉ q.freeVars)
    (hzero : Prov (.eq t .zero :: Γ) q)
    (hsucc : Prov (.eq t (.succ (.var y)) :: Γ) q) : Prov Γ q := by
  let x := freshVar (y :: t.vars)
  have hxf : x ∉ y :: t.vars := freshVar_not_mem _
  have hxy : x ≠ y := fun h => hxf (h ▸ List.mem_cons_self)
  have hxt : x ∉ t.vars := fun h => hxf (List.mem_cons_of_mem _ h)
  let P : Form := .or (.eq (.var x) .zero) (.ex y (.eq (.var x) (.succ (.var y))))
  have hPsub : ∀ s : Term, y ∉ s.vars → P.subst x s = .or (.eq s .zero) (.ex y (.eq s (.succ (.var y)))) := by
    intro s hs
    simp [P, Form.or, Form.ex, Form.subst, Term.subst, Ne.symm hxy]
  have hdisj : Derives (.all x P) := by
    refine indOn x P (freshInCtx_nil x) ?_ ?_
    · rw [hPsub .zero (by simp [Term.vars])]
      exact orIL (eqRefl .zero)
    · rw [hPsub (.succ (.var x)) (by simp [Term.vars, Ne.symm hxy])]
      apply orIR
      have hsub : (Form.eq (.succ (.var x)) (.succ (.var y))).subst y (.var x) =
          .eq (.succ (.var x)) (.succ (.var x)) := by
        simp [Form.subst, Term.subst, hxy]
      exact exI_eq y (.var x) _ _ trivial hsub (eqRefl (.succ (.var x)))
  have hAtT : Prov Γ (.or (.eq t .zero) (.ex y (.eq t (.succ (.var y))))) := by
    have hs : SafeSubst x t P := ⟨trivial, Or.inr ⟨hyt, trivial⟩⟩
    have h1 := allE x t P hs (ofDerives (Γ := Γ) hdisj)
    rwa [hPsub t hyt] at h1
  exact orE hAtT hzero (exE y (freshInCtx_cons (by simp [Form.ex, Form.freeVars, hyt]) hyΓ) hyq assumeHead
    (weakSub (by
      intro f hf; rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hsucc))

theorem posOfNeZero {Γ : List Form} {t : Term} (h : Prov Γ (.neg (.eq t .zero))) :
    Prov Γ (.lt .zero t) :=
  triCases .zero t
    assumeHead
    (botE (negE (weakHead h) (eqSymm assumeHead)))
    (botE (negE (ltZeroCtx t) assumeHead))

theorem neZeroOfPos {Γ : List Form} {t : Term} (h : Prov Γ (.lt .zero t)) :
    Prov Γ (.neg (.eq t .zero)) :=
  negI (negE (ltZeroCtx .zero) (ltRwR .zero assumeHead (weakHead h)))

/-- Strong (course-of-values) induction on `x` inside any context `Γ`.
    Only requires `x ≠ y`, `SafeSubst x (.var y) p`, and freshness of `x, y` in `Γ`. -/
theorem strongIndOn {Γ : List Form} (x y : Nat) (p : Form)
    (hxy : x ≠ y)
    (hxΓ : FreshInCtx x Γ) (hyΓ : FreshInCtx y Γ)
    (hsafe : SafeSubst x (.var y) p)
    (hstep : Prov (.bAll y (.var x) (p.subst x (.var y)) :: Γ) p) :
    Prov Γ (.all x p) := by
  let py : Form := p.subst x (.var y)
  let I : Form := .bAll y (.var x) py
  have hxpy : x ∉ py.freeVars := subst_removes_bound x p (.var y) (by simp [Term.vars, hxy])
  have hIsub : ∀ t : Term, y ∉ t.vars → I.subst x t = .bAll y t py := by
    intro t _
    simp [I, Form.bAll, Form.subst, Term.subst, Ne.symm hxy, form_subst_of_not_free py x t hxpy]
  have hallI : Prov Γ (.all x I) := by
    refine indOn x I hxΓ ?_ ?_
    · rw [hIsub .zero (by simp [Term.vars])]
      exact bAllI y .zero hyΓ (botE (negE (ltZeroCtx (.var y)) assumeHead))
    · rw [hIsub (.succ (.var x)) (by simp [Term.vars, Ne.symm hxy])]
      refine bAllI y (.succ (.var x)) (freshInCtx_cons (by simp [I, Form.bAll, Form.freeVars]) hyΓ) ?_
      refine ltSuccE assumeHead ?_ ?_
      · exact bAllE_self y (.var x) py (weakHead (weakHead assumeHead)) assumeHead
      · have hp : Prov (.eq (.var y) (.var x) :: .lt (.var y) (.succ (.var x)) :: I :: Γ) p :=
          weakSub (by
            intro f hf; rcases List.mem_cons.mp hf with rfl | hm
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hstep
        have heq : Prov (.eq (.var y) (.var x) :: .lt (.var y) (.succ (.var x)) :: I :: Γ)
            (.eq (.var x) (.var y)) := eqSymm assumeHead
        exact eqSubstCtx x (.var x) (.var y) p (safe_self x p) hsafe heq
          (by simpa [form_subst_var_self] using hp)
  refine allI x hxΓ ?_
  have hIx : Prov Γ I := allE_self x I hallI
  exact cut hIx hstep

theorem strongIndOnTerm {Γ : List Form} (x y : Nat) (t : Term) (p : Form)
    (hxy : x ≠ y)
    (hxΓ : FreshInCtx x Γ) (hyΓ : FreshInCtx y Γ)
    (hsafeY : SafeSubst x (.var y) p) (hsafeT : SafeSubst x t p)
    (hstep : Prov (.bAll y (.var x) (p.subst x (.var y)) :: Γ) p) :
    Prov Γ (p.subst x t) :=
  allE x t p hsafeT (strongIndOn x y p hxy hxΓ hyΓ hsafeY hstep)

/-- Least-number principle in context `Γ`: from `∃ x, p`, obtain `∃ x, p ∧ ∀ y < x, ¬ p[y/x]`. -/
theorem leastNum {Γ : List Form} (x y : Nat) (p : Form)
    (hxy : x ≠ y) (hyp : y ∉ p.freeVars)
    (hxΓ : FreshInCtx x Γ) (hyΓ : FreshInCtx y Γ)
    (hsafe : SafeSubst x (.var y) p)
    (hex : Prov Γ (.ex x p)) :
    Prov Γ (.ex x (.and p (.bAll y (.var x) (.neg (p.subst x (.var y)))))) := by
  let R := Form.ex x (.and p (.bAll y (.var x) (.neg (p.subst x (.var y)))))
  have hxR : x ∉ R.freeVars := not_mem_freeVars_ex_self x _
  have hyR : y ∉ R.freeVars := by
    apply not_mem_freeVars_ex (Or.inr ?_)
    exact not_mem_freeVars_and hyp (not_mem_freeVars_bAll (Or.inl rfl))
  apply byContra
  have hallNeg : Prov (.neg R :: Γ) (.all x (.neg p)) := by
    refine strongIndOn x y (.neg p) hxy (freshInCtx_cons hxR hxΓ) (freshInCtx_cons hyR hyΓ) hsafe ?_
    refine negI ?_
    have hR : Prov (p :: .bAll y (.var x) (.neg (p.subst x (.var y))) :: .neg R :: Γ) R :=
      exI_self x _ (andI assumeHead (weakHead assumeHead))
    exact negE (weakHead (weakHead assumeHead)) hR
  exact negE (weakHead hex) hallNeg

#print axioms strongIndOn
#print axioms leastNum
#print axioms casesNat
#print axioms bAllE
#print axioms bExE

end PAKit.ND
