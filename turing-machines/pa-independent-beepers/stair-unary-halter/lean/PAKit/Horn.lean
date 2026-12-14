import PAKit.Code

/-!
# Generic Stratified Horn Fixed-Point Framework in `BeeperPA.Spec.PA`

Provides a single reusable Gödel-β ledger construction for arbitrary stratified positive
Horn definitions (`IsRawE0`, `CmpO`, `IsCNF`, `AddO`, `FundO`, `McLeO`, `EvalT`, `Valid`,
`Step`, etc.) with automatic:
- `horn_intro` (soundness of all Horn rules at once)
- `horn_elim` (inversion of a Horn derivation)
- `horn_ind` (strong structural induction on Horn derivations)
- `hornDerivable_congr` (congruence on target code)
- `hornDerivable_subst`, `hornDerivable_freeVars`, `hornDerivable_boundIn` (zero-capture
  composability to arbitrary stratified depth).

## Variable-Band Discipline
- `0 .. 799`: user variables (`TermBelow 800 t`).
- `800 .. 898`: local `HornBody.ex` binders (never free outside).
- `899` (`hornV`): target variable of a `HornBody`.
- `900 .. 905`: fixed internal ledger binders (`hornB, hornC, hornLen, hornI, hornJ, hornQ`).
- `906+`: scratch variables inside `Horn` proofs (completely disjoint from `[800, 906)`).
-/
namespace PAKit.Horn

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code

set_option autoImplicit false

/-! ## 1. Variable-Band Predicates & Capture-Free Substitution -/

/-- Every variable in `t` is `< N`. -/
def TermBelow (N : Nat) (t : Term) : Prop := ∀ x ∈ t.vars, x < N

/-- Every variable in `t` lies outside `[lo, hi)`. -/
def TermOutside (lo hi : Nat) (t : Term) : Prop := ∀ x ∈ t.vars, x < lo ∨ hi ≤ x

/-- All bound variables occurring in `f`. -/
def boundVars : Form → List Nat
  | .eq _ _ => []
  | .lt _ _ => []
  | .imp a b => boundVars a ++ boundVars b
  | .neg a => boundVars a
  | .all x a => x :: boundVars a

/-- Every bound variable in `f` lies in `[lo, hi)`. -/
def AllBoundIn (lo hi : Nat) (f : Form) : Prop := ∀ y ∈ boundVars f, lo ≤ y ∧ y < hi

theorem termBelow_zero (N : Nat) : TermBelow N .zero := fun _ h => nomatch h
theorem termBelow_var {N x : Nat} (h : x < N) : TermBelow N (.var x) := by
  intro y hy; simp [Term.vars] at hy; subst hy; exact h
theorem termBelow_succ {N : Nat} {t : Term} (h : TermBelow N t) : TermBelow N (.succ t) := h
theorem termBelow_add {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    TermBelow N (.add a b) := by
  intro x hx; simp [Term.vars] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem termBelow_mul {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    TermBelow N (.mul a b) := by
  intro x hx; simp [Term.vars] at hx; rcases hx with h | h; exact ha x h; exact hb x h
theorem termBelow_num (N n : Nat) : TermBelow N (Term.num n) := by
  induction n with
  | zero => exact termBelow_zero N
  | succ k ih => exact termBelow_succ ih
theorem termBelow_pairT {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    TermBelow N (pairT a b) := by
  intro x hx; rcases (pairT_vars a b x).mp hx with h | h; exact ha x h; exact hb x h
theorem termBelow_consT {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    TermBelow N (consT a b) :=
  termBelow_pairT (termBelow_succ ha) (termBelow_succ hb)
theorem termBelow_tagT {N : Nat} (k : Nat) {a : Term} (ha : TermBelow N a) :
    TermBelow N (tagT k a) :=
  termBelow_pairT (termBelow_num N k) ha
theorem termBelow_mono {M N : Nat} {t : Term} (h : M ≤ N) (ht : TermBelow M t) : TermBelow N t :=
  fun x hx => Nat.lt_of_lt_of_le (ht x hx) h
theorem termBelow_not_mem {N x : Nat} {t : Term} (ht : TermBelow N t) (hx : N ≤ x) : x ∉ t.vars :=
  fun hm => Nat.not_lt_of_ge hx (ht x hm)

theorem termOutside_of_below {lo hi : Nat} {t : Term} (ht : TermBelow lo t) : TermOutside lo hi t :=
  fun x hx => Or.inl (ht x hx)
theorem termOutside_zero (lo hi : Nat) : TermOutside lo hi .zero := fun _ h => nomatch h
theorem termOutside_var_ge {lo hi x : Nat} (hx : hi ≤ x) : TermOutside lo hi (.var x) := by
  intro y hy; simp [Term.vars] at hy; subst hy; exact Or.inr hx
theorem termOutside_var_lt {lo hi x : Nat} (hx : x < lo) : TermOutside lo hi (.var x) := by
  intro y hy; simp [Term.vars] at hy; subst hy; exact Or.inl hx
theorem termOutside_succ {lo hi : Nat} {t : Term} (h : TermOutside lo hi t) : TermOutside lo hi (.succ t) := h
theorem termOutside_add {lo hi : Nat} {a b : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) : TermOutside lo hi (.add a b) := by
  intro x hx; simp [Term.vars] at hx; rcases hx with h | h; exact ha x h; exact hb x h

theorem allBoundIn_eq (lo hi : Nat) (a b : Term) : AllBoundIn lo hi (.eq a b) := fun _ h => nomatch h
theorem allBoundIn_lt (lo hi : Nat) (a b : Term) : AllBoundIn lo hi (.lt a b) := fun _ h => nomatch h
theorem allBoundIn_neg {lo hi : Nat} {a : Form} (h : AllBoundIn lo hi a) : AllBoundIn lo hi (.neg a) := h
theorem allBoundIn_imp {lo hi : Nat} {a b : Form}
    (ha : AllBoundIn lo hi a) (hb : AllBoundIn lo hi b) : AllBoundIn lo hi (.imp a b) := by
  intro y hy; simp only [boundVars, List.mem_append] at hy
  rcases hy with h | h; exact ha y h; exact hb y h
theorem allBoundIn_and {lo hi : Nat} {a b : Form}
    (ha : AllBoundIn lo hi a) (hb : AllBoundIn lo hi b) : AllBoundIn lo hi (.and a b) :=
  allBoundIn_neg (allBoundIn_imp ha (allBoundIn_neg hb))
theorem allBoundIn_or {lo hi : Nat} {a b : Form}
    (ha : AllBoundIn lo hi a) (hb : AllBoundIn lo hi b) : AllBoundIn lo hi (.or a b) :=
  allBoundIn_imp (allBoundIn_neg ha) hb
theorem allBoundIn_all {lo hi x : Nat} {a : Form}
    (h1 : lo ≤ x) (h2 : x < hi) (ha : AllBoundIn lo hi a) : AllBoundIn lo hi (.all x a) := by
  intro y hy; simp only [boundVars, List.mem_cons] at hy
  rcases hy with rfl | h; exact ⟨h1, h2⟩; exact ha y h
theorem allBoundIn_ex {lo hi x : Nat} {a : Form}
    (h1 : lo ≤ x) (h2 : x < hi) (ha : AllBoundIn lo hi a) : AllBoundIn lo hi (.ex x a) :=
  allBoundIn_neg (allBoundIn_all h1 h2 (allBoundIn_neg ha))
theorem allBoundIn_bAll {lo hi x : Nat} {u : Term} {a : Form}
    (h1 : lo ≤ x) (h2 : x < hi) (ha : AllBoundIn lo hi a) : AllBoundIn lo hi (.bAll x u a) :=
  allBoundIn_all h1 h2 (allBoundIn_imp (allBoundIn_lt _ _ _ _) ha)
theorem allBoundIn_bEx {lo hi x : Nat} {u : Term} {a : Form}
    (h1 : lo ≤ x) (h2 : x < hi) (ha : AllBoundIn lo hi a) : AllBoundIn lo hi (.bEx x u a) :=
  allBoundIn_ex h1 h2 (allBoundIn_and (allBoundIn_lt _ _ _ _) ha)
theorem allBoundIn_betaAt {lo hi q : Nat} {b c i v : Term}
    (h1 : lo ≤ q) (h2 : q < hi) : AllBoundIn lo hi (betaAt q b c i v) := by
  change AllBoundIn lo hi (.and (.lt v _) (.bEx q _ (.eq b _)))
  exact allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_bEx h1 h2 (allBoundIn_eq _ _ _ _))

theorem betaAt_freeVars {q : Nat} {b c i v : Term} {z : Nat}
    (hz : z ∈ (betaAt q b c i v).freeVars) :
    z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ i.vars ∨ z ∈ v.vars := by
  by_cases hb : z ∈ b.vars
  · exact Or.inl hb
  · by_cases hc : z ∈ c.vars
    · exact Or.inr (Or.inl hc)
    · by_cases hi : z ∈ i.vars
      · exact Or.inr (Or.inr (Or.inl hi))
      · by_cases hv : z ∈ v.vars
        · exact Or.inr (Or.inr (Or.inr hv))
        · exact False.elim (betaAt_not_free hb hc hi hv hz)
theorem allBoundIn_mono {lo1 hi1 lo2 hi2 : Nat} {f : Form}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) (hf : AllBoundIn lo1 hi1 f) : AllBoundIn lo2 hi2 f :=
  fun y hy => ⟨Nat.le_trans hlo (hf y hy).1, Nat.lt_of_lt_of_le (hf y hy).2 hhi⟩

theorem safe_of_not_bound {x : Nat} {t : Term} {f : Form}
    (h : ∀ y ∈ boundVars f, y ∉ t.vars) : SafeSubst x t f := by
  induction f with
  | eq _ _ | lt _ _ => trivial
  | imp a b iha ihb =>
    exact ⟨iha (fun y hy => h y (List.mem_append_left _ hy)),
           ihb (fun y hy => h y (List.mem_append_right _ hy))⟩
  | neg a ih => exact ih h
  | all y a ih =>
    exact Or.inr ⟨h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

theorem safe_of_boundIn_outside {lo hi x : Nat} {t : Term} {f : Form}
    (hf : AllBoundIn lo hi f) (ht : TermOutside lo hi t) : SafeSubst x t f :=
  safe_of_not_bound fun y hy hm => by
    have ⟨h1, h2⟩ := hf y hy
    rcases ht y hm with h3 | h3 <;> omega

theorem safe_of_boundIn_below {lo hi x : Nat} {t : Term} {f : Form}
    (hf : AllBoundIn lo hi f) (ht : TermBelow lo t) : SafeSubst x t f :=
  safe_of_boundIn_outside hf (termOutside_of_below ht)

theorem form_subst_of_not_free (f : Form) (x : Nat) (t : Term) (h : x ∉ f.freeVars) :
    f.subst x t = f := by
  induction f with
  | eq a b =>
    simp only [Form.freeVars, List.mem_append, not_or] at h
    simp [Form.subst, term_subst_of_not_free a x t h.1, term_subst_of_not_free b x t h.2]
  | lt a b =>
    simp only [Form.freeVars, List.mem_append, not_or] at h
    simp [Form.subst, term_subst_of_not_free a x t h.1, term_subst_of_not_free b x t h.2]
  | imp a b iha ihb =>
    simp only [Form.freeVars, List.mem_append, not_or] at h
    simp [Form.subst, iha h.1, ihb h.2]
  | neg a ih =>
    simp only [Form.freeVars] at h
    simp [Form.subst, ih h]
  | all y a ih =>
    simp only [Form.subst]
    by_cases hxy : y = x
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      have ha : x ∉ a.freeVars := fun hm => h (by
        simp [Form.freeVars, List.mem_filter, hm, Ne.symm hxy])
      simp [ih ha]

theorem boundVars_subst (f : Form) (x : Nat) (t : Term) :
    boundVars (f.subst x t) = boundVars f := by
  induction f with
  | eq _ _ | lt _ _ => rfl
  | imp a b iha ihb => simp [Form.subst, boundVars, iha, ihb]
  | neg a ih => simp [Form.subst, boundVars, ih]
  | all y a ih =>
    simp only [Form.subst, boundVars]
    split
    · rfl
    · simp [boundVars, ih]

theorem term_subst_comp_not_mem (s : Term) (x y : Nat) (t : Term) (hy : y ∉ s.vars) :
    (s.subst x (.var y)).subst y t = s.subst x t := by
  induction s with
  | zero => rfl
  | var z =>
    simp only [Term.vars, List.mem_singleton] at hy
    simp only [Term.subst]
    by_cases hzx : z = x
    · subst hzx; simp [Term.subst]
    · simp [Term.subst, hzx, Ne.symm hy]
  | succ a ih => simp [Term.subst, ih hy]
  | add a b iha ihb =>
    simp only [Term.vars, List.mem_append, not_or] at hy
    simp [Term.subst, iha hy.1, ihb hy.2]
  | mul a b iha ihb =>
    simp only [Term.vars, List.mem_append, not_or] at hy
    simp [Term.subst, iha hy.1, ihb hy.2]

theorem form_subst_comp_not_mem (f : Form) (x y : Nat) (t : Term)
    (hyFree : y ∉ f.freeVars) (hyBound : y ∉ boundVars f) :
    (f.subst x (.var y)).subst y t = f.subst x t := by
  induction f with
  | eq a b =>
    simp only [Form.freeVars, List.mem_append, not_or] at hyFree
    simp [Form.subst, term_subst_comp_not_mem a x y t hyFree.1, term_subst_comp_not_mem b x y t hyFree.2]
  | lt a b =>
    simp only [Form.freeVars, List.mem_append, not_or] at hyFree
    simp [Form.subst, term_subst_comp_not_mem a x y t hyFree.1, term_subst_comp_not_mem b x y t hyFree.2]
  | imp a b iha ihb =>
    simp only [Form.freeVars, List.mem_append, not_or] at hyFree
    simp only [boundVars, List.mem_append, not_or] at hyBound
    simp [Form.subst, iha hyFree.1 hyBound.1, ihb hyFree.2 hyBound.2]
  | neg a ih =>
    simp [Form.subst, ih hyFree hyBound]
  | all z a ih =>
    simp only [boundVars, List.mem_cons, not_or] at hyBound
    have hzy : z ≠ y := Ne.symm hyBound.1
    have hya : y ∉ a.freeVars := fun hm => hyFree (by
      simp [Form.freeVars, List.mem_filter, hm, hyBound.1])
    simp only [Form.subst]
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte, Form.subst, show x ≠ y from hzx ▸ hzy]
      rw [form_subst_of_not_free a y t hya]
    · simp only [hzx, ↓reduceIte, Form.subst, hzy, ih hya hyBound.2]

theorem form_subst_self (f : Form) (x : Nat) : f.subst x (.var x) = f := by
  have ht : ∀ s : Term, s.subst x (.var x) = s := by
    intro s
    induction s with
    | zero => rfl
    | var z => simp only [Term.subst]; split <;> simp_all
    | succ a ih => simp [Term.subst, ih]
    | add a b iha ihb => simp [Term.subst, iha, ihb]
    | mul a b iha ihb => simp [Term.subst, iha, ihb]
  induction f with
  | eq a b => simp [Form.subst, ht]
  | lt a b => simp [Form.subst, ht]
  | imp a b iha ihb => simp [Form.subst, iha, ihb]
  | neg a ih => simp [Form.subst, ih]
  | all y a ih => simp only [Form.subst]; split <;> simp [ih]

theorem exE3 {Γ : List Form} (x y z : Nat) {p q : Form}
    (hxΓ : FreshInCtx x Γ) (hyΓ : FreshInCtx y Γ) (hzΓ : FreshInCtx z Γ)
    (hxq : x ∉ q.freeVars) (hyq : y ∉ q.freeVars) (hzq : z ∉ q.freeVars)
    (hex : Prov Γ (.ex x (.ex y (.ex z p))))
    (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE x hxΓ hxq hex
    (exE2 y z
      (freshInCtx_cons (not_mem_freeVars_ex_self y _) hyΓ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self z _))) hzΓ)
      hyq hzq assumeHead
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

/-! ## 2. Reserved Horn Variable IDs, `HornBody`, `hornLedger`, `hornDerivable` -/

macro "hornV" : term => `((899 : Nat))
macro "hornB" : term => `((900 : Nat))
macro "hornC" : term => `((901 : Nat))
macro "hornLen" : term => `((902 : Nat))
macro "hornI" : term => `((903 : Nat))
macro "hornJ" : term => `((904 : Nat))
macro "hornQ" : term => `((905 : Nat))

/-- Positive Horn clause body AST over the single target variable `hornV = 899`
    and local existential binders in `800 .. 898`. -/
inductive HornBody where
  | pure (f : Form)
  | req (t : Term)
  | and (a b : HornBody)
  | or (a b : HornBody)
  | ex (x : Nat) (body : HornBody)

namespace HornBody

/-- Interpret a `HornBody` relative to an already-derived predicate `H : Term → Form`. -/
def eval (H : Term → Form) : HornBody → Form
  | .pure f => f
  | .req t => H t
  | .and a b => .and (eval H a) (eval H b)
  | .or a b => .or (eval H a) (eval H b)
  | .ex x b => .ex x (eval H b)

/-- Syntactic validity of a `HornBody` under distinct local `ex`-bound variables `bound ⊆ [800, 899)`. -/
def Valid (bound : List Nat) : HornBody → Prop
  | .pure f => AllBoundIn 800 906 f ∧ ∀ x ∈ f.freeVars, x = hornV ∨ x ∈ bound
  | .req t => ∀ x ∈ t.vars, x = hornV ∨ x ∈ bound
  | .and a b => Valid bound a ∧ Valid bound b
  | .or a b => Valid bound a ∧ Valid bound b
  | .ex x b => 800 ≤ x ∧ x < hornV ∧ x ∉ bound ∧ Valid (x :: bound) b

/-- Helper: `bound` contains only variables in `[800, hornV)`. -/
def BoundInBand (bound : List Nat) : Prop := ∀ y ∈ bound, 800 ≤ y ∧ y < hornV

theorem boundInBand_nil : BoundInBand [] := fun _ h => nomatch h
theorem boundInBand_cons {x : Nat} {bound : List Nat}
    (h1 : 800 ≤ x) (h2 : x < hornV) (hb : BoundInBand bound) : BoundInBand (x :: bound) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hm
  · exact ⟨h1, h2⟩
  · exact hb y hm

theorem valid_eval_boundIn {H : Term → Form} (hH : ∀ t, AllBoundIn 800 906 (H t)) :
    ∀ {bound : List Nat} {body : HornBody}, Valid bound body → AllBoundIn 800 906 (body.eval H)
  | _, .pure _, hv => hv.1
  | _, .req t, _ => hH t
  | _, .and _ _, hv => allBoundIn_and (valid_eval_boundIn hH hv.1) (valid_eval_boundIn hH hv.2)
  | _, .or _ _, hv => allBoundIn_or (valid_eval_boundIn hH hv.1) (valid_eval_boundIn hH hv.2)
  | _, .ex _ _, hv => allBoundIn_ex hv.1 (by have := hv.2.1; omega) (valid_eval_boundIn hH hv.2.2.2)

theorem valid_eval_freeVars {H : Term → Form} {P : Nat → Prop}
    (hH : ∀ t z, z ∈ (H t).freeVars → z ∈ t.vars ∨ P z) :
    ∀ {bound : List Nat} {body : HornBody}, Valid bound body →
    ∀ z ∈ (body.eval H).freeVars, z = hornV ∨ z ∈ bound ∨ P z
  | _, .pure _, hv, z, hz => by
    rcases hv.2 z hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  | _, .req t, hv, z, hz => by
    rcases hH t z hz with ht | hp
    · rcases hv z ht with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr hp)
  | _, .and a b, hv, z, hz => by
    simp only [eval, Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with ha | hb
    · exact valid_eval_freeVars hH hv.1 z ha
    · exact valid_eval_freeVars hH hv.2 z hb
  | _, .or a b, hv, z, hz => by
    simp only [eval, Form.or, Form.freeVars, List.mem_append] at hz
    rcases hz with ha | hb
    · exact valid_eval_freeVars hH hv.1 z ha
    · exact valid_eval_freeVars hH hv.2 z hb
  | _, .ex x _, hv, z, hz => by
    simp only [eval, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases valid_eval_freeVars hH hv.2.2.2 z hz.1 with h1 | h2 | h3
    · exact Or.inl h1
    · rcases List.mem_cons.mp h2 with rfl | hm
      · exact absurd rfl hz.2
      · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr h3)

/-- Automatic monotonicity of `HornBody.eval` inside `PAKit.ND.Prov`. -/
theorem mono {Γ : List Form} {H1 H2 : Term → Form}
    (hH1_free : ∀ t z, z ∈ (H1 t).freeVars → z ∈ t.vars ∨ z < 800 ∨ 900 ≤ z)
    (hStep : ∀ (Δ : List Form) (t : Term), (∀ f ∈ Γ, f ∈ Δ) →
      (∀ z ∈ t.vars, 800 ≤ z ∧ z < 900) → Prov (H1 t :: Δ) (H2 t)) :
    ∀ {bound : List Nat} {body : HornBody},
      BoundInBand bound → Valid bound body →
      (∀ y, 800 ≤ y → y < hornV → y ∉ bound → FreshInCtx y Γ) →
      Prov (body.eval H1 :: Γ) (body.eval H2) := by
  intro bound body hb hv hCtxBand
  induction body generalizing bound Γ with
  | pure f => exact assumeHead
  | req t =>
    have htBand : ∀ z ∈ t.vars, 800 ≤ z ∧ z < 900 := by
      intro z hz
      rcases hv z hz with rfl | hm
      · omega
      · exact ⟨(hb z hm).1, Nat.lt_trans (hb z hm).2 (by omega)⟩
    exact hStep Γ t (fun _ h => h) htBand
  | and a b iha ihb =>
    refine andI ?_ ?_
    · exact cut (andEL assumeHead) (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        (iha hStep hb hv.1 hCtxBand))
    · exact cut (andER assumeHead) (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        (ihb hStep hb hv.2 hCtxBand))
  | or a b iha ihb =>
    refine orE assumeHead ?_ ?_
    · exact orIL (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        (iha hStep hb hv.1 hCtxBand))
    · exact orIR (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        (ihb hStep hb hv.2 hCtxBand))
  | ex x b ih =>
    have hx_lo := hv.1
    have hx_hi := hv.2.1
    have hx_nb := hv.2.2.1
    have hvb := hv.2.2.2
    have hxΓ : FreshInCtx x Γ := hCtxBand x hx_lo hx_hi hx_nb
    have hxCtx : FreshInCtx x (Form.ex x (b.eval H1) :: Γ) :=
      freshInCtx_cons (not_mem_freeVars_ex_self x _) hxΓ
    have hxGoal : x ∉ (Form.ex x (b.eval H2)).freeVars := not_mem_freeVars_ex_self x _
    refine exE x hxCtx hxGoal assumeHead ?_
    have hStep' : ∀ (Δ : List Form) (t : Term),
        (∀ f ∈ Form.ex x (b.eval H1) :: Γ, f ∈ Δ) → (∀ z ∈ t.vars, 800 ≤ z ∧ z < 900) → Prov (H1 t :: Δ) (H2 t) :=
      fun Δ t hsub ht => hStep Δ t (fun f hf => hsub f (List.mem_cons_of_mem _ hf)) ht
    have hCtxBand' : ∀ y, 800 ≤ y → y < hornV → y ∉ x :: bound →
        FreshInCtx y (Form.ex x (b.eval H1) :: Γ) := by
      intro y hy1 hy2 hynb
      have hyn : y ∉ bound := fun h => hynb (List.mem_cons_of_mem _ h)
      refine freshInCtx_cons ?_ (hCtxBand y hy1 hy2 hyn)
      intro hm
      rcases valid_eval_freeVars hH1_free hv y hm with rfl | hm1 | hm2
      · omega
      · exact hyn hm1
      · omega
    exact exI_self x (b.eval H2) (ih hStep' (boundInBand_cons hx_lo hx_hi hb) hvb hCtxBand')

end HornBody

/-! ## 3. `hasBefore`, `hornLedger`, `hornDerivable` & Substitution Properties -/

/-- `u` appears strictly before index `i` in the β-sequence `(b, c)`. -/
def hasBefore (b c i u : Term) : Form :=
  .bEx hornJ i (betaAt hornQ b c (.var hornJ) u)

/-- Every index `k < len` in `(b, c)` carries a value justified from strictly earlier entries. -/
def hornLedger (b c len : Term) (body : HornBody) : Form :=
  .bAll hornI len (.ex hornV (.and
    (betaAt hornQ b c (.var hornI) (.var hornV))
    (body.eval (hasBefore b c (.var hornI)))))

/-- Least fixed point of `body`: `t` appears as the last entry of a valid `hornLedger`. -/
def hornDerivable (body : HornBody) (t : Term) : Form :=
  .ex hornB (.ex hornC (.ex hornLen (.and
    (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
    (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) t))))

theorem hasBefore_boundIn (b c i u : Term) : AllBoundIn 800 906 (hasBefore b c i u) :=
  allBoundIn_bEx (by omega) (by omega) (allBoundIn_betaAt (by omega) (by omega))

theorem hasBefore_freeVars (b c i u : Term) :
    ∀ z ∈ (hasBefore b c i u).freeVars,
      z ∈ u.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ i.vars := by
  intro z hz
  simp only [hasBefore, Form.bEx, Form.ex, Form.and, Form.freeVars, List.mem_filter,
    List.mem_append, bne_iff_ne, ne_eq] at hz
  rcases hz with ⟨h1 | h2, hne⟩
  · simp only [Term.vars, List.mem_singleton] at h1
    rcases h1 with rfl | hi
    · exact absurd rfl hne
    · exact Or.inr (Or.inr (Or.inr hi))
  · rcases betaAt_freeVars h2 with hb | hc | hj | hu
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
    · simp only [Term.vars, List.mem_singleton] at hj; exact absurd hj hne
    · exact Or.inl hu

theorem hasBefore_subst (b c i u : Term) (x : Nat) (s : Term)
    (hxJ : x ≠ hornJ) (hxQ : x ≠ hornQ) :
    (hasBefore b c i u).subst x s = hasBefore (b.subst x s) (c.subst x s) (i.subst x s) (u.subst x s) := by
  simp [hasBefore, betaAt_subst (Ne.symm hxQ), Form.bEx, Form.ex, Form.and,
        Form.subst, Term.subst, Ne.symm hxJ]

theorem valid_eval_hasBefore_subst {bound : List Nat} {sub : HornBody}
    (hb : HornBody.BoundInBand bound) (hv : sub.Valid bound)
    (b c i : Term) {x : Nat} (hx : 900 ≤ x) (hxJ : x ≠ hornJ) (hxQ : x ≠ hornQ) (s : Term) :
    (sub.eval (hasBefore b c i)).subst x s =
    sub.eval (hasBefore (b.subst x s) (c.subst x s) (i.subst x s)) := by
  induction sub generalizing bound with
  | pure f =>
    have hnf : x ∉ f.freeVars := by
      intro hm
      rcases hv.2 x hm with h1 | h2
      · omega
      · have := (hb x h2).2; omega
    exact form_subst_of_not_free f x s hnf
  | req t =>
    have hnt : x ∉ t.vars := by
      intro hm
      rcases hv x hm with h1 | h2
      · omega
      · have := (hb x h2).2; omega
    simp only [HornBody.eval, hasBefore_subst b c i t x s hxJ hxQ, term_subst_of_not_free t x s hnt]
  | and a b' iha ihb =>
    simp [HornBody.eval, Form.and, Form.subst, iha hb hv.1, ihb hb hv.2]
  | or a b' iha ihb =>
    simp [HornBody.eval, Form.or, Form.subst, iha hb hv.1, ihb hb hv.2]
  | ex y b' ih =>
    have hyx : y ≠ x := by have := hv.2.1; omega
    simp only [HornBody.eval, Form.ex, Form.subst, hyx, ↓reduceIte]
    rw [ih (HornBody.boundInBand_cons hv.1 hv.2.1 hb) hv.2.2.2]

theorem hornLedger_boundIn (b c len : Term) {body : HornBody} (hv : body.Valid []) :
    AllBoundIn 800 906 (hornLedger b c len body) :=
  allBoundIn_bAll (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
      (HornBody.valid_eval_boundIn (fun t => hasBefore_boundIn _ _ _ t) hv)))

theorem hornLedger_freeVars (b c len : Term) {body : HornBody} (hv : body.Valid []) :
    ∀ z ∈ (hornLedger b c len body).freeVars,
      z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ len.vars := by
  intro z hz
  simp only [hornLedger, Form.bAll, Form.ex, Form.and, Form.freeVars, List.mem_filter,
    List.mem_append, bne_iff_ne, ne_eq] at hz
  rcases hz with ⟨h1 | ⟨h2, hzv⟩, hzi⟩
  · simp only [Term.vars, List.mem_singleton] at h1
    rcases h1 with rfl | hl
    · exact absurd rfl hzi
    · exact Or.inr (Or.inr hl)
  · rcases h2 with hbeta | hev
    · rcases betaAt_freeVars hbeta with hb | hc | hi | hv'
      · exact Or.inl hb
      · exact Or.inr (Or.inl hc)
      · simp only [Term.vars, List.mem_singleton] at hi; exact absurd hi hzi
      · simp only [Term.vars, List.mem_singleton] at hv'; exact absurd hv' hzv
    · have hfb := HornBody.valid_eval_freeVars
        (P := fun w => w ∈ b.vars ∨ w ∈ c.vars ∨ w = hornI)
        (fun t w hw => by
          rcases hasBefore_freeVars b c (.var hornI) t w hw with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · simp only [Term.vars, List.mem_singleton] at h
            exact Or.inr (Or.inr (Or.inr h))) hv z hev
      rcases hfb with rfl | hnil | hrest
      · exact absurd rfl hzv
      · exact nomatch hnil
      · rcases hrest with hb | hc | rfl
        · exact Or.inl hb
        · exact Or.inr (Or.inl hc)
        · exact absurd rfl hzi

theorem hornLedger_subst {body : HornBody} (hv : body.Valid []) (b c len : Term)
    {x : Nat} (hx : x = hornB ∨ x = hornC ∨ x = hornLen ∨ 906 ≤ x) (s : Term) :
    (hornLedger b c len body).subst x s =
    hornLedger (b.subst x s) (c.subst x s) (len.subst x s) body := by
  have hx900 : 900 ≤ x := by rcases hx with rfl | rfl | rfl | h <;> omega
  have hxI : hornI ≠ x := by rcases hx with rfl | rfl | rfl | h <;> omega
  have hxJ : x ≠ hornJ := by rcases hx with rfl | rfl | rfl | h <;> omega
  have hxQ : x ≠ hornQ := by rcases hx with rfl | rfl | rfl | h <;> omega
  have hxV : hornV ≠ x := by omega
  have hev := valid_eval_hasBefore_subst HornBody.boundInBand_nil hv b c (.var hornI)
    hx900 hxJ hxQ s
  simp only [Term.subst, hxI, ↓reduceIte] at hev
  simp only [hornLedger, Form.bAll, Form.ex, Form.and, Form.subst,
    hxI, hxV, ↓reduceIte, Term.subst, betaAt_subst (Ne.symm hxQ), hev]

theorem hornDerivable_boundIn {body : HornBody} (hv : body.Valid []) (t : Term) :
    AllBoundIn 800 906 (hornDerivable body t) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (hornLedger_boundIn _ _ _ hv) (allBoundIn_betaAt (by omega) (by omega)))))

theorem hornDerivable_freeVars {body : HornBody} (hv : body.Valid []) (t : Term) :
    ∀ z ∈ (hornDerivable body t).freeVars, z ∈ t.vars := by
  intro z hz
  simp only [hornDerivable, Form.ex, Form.and, Form.freeVars, List.mem_filter,
    List.mem_append, bne_iff_ne, ne_eq] at hz
  rcases hz with ⟨⟨⟨hl | hb, hzL⟩, hzC⟩, hzB⟩
  · rcases hornLedger_freeVars (.var hornB) (.var hornC) (.succ (.var hornLen)) hv z hl with h | h | h
    · simp [Term.vars] at h; exact absurd h hzB
    · simp [Term.vars] at h; exact absurd h hzC
    · simp [Term.vars] at h; exact absurd h hzL
  · rcases betaAt_freeVars hb with h | h | h | h
    · simp only [Term.vars, List.mem_singleton] at h; exact absurd h hzB
    · simp only [Term.vars, List.mem_singleton] at h; exact absurd h hzC
    · simp only [Term.vars, List.mem_singleton] at h; exact absurd h hzL
    · exact h

theorem hornDerivable_not_free {body : HornBody} (hv : body.Valid []) {t : Term} {z : Nat}
    (hz : z ∉ t.vars) : z ∉ (hornDerivable body t).freeVars :=
  fun hm => hz (hornDerivable_freeVars hv t z hm)

theorem hornDerivable_safe {body : HornBody} (hv : body.Valid []) {x : Nat} {s t : Term}
    (hs : TermBelow 800 s) : SafeSubst x s (hornDerivable body t) :=
  safe_of_boundIn_below (hornDerivable_boundIn hv t) hs

theorem hornDerivable_subst {body : HornBody} (hv : body.Valid []) (t : Term)
    {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (hornDerivable body t).subst x s = hornDerivable body (t.subst x s) := by
  have hxL : x ∉ (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body).freeVars := by
    intro hm
    rcases hornLedger_freeVars (.var hornB) (.var hornC) (.succ (.var hornLen)) hv x hm with h | h | h
    · simp [Term.vars] at h; omega
    · simp [Term.vars] at h; omega
    · simp [Term.vars] at h; omega
  simp only [hornDerivable, Form.ex, Form.and, Form.subst,
    show hornB ≠ x by omega, show hornC ≠ x by omega, show hornLen ≠ x by omega, ↓reduceIte,
    form_subst_of_not_free _ x s hxL, betaAt_subst (show hornQ ≠ x by omega), Term.subst]

/-! ## 4. Congruence, Elimination (`horn_elim`), Introduction (`horn_intro`), Induction (`horn_ind`) -/

/-- Prefix of a valid `hornLedger` is also a valid `hornLedger`. -/
theorem hornLedger_prefix {Γ : List Form} {body : HornBody}
    {b c l1 l2 : Term}
    (hCtxI : FreshInCtx hornI Γ)
    (hle : Prov Γ (.le l1 l2))
    (hLed : Prov Γ (hornLedger b c l2 body)) :
    Prov Γ (hornLedger b c l1 body) := by
  refine bAllI hornI l1 hCtxI ?_
  have hlt2 : Prov (.lt (.var hornI) l1 :: Γ) (.lt (.var hornI) l2) :=
    ltLeTransCtx assumeHead (weakHead hle)
  exact bAllE_self hornI l2 _ (weakHead hLed) hlt2

/-- Helper: `∃ w, w = u` for any variable `w ∉ u.vars`. -/
theorem ex_eq_var {Γ : List Form} (w : Nat) (u : Term) (hw : w ∉ u.vars) :
    Prov Γ (.ex w (.eq (.var w) u)) :=
  exI w u (.eq (.var w) u) trivial (by
    rw [show (Form.eq (.var w) u).subst w u = .eq u u by
      simp [Form.subst, Term.subst, term_subst_of_not_free u w u hw]]
    exact eqRefl u)

/-- Unpack `hornDerivable body t` into caller-chosen fresh variables `wB, wC, wL ≥ 906`. -/
theorem hornDerivable_unpack {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    (wB wC wL : Nat) (t : Term)
    (hge : 906 ≤ wB ∧ 906 ≤ wC ∧ 906 ≤ wL) (hdist : wB ≠ wC ∧ wB ≠ wL ∧ wC ≠ wL)
    (ht : ∀ u ∈ [wB, wC, wL], u ∉ t.vars)
    (ht900 : ∀ u ∈ [hornB, hornC, hornLen, hornQ], u ∉ t.vars)
    (hF : ∀ u ∈ [hornB, hornC, hornLen], FreshInCtx u Γ)
    (h : Prov Γ (hornDerivable body t)) :
    Prov Γ (.ex wB (.ex wC (.ex wL (.and
      (hornLedger (.var wB) (.var wC) (.succ (.var wL)) body)
      (betaAt hornQ (.var wB) (.var wC) (.var wL) t))))) := by
  let goal := Form.ex wB (.ex wC (.ex wL (.and
    (hornLedger (.var wB) (.var wC) (.succ (.var wL)) body)
    (betaAt hornQ (.var wB) (.var wC) (.var wL) t))))
  have hgoalNF : ∀ u ∈ [hornB, hornC, hornLen], u ∉ goal.freeVars := by
    intro u hu hm
    have huB : 900 ≤ u ∧ u < 906 := by
      rcases (by simpa using hu : u = hornB ∨ u = hornC ∨ u = hornLen) with rfl | rfl | rfl <;> omega
    simp only [goal, Form.ex, Form.and, Form.freeVars, List.mem_filter,
      List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨⟨⟨h1 | h2, _⟩, _⟩, _⟩
    · rcases hornLedger_freeVars (.var wB) (.var wC) (.succ (.var wL)) hv u h1 with ha | ha | ha <;>
        (simp [Term.vars] at ha; omega)
    · have hbnf := betaAt_not_free (qVar := hornQ)
        (b := .var wB) (c := .var wC) (i := .var wL) (val := t) (x := u)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (ht900 u (by simp at hu ⊢; rcases hu with rfl | rfl | rfl <;> simp))
      exact hbnf h2
  refine exE3 hornB hornC hornLen
    (hF hornB (by simp)) (hF hornC (by simp)) (hF hornLen (by simp))
    (hgoalNF hornB (by simp)) (hgoalNF hornC (by simp)) (hgoalNF hornLen (by simp)) h ?_
  let Δ0 := Form.and (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
      (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) t) :: Γ
  let allV : List Nat := [wB, wC, wL] ++ t.vars ++ Δ0.flatMap Form.freeVars
  let u0 : Nat := max 906 (freshVar allV)
  let uB := u0
  let uC := u0 + 1
  let uL := u0 + 2
  have hu0_906 : 906 ≤ u0 := Nat.le_max_left _ _
  have hbu : Below u0 allV := below_mono (Nat.le_max_right _ _) (below_freshVar allV)
  have huΔ : ∀ k, FreshInCtx (u0 + k) Δ0 := fun k =>
    below_freshInCtx (below_appendR hbu) (by omega)
  have huT : ∀ k, u0 + k ∉ t.vars := fun k =>
    below_not_mem (below_appendR (below_appendL hbu)) (by omega)
  have huGoal : ∀ k, u0 + k ∉ goal.freeVars := fun k hm => by
    simp only [goal, Form.ex, Form.and, Form.freeVars, List.mem_filter,
      List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨⟨⟨h1 | h2, _⟩, _⟩, _⟩
    · rcases hornLedger_freeVars (.var wB) (.var wC) (.succ (.var wL)) hv (u0 + k) h1 with ha | ha | ha <;>
        (simp [Term.vars] at ha; have := hbu wB (by simp [allV]); have := hbu wC (by simp [allV]); have := hbu wL (by simp [allV]); omega)
    · have hbnf := betaAt_not_free (qVar := hornQ)
        (b := .var wB) (c := .var wC) (i := .var wL) (val := t) (x := u0 + k)
        (by simp [Term.vars]; have := hbu wB (by simp [allV]); omega)
        (by simp [Term.vars]; have := hbu wC (by simp [allV]); omega)
        (by simp [Term.vars]; have := hbu wL (by simp [allV]); omega)
        (huT k)
      exact hbnf h2
  refine exE uB (huΔ 0) (huGoal 0) (ex_eq_var uB (.var hornB) (by simp [Term.vars]; omega)) ?_
  refine exE uC (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (huΔ 1)) (huGoal 1)
    (ex_eq_var uC (.var hornC) (by simp [Term.vars]; omega)) ?_
  refine exE uL (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
    (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (huΔ 2))) (huGoal 2)
    (ex_eq_var uL (.var hornLen) (by simp [Term.vars]; omega)) ?_
  let Δ := Form.eq (.var uL) (.var hornLen) :: Form.eq (.var uC) (.var hornC) ::
    Form.eq (.var uB) (.var hornB) :: Δ0
  have heqB : Prov Δ (.eq (.var hornB) (.var uB)) := eqSymm (assume (Γ := Δ) (by simp [Δ]))
  have heqC : Prov Δ (.eq (.var hornC) (.var uC)) := eqSymm (assume (Γ := Δ) (by simp [Δ]))
  have heqL : Prov Δ (.eq (.var hornLen) (.var uL)) := eqSymm (assume (Γ := Δ) (by simp [Δ]))
  let basePair := Form.and (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
    (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) t)
  have hLed0 : Prov Δ (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body) :=
    andEL (assume (Γ := Δ) (p := basePair) (by simp [Δ, Δ0, basePair]))
  have hBet0 : Prov Δ (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) t) :=
    andER (assume (Γ := Δ) (p := basePair) (by simp [Δ, Δ0, basePair]))
  have hLed1 : Prov Δ (hornLedger (.var uB) (.var hornC) (.succ (.var hornLen)) body) := by
    have h := eqSubstCtx hornB (.var hornB) (.var uB)
      (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
      (safe_self hornB _)
      (safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hv) (termOutside_var_ge (by omega)))
      heqB (by rw [form_subst_self]; exact hLed0)
    rw [hornLedger_subst hv _ _ _ (Or.inl rfl)] at h
    simpa [Term.subst] using h
  have hLed2 : Prov Δ (hornLedger (.var uB) (.var uC) (.succ (.var hornLen)) body) := by
    have h := eqSubstCtx hornC (.var hornC) (.var uC)
      (hornLedger (.var uB) (.var hornC) (.succ (.var hornLen)) body)
      (safe_self hornC _)
      (safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hv) (termOutside_var_ge (by omega)))
      heqC (by rw [form_subst_self]; exact hLed1)
    rw [hornLedger_subst hv _ _ _ (Or.inr (Or.inl rfl))] at h
    simpa [Term.subst, show uB ≠ hornC by omega] using h
  have hLed3 : Prov Δ (hornLedger (.var uB) (.var uC) (.succ (.var uL)) body) := by
    have h := eqSubstCtx hornLen (.var hornLen) (.var uL)
      (hornLedger (.var uB) (.var uC) (.succ (.var hornLen)) body)
      (safe_self hornLen _)
      (safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hv) (termOutside_var_ge (by omega)))
      heqL (by rw [form_subst_self]; exact hLed2)
    rw [hornLedger_subst hv _ _ _ (Or.inr (Or.inr (Or.inl rfl)))] at h
    simpa [Term.subst, show uB ≠ hornLen by omega, show uC ≠ hornLen by omega] using h
  have hBet3 : Prov Δ (betaAt hornQ (.var uB) (.var uC) (.var uL) t) :=
    beta_congr hornQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (ht900 hornQ (by simp))
      (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      (ht900 hornQ (by simp))
      heqB heqC heqL (eqRefl t) hBet0
  refine exI wB (.var uB) (.ex wC (.ex wL (.and
      (hornLedger (.var wB) (.var wC) (.succ (.var wL)) body)
      (betaAt hornQ (.var wB) (.var wC) (.var wL) t))))
    (Or.inr ⟨by simp [Term.vars]; have := hbu wC (by simp [allV]); omega,
      Or.inr ⟨by simp [Term.vars]; have := hbu wL (by simp [allV]); omega,
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hv) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (allBoundIn_betaAt (lo := 800) (hi := 906) (by omega) (by omega)) (termOutside_var_ge (by omega))⟩⟩⟩) ?_
  rw [show (Form.ex wC (.ex wL (.and
        (hornLedger (.var wB) (.var wC) (.succ (.var wL)) body)
        (betaAt hornQ (.var wB) (.var wC) (.var wL) t)))).subst wB (.var uB) =
      .ex wC (.ex wL (.and
        (hornLedger (.var uB) (.var wC) (.succ (.var wL)) body)
        (betaAt hornQ (.var uB) (.var wC) (.var wL) t))) by
    simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hdist.1, Ne.symm hdist.2.1,
          hornLedger_subst hv _ _ _ (Or.inr (Or.inr (Or.inr hge.1))),
          betaAt_subst (show hornQ ≠ wB by omega),
          term_subst_of_not_free t wB (.var uB) (ht wB (by simp))]]
  refine exI wC (.var uC) (.ex wL (.and
      (hornLedger (.var uB) (.var wC) (.succ (.var wL)) body)
      (betaAt hornQ (.var uB) (.var wC) (.var wL) t)))
    (Or.inr ⟨by simp [Term.vars]; have := hbu wL (by simp [allV]); omega,
      ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hv) (termOutside_var_ge (by omega)),
       safe_of_boundIn_outside (allBoundIn_betaAt (lo := 800) (hi := 906) (by omega) (by omega)) (termOutside_var_ge (by omega))⟩⟩) ?_
  rw [show (Form.ex wL (.and
        (hornLedger (.var uB) (.var wC) (.succ (.var wL)) body)
        (betaAt hornQ (.var uB) (.var wC) (.var wL) t))).subst wC (.var uC) =
      .ex wL (.and
        (hornLedger (.var uB) (.var uC) (.succ (.var wL)) body)
        (betaAt hornQ (.var uB) (.var uC) (.var wL) t)) by
    have huBneC : uB ≠ wC := by have := hbu wC (by simp [allV]); omega
    simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hdist.2.2, huBneC,
          hornLedger_subst hv _ _ _ (Or.inr (Or.inr (Or.inr hge.2.1))),
          betaAt_subst (show hornQ ≠ wC by omega),
          term_subst_of_not_free t wC (.var uC) (ht wC (by simp))]]
  refine exI wL (.var uL) (.and
      (hornLedger (.var uB) (.var uC) (.succ (.var wL)) body)
      (betaAt hornQ (.var uB) (.var uC) (.var wL) t))
    ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hv) (termOutside_var_ge (by omega)),
     safe_of_boundIn_outside (allBoundIn_betaAt (lo := 800) (hi := 906) (by omega) (by omega)) (termOutside_var_ge (by omega))⟩ ?_
  rw [show (Form.and
        (hornLedger (.var uB) (.var uC) (.succ (.var wL)) body)
        (betaAt hornQ (.var uB) (.var uC) (.var wL) t)).subst wL (.var uL) =
      .and (hornLedger (.var uB) (.var uC) (.succ (.var uL)) body)
           (betaAt hornQ (.var uB) (.var uC) (.var uL) t) by
    have huBneL : uB ≠ wL := by have := hbu wL (by simp [allV]); omega
    have huCneL : uC ≠ wL := by have := hbu wL (by simp [allV]); omega
    simp [Form.and, Form.subst, Term.subst, huBneL, huCneL,
          hornLedger_subst hv _ _ _ (Or.inr (Or.inr (Or.inr hge.2.2))),
          betaAt_subst (show hornQ ≠ wL by omega),
          term_subst_of_not_free t wL (.var uL) (ht wL (by simp))]]
  exact andI hLed3 hBet3

/-- Helper: every entry `hasBefore b c len t` in a valid `hornLedger b c len body` is `hornDerivable`. -/
theorem hasBefore_to_derivable {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {b c len t : Term}
    (hb : TermOutside 800 906 b) (hc : TermOutside 800 906 c) (hlen : TermOutside 800 906 len)
    (ht : TermBelow 900 t)
    (hCtxI : FreshInCtx hornI Γ) (hCtxJ : FreshInCtx hornJ Γ)
    (hLed : Prov Γ (hornLedger b c len body)) :
    Prov (hasBefore b c len t :: Γ) (hornDerivable body t) := by
  have hjGoal : hornJ ∉ (hornDerivable body t).freeVars :=
    hornDerivable_not_free hv (termBelow_not_mem ht (by omega))
  have hjCtx : FreshInCtx hornJ (hasBefore b c len t :: Γ) :=
    freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl)) hCtxJ
  refine bExE hornJ len hjCtx hjGoal assumeHead ?_
  let Δ := Form.lt (.var hornJ) len :: betaAt hornQ b c (.var hornJ) t :: hasBefore b c len t :: Γ
  have hltJ : Prov Δ (.lt (.var hornJ) len) := assume (Γ := Δ) (by simp [Δ])
  have hbetaJ : Prov Δ (betaAt hornQ b c (.var hornJ) t) := assume (Γ := Δ) (by simp [Δ])
  have hLedΔ : Prov Δ (hornLedger b c len body) :=
    weakSub (fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))) hLed
  let allV : List Nat := b.vars ++ c.vars ++ len.vars ++ t.vars ++ Δ.flatMap Form.freeVars
  let wJ : Nat := max 906 (freshVar allV)
  have hwJ906 : 906 ≤ wJ := Nat.le_max_left _ _
  have hbw : Below wJ allV := below_mono (Nat.le_max_right _ _) (below_freshVar allV)
  have hwJ_Δ : FreshInCtx wJ Δ := below_freshInCtx (below_appendR hbw) (Nat.le_refl _)
  have hwJ_goal : wJ ∉ (hornDerivable body t).freeVars :=
    hornDerivable_not_free hv (termBelow_not_mem ht (by omega))
  refine exE wJ hwJ_Δ hwJ_goal (ex_eq_var wJ (.var hornJ) (by simp [Term.vars]; omega)) ?_
  let Δ2 := Form.eq (.var wJ) (.var hornJ) :: Δ
  have heqW : Prov Δ2 (.eq (.var wJ) (.var hornJ)) := assumeHead
  have hltW : Prov Δ2 (.lt (.var wJ) len) := ltRwL len (eqSymm heqW) (weakHead hltJ)
  have hleW : Prov Δ2 (.le (.succ (.var wJ)) len) := succLeOfLt hltW
  have hbNot : ∀ u, 800 ≤ u → u < 906 → u ∉ b.vars := fun u h1 h2 hm => by
    rcases hb u hm with h | h <;> omega
  have hcNot : ∀ u, 800 ≤ u → u < 906 → u ∉ c.vars := fun u h1 h2 hm => by
    rcases hc u hm with h | h <;> omega
  have hlenNot : ∀ u, 800 ≤ u → u < 906 → u ∉ len.vars := fun u h1 h2 hm => by
    rcases hlen u hm with h | h <;> omega
  have hbetaW : Prov Δ2 (betaAt hornQ b c (.var wJ) t) :=
    beta_congr hornQ
      (hbNot hornQ (by omega) (by omega)) (hcNot hornQ (by omega) (by omega))
      (by simp [Term.vars]) (termBelow_not_mem ht (by omega))
      (hbNot hornQ (by omega) (by omega)) (hcNot hornQ (by omega) (by omega))
      (by simp [Term.vars]; omega) (termBelow_not_mem ht (by omega))
      (eqRefl b) (eqRefl c) (eqSymm heqW) (eqRefl t) (weakHead hbetaJ)
  have hCtxI2 : FreshInCtx hornI Δ2 := by
    refine freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) ?_
    refine freshInCtx_cons (by simp [Form.freeVars, Term.vars, hlenNot hornI (by omega) (by omega)]) ?_
    refine freshInCtx_cons (betaAt_not_free
      (hbNot hornI (by omega) (by omega)) (hcNot hornI (by omega) (by omega))
      (by simp [Term.vars]) (termBelow_not_mem ht (by omega))) ?_
    refine freshInCtx_cons ?_ hCtxI
    intro hm
    rcases hasBefore_freeVars b c len t hornI hm with h | h | h | h
    · exact termBelow_not_mem ht (by omega) h
    · exact hbNot hornI (by omega) (by omega) h
    · exact hcNot hornI (by omega) (by omega) h
    · exact hlenNot hornI (by omega) (by omega) h
  have hLedW : Prov Δ2 (hornLedger b c (.succ (.var wJ)) body) :=
    hornLedger_prefix hCtxI2 hleW (weakHead hLedΔ)
  refine exI hornB b (.ex hornC (.ex hornLen (.and
      (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
      (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) t))))
    (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (hornLedger_boundIn _ _ _ hv) (allBoundIn_betaAt (by omega) (by omega))))) hb) ?_
  rw [show (Form.ex hornC (.ex hornLen (.and
        (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
        (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) t)))).subst hornB b =
      .ex hornC (.ex hornLen (.and
        (hornLedger b (.var hornC) (.succ (.var hornLen)) body)
        (betaAt hornQ b (.var hornC) (.var hornLen) t))) by
    simp [Form.ex, Form.and, Form.subst, Term.subst,
          hornLedger_subst hv _ _ _ (Or.inl rfl),
          betaAt_subst (show hornQ ≠ hornB by omega),
          term_subst_of_not_free t hornB b (termBelow_not_mem ht (by omega))]]
  refine exI hornC c (.ex hornLen (.and
      (hornLedger b (.var hornC) (.succ (.var hornLen)) body)
      (betaAt hornQ b (.var hornC) (.var hornLen) t)))
    (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (hornLedger_boundIn _ _ _ hv) (allBoundIn_betaAt (by omega) (by omega)))) hc) ?_
  rw [show (Form.ex hornLen (.and
        (hornLedger b (.var hornC) (.succ (.var hornLen)) body)
        (betaAt hornQ b (.var hornC) (.var hornLen) t))).subst hornC c =
      .ex hornLen (.and
        (hornLedger b c (.succ (.var hornLen)) body)
        (betaAt hornQ b c (.var hornLen) t)) by
    simp [Form.ex, Form.and, Form.subst, Term.subst,
          hornLedger_subst hv _ _ _ (Or.inr (Or.inl rfl)),
          betaAt_subst (show hornQ ≠ hornC by omega),
          term_subst_of_not_free b hornC c (hbNot hornC (by omega) (by omega)),
          term_subst_of_not_free t hornC c (termBelow_not_mem ht (by omega))]]
  refine exI hornLen (.var wJ) (.and
      (hornLedger b c (.succ (.var hornLen)) body)
      (betaAt hornQ b c (.var hornLen) t))
    (safe_of_boundIn_outside
      (allBoundIn_and (hornLedger_boundIn _ _ _ hv) (allBoundIn_betaAt (by omega) (by omega)))
      (termOutside_var_ge hwJ906)) ?_
  rw [show (Form.and
        (hornLedger b c (.succ (.var hornLen)) body)
        (betaAt hornQ b c (.var hornLen) t)).subst hornLen (.var wJ) =
      .and (hornLedger b c (.succ (.var wJ)) body)
           (betaAt hornQ b c (.var wJ) t) by
    simp [Form.and, Form.subst, Term.subst,
          hornLedger_subst hv _ _ _ (Or.inr (Or.inr (Or.inl rfl))),
          betaAt_subst (show hornQ ≠ hornLen by omega),
          term_subst_of_not_free b hornLen (.var wJ) (hbNot hornLen (by omega) (by omega)),
          term_subst_of_not_free c hornLen (.var wJ) (hcNot hornLen (by omega) (by omega)),
          term_subst_of_not_free t hornLen (.var wJ) (termBelow_not_mem ht (by omega))]]
  exact andI hLedW hbetaW

/-- Congruence: `t1 = t2 → hornDerivable body t1 → hornDerivable body t2`. -/
theorem hornDerivable_congr {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {t1 t2 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (heq : Prov Γ (.eq t1 t2)) (hd : Prov Γ (hornDerivable body t1)) :
    Prov Γ (hornDerivable body t2) := by
  have hClosed : Derives (.all 906 (.all 907 (.imp (.eq (.var 906) (.var 907))
      (.imp (hornDerivable body (.var 906)) (hornDerivable body (.var 907)))))) := by
    refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (impI (impI ?_)))
    have hF : ∀ u ∈ [hornB, hornC, hornLen],
        FreshInCtx u [hornDerivable body (.var 906), .eq (.var 906) (.var 907)] ∧
        u ∉ (hornDerivable body (.var 907)).freeVars := by
      intro u hu
      have huB : 900 ≤ u ∧ u < 906 := by
        rcases (by simpa using hu : u = hornB ∨ u = hornC ∨ u = hornLen) with rfl | rfl | rfl <;> omega
      refine ⟨freshInCtx_cons (hornDerivable_not_free hv (by simp [Term.vars]; omega))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (freshInCtx_nil _)),
        hornDerivable_not_free hv (by simp [Term.vars]; omega)⟩
    refine exE3 hornB hornC hornLen
      (hF hornB (by simp)).1 (hF hornC (by simp)).1 (hF hornLen (by simp)).1
      (hF hornB (by simp)).2 (hF hornC (by simp)).2 (hF hornLen (by simp)).2 assumeHead ?_
    refine exI_self hornB _ (exI_self hornC _ (exI_self hornLen _ ?_))
    refine andI (andEL assumeHead) ?_
    exact beta_congr hornQ (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars])
      (eqRefl (.var hornB)) (eqRefl (.var hornC)) (eqRefl (.var hornLen))
      (weakHead (weakHead assumeHead)) (andER assumeHead)
  have h1 := allE 906 t1
    (.all 907 (.imp (.eq (.var 906) (.var 907))
      (.imp (hornDerivable body (.var 906)) (hornDerivable body (.var 907)))))
    (safe_of_boundIn_below (lo := 800) (hi := 908)
      (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_eq _ _ _ _)
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn hv _))
                          (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn hv _)))))
      ht1)
    (ofDerives (Γ := Γ) hClosed)
  rw [show (Form.all 907 (.imp (.eq (.var 906) (.var 907))
        (.imp (hornDerivable body (.var 906)) (hornDerivable body (.var 907))))).subst 906 t1 =
      .all 907 (.imp (.eq t1 (.var 907))
        (.imp (hornDerivable body t1) (hornDerivable body (.var 907)))) by
    simp [Form.subst, Term.subst, hornDerivable_subst hv _ (x := 906) (Or.inr (by omega))]] at h1
  have h2 := allE 907 t2
    (.imp (.eq t1 (.var 907)) (.imp (hornDerivable body t1) (hornDerivable body (.var 907))))
    (safe_of_boundIn_below
      (allBoundIn_imp (allBoundIn_eq _ _ _ _)
        (allBoundIn_imp (hornDerivable_boundIn hv _) (hornDerivable_boundIn hv _)))
      ht2) h1
  rw [show (Form.imp (.eq t1 (.var 907))
        (.imp (hornDerivable body t1) (hornDerivable body (.var 907)))).subst 907 t2 =
      .imp (.eq t1 t2) (.imp (hornDerivable body t1) (hornDerivable body t2)) by
    simp [Form.subst, Term.subst, hornDerivable_subst hv _ (x := 907) (Or.inr (by omega)),
          term_subst_of_not_free t1 907 t2 (termBelow_not_mem ht1 (by omega))]] at h2
  exact impE (impE h2 heq) hd

/-- Closed inversion of a Horn derivation at variable `906`. -/
theorem horn_elim_closed {body : HornBody} (hv : body.Valid []) :
    Derives (.all 906 (.imp (hornDerivable body (.var 906))
      ((body.eval (hornDerivable body)).subst hornV (.var 906)))) := by
  refine allI 906 (freshInCtx_nil _) (impI ?_)
  have hunp := hornDerivable_unpack hv 910 911 912 (.var 906)
    (by omega) (by omega)
    (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> simp [Term.vars])
    (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> simp [Term.vars])
    (by intro u hu; refine freshInCtx_cons (hornDerivable_not_free hv ?_) (freshInCtx_nil _)
        simp at hu; rcases hu with rfl | rfl | rfl <;> simp [Term.vars])
    assumeHead
  let goal := (body.eval (hornDerivable body)).subst hornV (.var 906)
  have hgoalNF : ∀ z, z ≠ 906 → z ∉ goal.freeVars := by
    intro z hne
    refine not_mem_freeVars_subst ?_ (by simp [Term.vars, hne])
    by_cases hzv : z = hornV
    · exact Or.inr hzv
    · refine Or.inl fun hmv => ?_
      rcases HornBody.valid_eval_freeVars (P := fun _ => False)
          (fun t w hw => Or.inl (hornDerivable_freeVars hv t w hw)) hv z hmv with rfl | hnil | hf
      · exact hzv rfl
      · exact nomatch hnil
      · exact hf
  have hF3 : ∀ u ∈ [910, 911, 912],
      FreshInCtx u [hornDerivable body (.var 906)] ∧ u ∉ goal.freeVars := by
    intro u hu
    have hne : u ≠ 906 := by simp at hu; rcases hu with rfl | rfl | rfl <;> omega
    exact ⟨freshInCtx_cons (hornDerivable_not_free hv (by simp [Term.vars, hne])) (freshInCtx_nil _),
           hgoalNF u hne⟩
  refine exE3 910 911 912
    (hF3 910 (by simp)).1 (hF3 911 (by simp)).1 (hF3 912 (by simp)).1
    (hF3 910 (by simp)).2 (hF3 911 (by simp)).2 (hF3 912 (by simp)).2 hunp ?_
  let led := hornLedger (.var 910) (.var 911) (.succ (.var 912)) body
  let bet := betaAt hornQ (.var 910) (.var 911) (.var 912) (.var 906)
  let Δ0 := Form.and led bet :: hornDerivable body (.var 906) :: []
  have hAtL := bAllE (Γ := Δ0) hornI (.succ (.var 912)) (.var 912)
    (.ex hornV (.and (betaAt hornQ (.var 910) (.var 911) (.var hornI) (.var hornV))
                     (body.eval (hasBefore (.var 910) (.var 911) (.var hornI)))))
    (by simp [Term.vars])
    (safe_of_boundIn_outside
      (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
          (HornBody.valid_eval_boundIn (fun t => hasBefore_boundIn _ _ _ t) hv)))
      (termOutside_var_ge (by omega)))
    (andEL assumeHead) (ltSuccSelf (.var 912))
  have hsubAtL : (Form.ex hornV (.and (betaAt hornQ (.var 910) (.var 911) (.var hornI) (.var hornV))
      (body.eval (hasBefore (.var 910) (.var 911) (.var hornI))))).subst hornI (.var 912) =
      .ex hornV (.and (betaAt hornQ (.var 910) (.var 911) (.var 912) (.var hornV))
                      (body.eval (hasBefore (.var 910) (.var 911) (.var 912)))) := by
    have hev := valid_eval_hasBefore_subst HornBody.boundInBand_nil hv
      (.var 910) (.var 911) (.var hornI) (x := hornI) (by omega) (by omega) (by omega) (.var 912)
    simp only [Term.subst, ↓reduceIte] at hev
    simp [Form.ex, Form.and, Form.subst, betaAt_subst (show hornQ ≠ hornI by omega),
      Term.subst, hev]
  rw [hsubAtL] at hAtL
  have hFreshV : FreshInCtx hornV Δ0 := by
    refine freshInCtx_cons (not_mem_freeVars_and ?_ ?_)
      (freshInCtx_cons (hornDerivable_not_free hv (by simp [Term.vars])) (freshInCtx_nil _))
    · intro hm
      rcases hornLedger_freeVars (.var 910) (.var 911) (.succ (.var 912)) hv hornV hm with h | h | h <;>
        (simp [Term.vars] at h)
    · exact betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars])
        (by simp [Term.vars]) (by simp [Term.vars])
  refine exE hornV hFreshV (hgoalNF hornV (by omega)) hAtL ?_
  let Δ := Form.and (betaAt hornQ (.var 910) (.var 911) (.var 912) (.var hornV))
      (body.eval (hasBefore (.var 910) (.var 911) (.var 912))) :: Δ0
  have hEqV : Prov Δ (.eq (.var hornV) (.var 906)) :=
    beta_unique hornQ hornQ
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (andEL assumeHead) (andER (weakHead assumeHead))
  have hLedΔ : Prov Δ led := andEL (weakHead assumeHead)
  have hCtxI : FreshInCtx hornI Δ := by
    refine freshInCtx_cons (not_mem_freeVars_and
      (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (fun hm => by
        rcases HornBody.valid_eval_freeVars (P := fun w => w = 910 ∨ w = 911 ∨ w = 912)
          (fun t w hw => by
            rcases hasBefore_freeVars (.var 910) (.var 911) (.var 912) t w hw with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inl h)
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv hornI hm with h | h | h
        · omega
        · exact nomatch h
        · omega)) ?_
    refine freshInCtx_cons (not_mem_freeVars_and
      (fun hm => by
        rcases hornLedger_freeVars (.var 910) (.var 911) (.succ (.var 912)) hv hornI hm with h | h | h <;>
          simp [Term.vars] at h)
      (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    exact freshInCtx_cons (hornDerivable_not_free hv (by simp [Term.vars])) (freshInCtx_nil _)
  have hLedTrim : Prov Δ (hornLedger (.var 910) (.var 911) (.var 912) body) :=
    hornLedger_prefix hCtxI (leOfLt (ltSuccSelf (.var 912))) hLedΔ
  have hBodyDer : Prov Δ (body.eval (hornDerivable body)) := by
    have hMono := HornBody.mono (Γ := Δ)
      (H1 := hasBefore (.var 910) (.var 911) (.var 912))
      (H2 := hornDerivable body)
      (fun t z hz => by
        rcases hasBefore_freeVars (.var 910) (.var 911) (.var 912) t z hz with h | h | h | h
        · exact Or.inl h
        · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
        · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
        · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega)))
      (fun Δ' t hsub htBand => by
        have ht : TermBelow 900 t := fun z hz => (htBand z hz).2
        have hBase : Prov [hasBefore (.var 910) (.var 911) (.var 912) t,
            hornLedger (.var 910) (.var 911) (.var 912) body] (hornDerivable body t) :=
          hasBefore_to_derivable hv
            (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)) ht
            (freshInCtx_cons (fun hm => by
              rcases hornLedger_freeVars (.var 910) (.var 911) (.var 912) hv hornI hm with h | h | h <;>
                simp [Term.vars] at h) (freshInCtx_nil _))
            (freshInCtx_cons (fun hm => by
              rcases hornLedger_freeVars (.var 910) (.var 911) (.var 912) hv hornJ hm with h | h | h <;>
                simp [Term.vars] at h) (freshInCtx_nil _))
            assumeHead
        exact cut (weakSub (fun f hf => List.mem_cons_of_mem _ (hsub f hf)) hLedTrim)
          (weakSub (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hm
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · have heq := List.mem_singleton.mp hm; subst heq; exact List.mem_cons_self) hBase))
      HornBody.boundInBand_nil hv
      (fun y hy1 hy2 _ => by
        refine freshInCtx_cons (not_mem_freeVars_and
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (fun hm => by
            rcases HornBody.valid_eval_freeVars (P := fun w => w = 910 ∨ w = 911 ∨ w = 912)
              (fun t w hw => by
                rcases hasBefore_freeVars (.var 910) (.var 911) (.var 912) t w hw with h | h | h | h
                · exact Or.inl h
                · simp [Term.vars] at h; exact Or.inr (Or.inl h)
                · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
                · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv y hm with rfl | hnil | h
            · omega
            · exact nomatch hnil
            · omega)) ?_
        refine freshInCtx_cons (not_mem_freeVars_and
          (fun hm => by
            rcases hornLedger_freeVars (.var 910) (.var 911) (.succ (.var 912)) hv y hm with h | h | h <;>
              (simp [Term.vars] at h; omega))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
        exact freshInCtx_cons (hornDerivable_not_free hv (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    exact cut (andER assumeHead) (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm) hMono)
  exact eqSubstCtx hornV (.var hornV) (.var 906) (body.eval (hornDerivable body))
    (safe_self hornV _)
    (safe_of_boundIn_outside (HornBody.valid_eval_boundIn (fun t => hornDerivable_boundIn hv t) hv)
      (termOutside_var_ge (by omega)))
    hEqV (by rw [form_subst_self]; exact hBodyDer)

/-- Inversion (`horn_elim`) for any user term `t` with `TermBelow 800 t`. -/
theorem horn_elim {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {t : Term} (ht : TermBelow 800 t)
    (h : Prov Γ (hornDerivable body t)) :
    Prov Γ ((body.eval (hornDerivable body)).subst hornV t) := by
  have h1 := allE 906 t
    (.imp (hornDerivable body (.var 906)) ((body.eval (hornDerivable body)).subst hornV (.var 906)))
    (safe_of_boundIn_below
      (allBoundIn_imp (hornDerivable_boundIn hv _)
        (fun y hy => by
          rw [boundVars_subst] at hy
          exact HornBody.valid_eval_boundIn (fun u => hornDerivable_boundIn hv u) hv y hy))
      ht)
    (ofDerives (Γ := Γ) (horn_elim_closed hv))
  have h906NF : 906 ∉ (body.eval (hornDerivable body)).freeVars := by
    intro hm
    rcases HornBody.valid_eval_freeVars (P := fun _ => False)
        (fun u w hw => Or.inl (hornDerivable_freeVars hv u w hw)) hv 906 hm with h1 | h2 | h3
    · omega
    · exact nomatch h2
    · exact h3
  have h906NB : 906 ∉ boundVars (body.eval (hornDerivable body)) := fun hm => by
    have := HornBody.valid_eval_boundIn (fun u => hornDerivable_boundIn hv u) hv 906 hm; omega
  rw [show (Form.imp (hornDerivable body (.var 906))
        ((body.eval (hornDerivable body)).subst hornV (.var 906))).subst 906 t =
      .imp (hornDerivable body t) ((body.eval (hornDerivable body)).subst hornV t) by
    simp only [Form.subst, hornDerivable_subst hv (.var 906) (x := 906) (Or.inr (by omega)),
      Term.subst, ↓reduceIte, form_subst_comp_not_mem _ hornV 906 t h906NF h906NB]] at h1
  exact impE h1 h

/-- Transfer `hasBefore b1 c1 i1 t` to `hasBefore b2 c2 i2 t` under an unshifted β-copy map. -/
theorem hasBefore_map {Γ : List Form} (jM vM : Nat)
    {b1 c1 len1 i1 b2 c2 i2 t : Term}
    (hjM : 906 ≤ jM) (hvM : 906 ≤ vM) (hdist : jM ≠ vM)
    (hMapVars : ∀ u ∈ [jM, vM], u ∉ b1.vars ∧ u ∉ c1.vars ∧ u ∉ len1.vars ∧ u ∉ b2.vars ∧ u ∉ c2.vars)
    (hi2J : hornJ ∉ i2.vars)
    (ht : TermBelow 900 t)
    (hCtxJ : FreshInCtx hornJ Γ)
    (hMap : Prov Γ (.bAll jM len1 (.all vM
      (.imp (betaAt hornQ b1 c1 (.var jM) (.var vM))
            (betaAt hornQ b2 c2 (.var jM) (.var vM))))))
    (hle1 : Prov Γ (.le i1 len1)) (hle2 : Prov Γ (.le i1 i2)) :
    Prov (hasBefore b1 c1 i1 t :: Γ) (hasBefore b2 c2 i2 t) := by
  have hjGoal : hornJ ∉ (hasBefore b2 c2 i2 t).freeVars := not_mem_freeVars_bEx (Or.inl rfl)
  refine bExE hornJ i1 (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl)) hCtxJ) hjGoal assumeHead ?_
  let Δ := Form.lt (.var hornJ) i1 :: betaAt hornQ b1 c1 (.var hornJ) t :: hasBefore b1 c1 i1 t :: Γ
  have hlt1 : Prov Δ (.lt (.var hornJ) i1) := assume (Γ := Δ) (by simp [Δ])
  have hbet1 : Prov Δ (betaAt hornQ b1 c1 (.var hornJ) t) := assume (Γ := Δ) (by simp [Δ])
  have hltLen : Prov Δ (.lt (.var hornJ) len1) :=
    ltLeTransCtx hlt1 (weakHead (weakHead (weakHead hle1)))
  have hlt2 : Prov Δ (.lt (.var hornJ) i2) :=
    ltLeTransCtx hlt1 (weakHead (weakHead (weakHead hle2)))
  have hMapΔ : Prov Δ _ := weakHead (weakHead (weakHead hMap))
  have h1 := bAllE (Γ := Δ) jM len1 (.var hornJ)
    (.all vM (.imp (betaAt hornQ b1 c1 (.var jM) (.var vM))
                   (betaAt hornQ b2 c2 (.var jM) (.var vM))))
    (hMapVars jM (by simp)).2.2.1
    (Or.inr ⟨by simp [Term.vars]; omega,
      ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩)
    hMapΔ hltLen
  rw [show (Form.all vM (.imp (betaAt hornQ b1 c1 (.var jM) (.var vM))
        (betaAt hornQ b2 c2 (.var jM) (.var vM)))).subst jM (.var hornJ) =
      .all vM (.imp (betaAt hornQ b1 c1 (.var hornJ) (.var vM))
                    (betaAt hornQ b2 c2 (.var hornJ) (.var vM))) by
    have ⟨h1b, h1c, _, h2b, h2c⟩ := hMapVars jM (by simp)
    simp [Form.subst, Term.subst, Ne.symm hdist, betaAt_subst (show hornQ ≠ jM by omega),
          term_subst_of_not_free b1 jM _ h1b, term_subst_of_not_free c1 jM _ h1c,
          term_subst_of_not_free b2 jM _ h2b, term_subst_of_not_free c2 jM _ h2c]] at h1
  have h2 := allE vM t
    (.imp (betaAt hornQ b1 c1 (.var hornJ) (.var vM))
          (betaAt hornQ b2 c2 (.var hornJ) (.var vM)))
    ⟨betaAt_safe (Or.inr (termBelow_not_mem ht (by omega))),
     betaAt_safe (Or.inr (termBelow_not_mem ht (by omega)))⟩ h1
  rw [show (Form.imp (betaAt hornQ b1 c1 (.var hornJ) (.var vM))
        (betaAt hornQ b2 c2 (.var hornJ) (.var vM))).subst vM t =
      .imp (betaAt hornQ b1 c1 (.var hornJ) t)
           (betaAt hornQ b2 c2 (.var hornJ) t) by
    have ⟨h1b, h1c, _, h2b, h2c⟩ := hMapVars vM (by simp)
    simp [Form.subst, Term.subst, show hornJ ≠ vM by omega, betaAt_subst (show hornQ ≠ vM by omega),
          term_subst_of_not_free b1 vM _ h1b, term_subst_of_not_free c1 vM _ h1c,
          term_subst_of_not_free b2 vM _ h2b, term_subst_of_not_free c2 vM _ h2c]] at h2
  have hbet2 : Prov Δ (betaAt hornQ b2 c2 (.var hornJ) t) := impE h2 hbet1
  refine bExI hornJ i2 (.var hornJ) (betaAt hornQ b2 c2 (.var hornJ) t) hi2J
    (betaAt_safe (Or.inr (by simp [Term.vars]))) hlt2 ?_
  rw [form_subst_self]; exact hbet2

/-- Transfer `hasBefore b1 c1 i1 t` to `hasBefore b2 c2 i2 t` under an `off`-shifted β-copy map. -/
theorem hasBefore_map_shift {Γ : List Form} (jM vM : Nat)
    {b1 c1 len1 i1 b2 c2 off i2 t : Term}
    (hjM : 906 ≤ jM) (hvM : 906 ≤ vM) (hdist : jM ≠ vM)
    (hMapVars : ∀ u ∈ [jM, vM], u ∉ b1.vars ∧ u ∉ c1.vars ∧ u ∉ len1.vars ∧ u ∉ b2.vars ∧ u ∉ c2.vars ∧ u ∉ off.vars)
    (hb2 : TermOutside 800 906 b2) (hc2 : TermOutside 800 906 c2)
    (hoff : TermOutside 800 906 off) (hi2J : hornJ ∉ i2.vars)
    (ht : TermBelow 900 t)
    (hCtxJ : FreshInCtx hornJ Γ)
    (hMap : Prov Γ (.bAll jM len1 (.all vM
      (.imp (betaAt hornQ b1 c1 (.var jM) (.var vM))
            (betaAt hornQ b2 c2 (.add off (.var jM)) (.var vM))))))
    (hle1 : Prov Γ (.le i1 len1)) (hle2 : Prov Γ (.le (.add off i1) i2)) :
    Prov (hasBefore b1 c1 i1 t :: Γ) (hasBefore b2 c2 i2 t) := by
  have hjGoal : hornJ ∉ (hasBefore b2 c2 i2 t).freeVars := not_mem_freeVars_bEx (Or.inl rfl)
  refine bExE hornJ i1 (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl)) hCtxJ) hjGoal assumeHead ?_
  let Δ := Form.lt (.var hornJ) i1 :: betaAt hornQ b1 c1 (.var hornJ) t :: hasBefore b1 c1 i1 t :: Γ
  have hlt1 : Prov Δ (.lt (.var hornJ) i1) := assume (Γ := Δ) (by simp [Δ])
  have hbet1 : Prov Δ (betaAt hornQ b1 c1 (.var hornJ) t) := assume (Γ := Δ) (by simp [Δ])
  have hltLen : Prov Δ (.lt (.var hornJ) len1) :=
    ltLeTransCtx hlt1 (weakHead (weakHead (weakHead hle1)))
  have hlt2 : Prov Δ (.lt (.add off (.var hornJ)) i2) :=
    ltLeTransCtx (addLtAddL off hlt1) (weakHead (weakHead (weakHead hle2)))
  have hMapΔ : Prov Δ _ := weakHead (weakHead (weakHead hMap))
  have h1 := bAllE (Γ := Δ) jM len1 (.var hornJ)
    (.all vM (.imp (betaAt hornQ b1 c1 (.var jM) (.var vM))
                   (betaAt hornQ b2 c2 (.add off (.var jM)) (.var vM))))
    (hMapVars jM (by simp)).2.2.1
    (Or.inr ⟨by simp [Term.vars]; omega,
      ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩)
    hMapΔ hltLen
  rw [show (Form.all vM (.imp (betaAt hornQ b1 c1 (.var jM) (.var vM))
        (betaAt hornQ b2 c2 (.add off (.var jM)) (.var vM)))).subst jM (.var hornJ) =
      .all vM (.imp (betaAt hornQ b1 c1 (.var hornJ) (.var vM))
                    (betaAt hornQ b2 c2 (.add off (.var hornJ)) (.var vM))) by
    have ⟨h1b, h1c, _, h2b, h2c, hof⟩ := hMapVars jM (by simp)
    simp [Form.subst, Term.subst, Ne.symm hdist, betaAt_subst (show hornQ ≠ jM by omega),
          term_subst_of_not_free b1 jM _ h1b, term_subst_of_not_free c1 jM _ h1c,
          term_subst_of_not_free b2 jM _ h2b, term_subst_of_not_free c2 jM _ h2c,
          term_subst_of_not_free off jM _ hof]] at h1
  have h2 := allE vM t
    (.imp (betaAt hornQ b1 c1 (.var hornJ) (.var vM))
          (betaAt hornQ b2 c2 (.add off (.var hornJ)) (.var vM)))
    ⟨betaAt_safe (Or.inr (termBelow_not_mem ht (by omega))),
     betaAt_safe (Or.inr (termBelow_not_mem ht (by omega)))⟩ h1
  rw [show (Form.imp (betaAt hornQ b1 c1 (.var hornJ) (.var vM))
        (betaAt hornQ b2 c2 (.add off (.var hornJ)) (.var vM))).subst vM t =
      .imp (betaAt hornQ b1 c1 (.var hornJ) t)
           (betaAt hornQ b2 c2 (.add off (.var hornJ)) t) by
    have ⟨h1b, h1c, _, h2b, h2c, hof⟩ := hMapVars vM (by simp)
    simp [Form.subst, Term.subst, show hornJ ≠ vM by omega, betaAt_subst (show hornQ ≠ vM by omega),
          term_subst_of_not_free b1 vM _ h1b, term_subst_of_not_free c1 vM _ h1c,
          term_subst_of_not_free b2 vM _ h2b, term_subst_of_not_free c2 vM _ h2c,
          term_subst_of_not_free off vM _ hof]] at h2
  have hbet2 : Prov Δ (betaAt hornQ b2 c2 (.add off (.var hornJ)) t) := impE h2 hbet1
  have hoffQ : hornQ ∉ off.vars := fun hm => by rcases hoff hornQ hm with h | h <;> omega
  have hbt_sub : (betaAt hornQ b2 c2 (.var hornJ) t).subst hornJ (.add off (.var hornJ)) =
      betaAt hornQ b2 c2 (.add off (.var hornJ)) t := by
    have hb2J : hornJ ∉ b2.vars := fun hm => by rcases hb2 hornJ hm with h | h <;> omega
    have hc2J : hornJ ∉ c2.vars := fun hm => by rcases hc2 hornJ hm with h | h <;> omega
    simp [betaAt_subst (show hornQ ≠ hornJ by omega), Term.subst,
          term_subst_of_not_free b2 hornJ _ hb2J, term_subst_of_not_free c2 hornJ _ hc2J,
          term_subst_of_not_free t hornJ _ (termBelow_not_mem ht (by omega))]
  refine bExI hornJ i2 (.add off (.var hornJ)) (betaAt hornQ b2 c2 (.var hornJ) t) hi2J
    (betaAt_safe (Or.inr (by simp [Term.vars, hoffQ]))) hlt2 ?_
  rw [hbt_sub]; exact hbet2

/-- Copy a `hornLedger` of length `l1` from `(b1, c1)` to `(b2, c2)` via an unshifted β-copy map. -/
theorem hornLedger_copy {body : HornBody} (hvBody : body.Valid [])
    (b1 c1 l1 b2 c2 jM vM : Nat)
    (hge : 906 ≤ b1 ∧ 906 ≤ c1 ∧ 906 ≤ l1 ∧ 906 ≤ b2 ∧ 906 ≤ c2 ∧ 906 ≤ jM ∧ 906 ≤ vM)
    (hdist : [b1, c1, l1, b2, c2, jM, vM].Nodup) :
    Prov [hornLedger (.var b1) (.var c1) (.var l1) body,
          .bAll jM (.var l1) (.all vM
            (.imp (betaAt hornQ (.var b1) (.var c1) (.var jM) (.var vM))
                  (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))))]
      (hornLedger (.var b2) (.var c2) (.var l1) body) := by
  let mapF := Form.bAll jM (.var l1) (.all vM
    (.imp (betaAt hornQ (.var b1) (.var c1) (.var jM) (.var vM))
          (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))))
  let led1 := hornLedger (.var b1) (.var c1) (.var l1) body
  have hMapNF : ∀ u, u < 906 → u ∉ mapF.freeVars := fun u hu =>
    not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
      not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)
  have hLedNF : ∀ u, u < 906 → u ∉ led1.freeVars := fun u hu hm => by
    rcases hornLedger_freeVars (.var b1) (.var c1) (.var l1) hvBody u hm with h | h | h <;>
      (simp [Term.vars] at h; omega)
  have hLowCtx : ∀ u, u < 906 → FreshInCtx u [led1, mapF] := fun u hu =>
    freshInCtx_cons (hLedNF u hu) (freshInCtx_cons (hMapNF u hu) (freshInCtx_nil _))
  refine bAllI hornI (.var l1) (hLowCtx hornI (by omega)) ?_
  have hAt := bAllE_self (Γ := [.lt (.var hornI) (.var l1), led1, mapF]) hornI (.var l1)
    (.ex hornV (.and (betaAt hornQ (.var b1) (.var c1) (.var hornI) (.var hornV))
                     (body.eval (hasBefore (.var b1) (.var c1) (.var hornI)))))
    (weakHead assumeHead) assumeHead
  refine exE hornV
    (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (hLowCtx hornV (by omega)))
    (not_mem_freeVars_ex_self hornV _) hAt ?_
  let Δ := Form.and (betaAt hornQ (.var b1) (.var c1) (.var hornI) (.var hornV))
      (body.eval (hasBefore (.var b1) (.var c1) (.var hornI))) ::
      Form.lt (.var hornI) (.var l1) :: led1 :: mapF :: []
  have hDistJM : jM ≠ vM := by simp [List.nodup_cons] at hdist; exact hdist.2.2.2.2.2
  have hJM_ne : jM ≠ b1 ∧ jM ≠ c1 ∧ jM ≠ l1 ∧ jM ≠ b2 ∧ jM ≠ c2 := by
    simp [List.nodup_cons] at hdist; omega
  have hVM_ne : vM ≠ b1 ∧ vM ≠ c1 ∧ vM ≠ l1 ∧ vM ≠ b2 ∧ vM ≠ c2 := by
    simp [List.nodup_cons] at hdist; omega
  have hMapΔ : Prov Δ mapF := assume (Γ := Δ) (by simp [Δ])
  have hltΔ : Prov Δ (.lt (.var hornI) (.var l1)) := assume (Γ := Δ) (by simp [Δ])
  have h1 := bAllE (Γ := Δ) jM (.var l1) (.var hornI)
    (.all vM (.imp (betaAt hornQ (.var b1) (.var c1) (.var jM) (.var vM))
                   (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))))
    (by simp [Term.vars]; omega)
    (Or.inr ⟨by simp [Term.vars]; omega,
      ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩)
    hMapΔ hltΔ
  rw [show (Form.all vM (.imp (betaAt hornQ (.var b1) (.var c1) (.var jM) (.var vM))
        (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM)))).subst jM (.var hornI) =
      .all vM (.imp (betaAt hornQ (.var b1) (.var c1) (.var hornI) (.var vM))
                    (betaAt hornQ (.var b2) (.var c2) (.var hornI) (.var vM))) by
    simp [Form.subst, Term.subst, Ne.symm hDistJM, betaAt_subst (show hornQ ≠ jM by omega),
          Ne.symm hJM_ne.1, Ne.symm hJM_ne.2.1, Ne.symm hJM_ne.2.2.2.1, Ne.symm hJM_ne.2.2.2.2]] at h1
  have h2 := allE vM (.var hornV)
    (.imp (betaAt hornQ (.var b1) (.var c1) (.var hornI) (.var vM))
          (betaAt hornQ (.var b2) (.var c2) (.var hornI) (.var vM)))
    ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩ h1
  rw [show (Form.imp (betaAt hornQ (.var b1) (.var c1) (.var hornI) (.var vM))
        (betaAt hornQ (.var b2) (.var c2) (.var hornI) (.var vM))).subst vM (.var hornV) =
      .imp (betaAt hornQ (.var b1) (.var c1) (.var hornI) (.var hornV))
           (betaAt hornQ (.var b2) (.var c2) (.var hornI) (.var hornV)) by
    simp [Form.subst, Term.subst, show hornI ≠ vM by omega, betaAt_subst (show hornQ ≠ vM by omega),
          Ne.symm hVM_ne.1, Ne.symm hVM_ne.2.1, Ne.symm hVM_ne.2.2.2.1, Ne.symm hVM_ne.2.2.2.2]] at h2
  have hBet2 : Prov Δ (betaAt hornQ (.var b2) (.var c2) (.var hornI) (.var hornV)) :=
    impE h2 (andEL assumeHead)
  have hBody2 : Prov Δ (body.eval (hasBefore (.var b2) (.var c2) (.var hornI))) := by
    have hMono := HornBody.mono (Γ := Δ)
      (H1 := hasBefore (.var b1) (.var c1) (.var hornI))
      (H2 := hasBefore (.var b2) (.var c2) (.var hornI))
      (fun t z hz => by
        rcases hasBefore_freeVars (.var b1) (.var c1) (.var hornI) t z hz with h | h | h | h
        · exact Or.inl h
        · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
        · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
        · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega)))
      (fun Δ' t hsub htBand => by
        have ht : TermBelow 900 t := fun z hz => (htBand z hz).2
        have hBase : Prov [hasBefore (.var b1) (.var c1) (.var hornI) t,
            .lt (.var hornI) (.var l1), mapF]
            (hasBefore (.var b2) (.var c2) (.var hornI) t) :=
          hasBefore_map jM vM (by omega) (by omega) hDistJM
            (by intro u hu; rcases (by simpa using hu : u = jM ∨ u = vM) with rfl | rfl <;>
                  simp [Term.vars, hJM_ne, hVM_ne])
            (by simp [Term.vars]) ht
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
              (freshInCtx_cons (hMapNF hornJ (by omega)) (freshInCtx_nil _)))
            (weakHead assumeHead) (leOfLt assumeHead) (leRefl (.var hornI))
        exact weakSub (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hm
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hm with rfl | hm2
            · exact List.mem_cons_of_mem _ (hsub _ (by simp [Δ]))
            · have heq := List.mem_singleton.mp hm2; subst heq
              exact List.mem_cons_of_mem _ (hsub _ (by simp [Δ]))) hBase)
      HornBody.boundInBand_nil hvBody
      (fun y hy1 hy2 _ => by
        refine freshInCtx_cons (not_mem_freeVars_and
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (fun hm => by
            rcases HornBody.valid_eval_freeVars (P := fun w => w = b1 ∨ w = c1 ∨ w = hornI)
              (fun t w hw => by
                rcases hasBefore_freeVars (.var b1) (.var c1) (.var hornI) t w hw with h | h | h | h
                · exact Or.inl h
                · simp [Term.vars] at h; exact Or.inr (Or.inl h)
                · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
                · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hvBody y hm with rfl | hnil | h
            · omega
            · exact nomatch hnil
            · omega)) ?_
        exact freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (hLowCtx y (by omega)))
    exact cut (andER assumeHead) (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm) hMono)
  exact exI_self hornV _ (andI hBet2 hBody2)

/-- Concatenate two `hornLedger`s into `(b3, c3)` of length `l1 + l2`. -/
theorem hornLedger_concat {body : HornBody} (hvBody : body.Valid [])
    (b1 c1 l1 b2 c2 l2 b3 c3 jM vM dV : Nat)
    (hge : 906 ≤ b1)
    (hlt : b1 < c1 ∧ c1 < l1 ∧ l1 < b2 ∧ b2 < c2 ∧ c2 < l2 ∧ l2 < b3 ∧ b3 < c3 ∧ c3 < jM ∧ jM < vM ∧ vM < dV) :
    Prov [hornLedger (.var b1) (.var c1) (.var l1) body,
          hornLedger (.var b2) (.var c2) (.var l2) body,
          .bAll jM (.var l1) (.all vM
            (.imp (betaAt hornQ (.var b1) (.var c1) (.var jM) (.var vM))
                  (betaAt hornQ (.var b3) (.var c3) (.var jM) (.var vM)))),
          .bAll jM (.var l2) (.all vM
            (.imp (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))
                  (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var jM)) (.var vM))))]
      (hornLedger (.var b3) (.var c3) (.add (.var l1) (.var l2)) body) := by
  let led1 := hornLedger (.var b1) (.var c1) (.var l1) body
  let led2 := hornLedger (.var b2) (.var c2) (.var l2) body
  let map1 := Form.bAll jM (.var l1) (.all vM
    (.imp (betaAt hornQ (.var b1) (.var c1) (.var jM) (.var vM))
          (betaAt hornQ (.var b3) (.var c3) (.var jM) (.var vM))))
  let map2 := Form.bAll jM (.var l2) (.all vM
    (.imp (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))
          (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var jM)) (.var vM))))
  let Γ0 := [led1, led2, map1, map2]
  have hMapNF : ∀ u, u < 906 → u ∉ map1.freeVars ∧ u ∉ map2.freeVars := fun u hu =>
    ⟨not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
      not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩),
     not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
      not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)⟩
  have hLowCtx : ∀ u, u < 906 → FreshInCtx u Γ0 := fun u hu =>
    freshInCtx_cons (fun hm => by rcases hornLedger_freeVars (.var b1) (.var c1) (.var l1) hvBody u hm with h | h | h <;> (simp [Term.vars] at h; omega))
      (freshInCtx_cons (fun hm => by rcases hornLedger_freeVars (.var b2) (.var c2) (.var l2) hvBody u hm with h | h | h <;> (simp [Term.vars] at h; omega))
        (freshInCtx_cons (hMapNF u hu).1 (freshInCtx_cons (hMapNF u hu).2 (freshInCtx_nil _))))
  have hNeD : dV ≠ b1 ∧ dV ≠ c1 ∧ dV ≠ l1 ∧ dV ≠ b2 ∧ dV ≠ c2 ∧ dV ≠ l2 ∧ dV ≠ b3 ∧ dV ≠ c3 ∧ dV ≠ jM ∧ dV ≠ vM := by
    omega
  have hJM_ne : jM ≠ b1 ∧ jM ≠ c1 ∧ jM ≠ l1 ∧ jM ≠ b2 ∧ jM ≠ c2 ∧ jM ≠ l2 ∧ jM ≠ b3 ∧ jM ≠ c3 ∧ jM ≠ vM := by
    omega
  have hVM_ne : vM ≠ b1 ∧ vM ≠ c1 ∧ vM ≠ l1 ∧ vM ≠ b2 ∧ vM ≠ c2 ∧ vM ≠ l2 ∧ vM ≠ b3 ∧ vM ≠ c3 := by
    omega
  refine bAllI hornI (.add (.var l1) (.var l2)) (hLowCtx hornI (by omega)) ?_
  refine leOrGt (.var l1) (.var hornI) ?_ ?_
  · -- Case l1 ≤ hornI: ∃ dV, l1 + dV = hornI, dV < l2
    let ΔA := Form.le (.var l1) (.var hornI) :: Form.lt (.var hornI) (.add (.var l1) (.var l2)) :: Γ0
    have hdFresh : FreshInCtx dV ΔA := by
      refine freshInCtx_cons (by simp [Form.freeVars, Form.le, Term.vars]; omega) ?_
      refine freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) ?_
      refine freshInCtx_cons (fun hm => by rcases hornLedger_freeVars (.var b1) (.var c1) (.var l1) hvBody dV hm with h | h | h <;> (simp [Term.vars] at h; omega)) ?_
      refine freshInCtx_cons (fun hm => by rcases hornLedger_freeVars (.var b2) (.var c2) (.var l2) hvBody dV hm with h | h | h <;> (simp [Term.vars] at h; omega)) ?_
      refine freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)) ?_
      exact freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)) (freshInCtx_nil _)
    have hdGoal : dV ∉ (Form.ex hornV (.and (betaAt hornQ (.var b3) (.var c3) (.var hornI) (.var hornV))
        (body.eval (hasBefore (.var b3) (.var c3) (.var hornI))))).freeVars :=
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (fun hm => by
          rcases HornBody.valid_eval_freeVars (P := fun w => w = b3 ∨ w = c3 ∨ w = hornI)
            (fun t w hw => by
              rcases hasBefore_freeVars (.var b3) (.var c3) (.var hornI) t w hw with h | h | h | h
              · exact Or.inl h
              · simp [Term.vars] at h; exact Or.inr (Or.inl h)
              · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
              · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hvBody dV hm with h | h | h
          · omega
          · exact nomatch h
          · omega)))
    refine exE dV hdFresh hdGoal (subExists (Γ := ΔA) dV (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) assumeHead) ?_
    let ΔB := Form.eq (.add (.var l1) (.var dV)) (.var hornI) :: ΔA
    have hEqD : Prov ΔB (.eq (.add (.var l1) (.var dV)) (.var hornI)) := assumeHead
    have hltSum : Prov ΔB (.lt (.var hornI) (.add (.var l1) (.var l2))) :=
      assume (Γ := ΔB) (by simp [ΔB, ΔA])
    have hdLt2 : Prov ΔB (.lt (.var dV) (.var l2)) :=
      leOrGt (.var l2) (.var dV)
        (botE (negE (ltIrrefl (.add (.var l1) (.var l2)))
          (leLtTransCtx (addLeAddL (.var l1) assumeHead)
            (ltRwL (.add (.var l1) (.var l2)) (eqSymm (weakHead hEqD)) (weakHead hltSum)))))
        assumeHead
    have hLed2B : Prov ΔB led2 := assume (Γ := ΔB) (by simp [ΔB, ΔA, Γ0])
    have hAtD := bAllE (Γ := ΔB) hornI (.var l2) (.var dV)
      (.ex hornV (.and (betaAt hornQ (.var b2) (.var c2) (.var hornI) (.var hornV))
                       (body.eval (hasBefore (.var b2) (.var c2) (.var hornI)))))
      (by simp [Term.vars]; omega)
      (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
          (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hvBody)))
        (termOutside_var_ge (by omega)))
      hLed2B hdLt2
    have hsubD : (Form.ex hornV (.and (betaAt hornQ (.var b2) (.var c2) (.var hornI) (.var hornV))
        (body.eval (hasBefore (.var b2) (.var c2) (.var hornI))))).subst hornI (.var dV) =
        .ex hornV (.and (betaAt hornQ (.var b2) (.var c2) (.var dV) (.var hornV))
                        (body.eval (hasBefore (.var b2) (.var c2) (.var dV)))) := by
      have hev := valid_eval_hasBefore_subst HornBody.boundInBand_nil hvBody
        (.var b2) (.var c2) (.var hornI) (x := hornI) (by omega) (by omega) (by omega) (.var dV)
      simp [Form.ex, Form.and, Form.subst, betaAt_subst (show hornQ ≠ hornI by omega),
            Term.subst, show b2 ≠ hornI by omega, show c2 ≠ hornI by omega, hev]
    rw [hsubD] at hAtD
    have hLowB : ∀ u, u < 906 → u ≠ hornI → FreshInCtx u ΔB := fun u hu hneI =>
      freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
        (freshInCtx_cons (by simp [Form.freeVars, Form.le, Term.vars]; omega)
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (hLowCtx u hu)))
    refine exE hornV (hLowB hornV (by omega) (by omega)) (not_mem_freeVars_ex_self hornV _) hAtD ?_
    let ΔC := Form.and (betaAt hornQ (.var b2) (.var c2) (.var dV) (.var hornV))
      (body.eval (hasBefore (.var b2) (.var c2) (.var dV))) :: ΔB
    have hMap2C : Prov ΔC map2 := assume (Γ := ΔC) (by simp [ΔC, ΔB, ΔA, Γ0])
    have hdLt2C : Prov ΔC (.lt (.var dV) (.var l2)) := weakHead hdLt2
    have hEqDC : Prov ΔC (.eq (.add (.var l1) (.var dV)) (.var hornI)) := weakHead hEqD
    have h1 := bAllE (Γ := ΔC) jM (.var l2) (.var dV)
      (.all vM (.imp (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))
                     (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var jM)) (.var vM))))
      (by simp [Term.vars]; omega)
      (Or.inr ⟨by simp [Term.vars]; omega,
        ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
         betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩)
      hMap2C hdLt2C
    rw [show (Form.all vM (.imp (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))
          (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var jM)) (.var vM)))).subst jM (.var dV) =
        .all vM (.imp (betaAt hornQ (.var b2) (.var c2) (.var dV) (.var vM))
                      (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var dV)) (.var vM))) by
      simp [Form.subst, Term.subst, Ne.symm hJM_ne.2.2.2.2.2.2.2.2, betaAt_subst (show hornQ ≠ jM by omega),
            Ne.symm hJM_ne.2.2.1, Ne.symm hJM_ne.2.2.2.1, Ne.symm hJM_ne.2.2.2.2.1,
            Ne.symm hJM_ne.2.2.2.2.2.2.1, Ne.symm hJM_ne.2.2.2.2.2.2.2.1]] at h1
    have h2 := allE vM (.var hornV)
      (.imp (betaAt hornQ (.var b2) (.var c2) (.var dV) (.var vM))
            (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var dV)) (.var vM)))
      ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩ h1
    rw [show (Form.imp (betaAt hornQ (.var b2) (.var c2) (.var dV) (.var vM))
          (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var dV)) (.var vM))).subst vM (.var hornV) =
        .imp (betaAt hornQ (.var b2) (.var c2) (.var dV) (.var hornV))
             (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var dV)) (.var hornV)) by
      simp [Form.subst, Term.subst, hNeD.2.2.2.2.2.2.2.2.2, betaAt_subst (show hornQ ≠ vM by omega),
            Ne.symm hVM_ne.2.2.1, Ne.symm hVM_ne.2.2.2.1, Ne.symm hVM_ne.2.2.2.2.1,
            Ne.symm hVM_ne.2.2.2.2.2.2.1, Ne.symm hVM_ne.2.2.2.2.2.2.2]] at h2
    have hBet3 : Prov ΔC (betaAt hornQ (.var b3) (.var c3) (.var hornI) (.var hornV)) :=
      beta_congr hornQ (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars])
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]) (by simp [Term.vars])
        (eqRefl (.var b3)) (eqRefl (.var c3)) hEqDC (eqRefl (.var hornV)) (impE h2 (andEL assumeHead))
    have hBody3 : Prov ΔC (body.eval (hasBefore (.var b3) (.var c3) (.var hornI))) := by
      have hMono := HornBody.mono (Γ := ΔC)
        (H1 := hasBefore (.var b2) (.var c2) (.var dV))
        (H2 := hasBefore (.var b3) (.var c3) (.var hornI))
        (fun t z hz => by
          rcases hasBefore_freeVars (.var b2) (.var c2) (.var dV) t z hz with h | h | h | h
          · exact Or.inl h
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega)))
        (fun Δ' t hsub htBand => by
          have ht : TermBelow 900 t := fun z hz => (htBand z hz).2
          have hBase : Prov [hasBefore (.var b2) (.var c2) (.var dV) t,
              .lt (.var dV) (.var l2), .eq (.add (.var l1) (.var dV)) (.var hornI), map2]
              (hasBefore (.var b3) (.var c3) (.var hornI) t) :=
            hasBefore_map_shift jM vM (by omega) (by omega) hJM_ne.2.2.2.2.2.2.2.2
              (by intro u hu; rcases (by simpa using hu : u = jM ∨ u = vM) with rfl | rfl <;>
                    simp [Term.vars, hJM_ne, hVM_ne])
              (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega))
              (termOutside_var_ge (by omega)) (by simp [Term.vars]) ht
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                  (freshInCtx_cons (hMapNF hornJ (by omega)).2 (freshInCtx_nil _))))
              (weakHead (weakHead assumeHead))
              (leOfLt assumeHead) (leOfEq (weakHead assumeHead))
          exact cut (weakSub (fun f hf => List.mem_cons_of_mem _ (hsub f hf)) hdLt2C)
            (weakSub (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hm1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hm1 with rfl | hm2
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hm2 with rfl | hm3
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub _ (by simp [ΔC, ΔB])))
                  · have heq := List.mem_singleton.mp hm3; subst heq
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub _ (by simp [ΔC, ΔB, ΔA, Γ0])))) hBase))
        HornBody.boundInBand_nil hvBody
        (fun y hy1 hy2 _ =>
          freshInCtx_cons (not_mem_freeVars_and
            (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
              (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (fun hm => by
              rcases HornBody.valid_eval_freeVars (P := fun w => w = b2 ∨ w = c2 ∨ w = dV)
                (fun t w hw => by
                  rcases hasBefore_freeVars (.var b2) (.var c2) (.var dV) t w hw with h | h | h | h
                  · exact Or.inl h
                  · simp [Term.vars] at h; exact Or.inr (Or.inl h)
                  · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
                  · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hvBody y hm with rfl | hnil | h
              · omega
              · exact nomatch hnil
              · omega)) (hLowB y (by omega) (by omega)))
      exact cut (andER assumeHead) (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hm) hMono)
    exact exI_self hornV _ (andI hBet3 hBody3)
  · -- Case hornI < l1: delegate directly to `hornLedger_copy`!
    have hDistCopy : [b1, c1, l1, b3, c3, jM, vM].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega⟩, by omega, ⟨not_false, List.nodup_nil⟩⟩
    have hCopy : Prov (Form.lt (.var hornI) (.var l1) :: Form.lt (.var hornI) (.add (.var l1) (.var l2)) :: Γ0)
        (hornLedger (.var b3) (.var c3) (.var l1) body) :=
      weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [Γ0, led1]))
        · have heq := List.mem_singleton.mp hm; subst heq
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [Γ0, map1])))
        (hornLedger_copy hvBody b1 c1 l1 b3 c3 jM vM (by omega) hDistCopy)
    exact bAllE_self hornI (.var l1)
      (.ex hornV (.and (betaAt hornQ (.var b3) (.var c3) (.var hornI) (.var hornV))
                       (body.eval (hasBefore (.var b3) (.var c3) (.var hornI)))))
      hCopy assumeHead

/-- Helper for `horn_intro`: lift `sub.eval (hornDerivable body)` to a valid ledger
    `(wB, wC, wL)` justifying `sub.eval (hasBefore wB wC wL)`. -/
theorem horn_intro_aux {body : HornBody} (hvBody : body.Valid []) :
    ∀ {bound : List Nat} {sub : HornBody},
      HornBody.BoundInBand bound → sub.Valid bound →
      ∀ (wB wC wL : Nat), 910 ≤ wB → 910 ≤ wC → 910 ≤ wL →
        wB ≠ wC → wB ≠ wL → wC ≠ wL →
      Prov [sub.eval (hornDerivable body)]
        (.ex wB (.ex wC (.ex wL (.and
          (hornLedger (.var wB) (.var wC) (.var wL) body)
          (sub.eval (hasBefore (.var wB) (.var wC) (.var wL))))))) := by
  intro bound sub hb hv
  induction sub generalizing bound with
  | pure f =>
    intro wB wC wL hwB hwC hwL hBC hBL hCL
    have hnf : ∀ u, 906 ≤ u → u ∉ f.freeVars := fun u hu hm => by
      rcases hv.2 u hm with rfl | hbd
      · omega
      · have := (hb u hbd).2; omega
    have hLed0 : Prov [f] (hornLedger .zero .zero .zero body) :=
      bAllI hornI .zero (freshInCtx_cons (fun hm => by
        rcases hv.2 hornI hm with h | h; omega; have := (hb hornI h).2; omega) (freshInCtx_nil _))
        (botE (negE (ltZeroCtx (.var hornI)) assumeHead))
    refine exI wB .zero (.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body) f)))
      (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_zero _ _),
         safe_of_boundIn_outside hv.1 (termOutside_zero _ _)⟩⟩⟩) ?_
    rw [show (Form.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body) f))).subst wB .zero =
        .ex wC (.ex wL (.and (hornLedger .zero (.var wC) (.var wL) body) f)) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hBC, Ne.symm hBL,
            hornLedger_subst hvBody _ _ _ (x := wB) (Or.inr (Or.inr (Or.inr (by omega)))),
            form_subst_of_not_free f wB .zero (hnf wB (by omega))]]
    refine exI wC .zero (.ex wL (.and (hornLedger .zero (.var wC) (.var wL) body) f))
      (Or.inr ⟨by simp [Term.vars],
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_zero _ _),
         safe_of_boundIn_outside hv.1 (termOutside_zero _ _)⟩⟩) ?_
    rw [show (Form.ex wL (.and (hornLedger .zero (.var wC) (.var wL) body) f)).subst wC .zero =
        .ex wL (.and (hornLedger .zero .zero (.var wL) body) f) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hCL,
            hornLedger_subst hvBody _ _ _ (x := wC) (Or.inr (Or.inr (Or.inr (by omega)))),
            form_subst_of_not_free f wC .zero (hnf wC (by omega))]]
    refine exI wL .zero (.and (hornLedger .zero .zero (.var wL) body) f)
      ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_zero _ _),
       safe_of_boundIn_outside hv.1 (termOutside_zero _ _)⟩ ?_
    rw [show (Form.and (hornLedger .zero .zero (.var wL) body) f).subst wL .zero =
        .and (hornLedger .zero .zero .zero body) f by
      simp [Form.and, Form.subst, Term.subst,
            hornLedger_subst hvBody _ _ _ (x := wL) (Or.inr (Or.inr (Or.inr (by omega)))),
            form_subst_of_not_free f wL .zero (hnf wL (by omega))]]
    exact andI hLed0 assumeHead
  | req t =>
    intro wB wC wL hwB hwC hwL hBC hBL hCL
    have ht900 : TermBelow 900 t := fun z hz => by
      rcases hv z hz with rfl | hbd; omega; exact Nat.lt_trans (hb z hbd).2 (by omega)
    let base := max (max wB wC) wL + 1
    let uB := base; let uC := base + 1; let uL := base + 2
    have hunp := hornDerivable_unpack hvBody uB uC uL t
      (by omega) (by omega)
      (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> exact termBelow_not_mem ht900 (by omega))
      (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> exact termBelow_not_mem ht900 (by omega))
      (by intro u hu; refine freshInCtx_cons (hornDerivable_not_free hvBody ?_) (freshInCtx_nil _)
          simp at hu; rcases hu with rfl | rfl | rfl <;> exact termBelow_not_mem ht900 (by omega))
      assumeHead
    let goal := Form.ex wB (.ex wC (.ex wL (.and
      (hornLedger (.var wB) (.var wC) (.var wL) body)
      (hasBefore (.var wB) (.var wC) (.var wL) t))))
    have huF : ∀ k, FreshInCtx (base + k) [hornDerivable body t] ∧ (base + k) ∉ goal.freeVars := by
      intro k
      refine ⟨freshInCtx_cons (hornDerivable_not_free hvBody (termBelow_not_mem ht900 (by omega))) (freshInCtx_nil _), ?_⟩
      intro hm
      simp only [goal, Form.ex, Form.and, Form.freeVars, List.mem_filter,
        List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨h1 | h2, _⟩, _⟩, _⟩
      · rcases hornLedger_freeVars (.var wB) (.var wC) (.var wL) hvBody (base + k) h1 with h | h | h <;>
          (simp [Term.vars] at h; omega)
      · rcases hasBefore_freeVars (.var wB) (.var wC) (.var wL) t (base + k) h2 with h | h | h | h
        · exact termBelow_not_mem ht900 (by omega) h
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
    refine exE3 uB uC uL (huF 0).1 (huF 1).1 (huF 2).1 (huF 0).2 (huF 1).2 (huF 2).2 hunp ?_
    refine exI wB (.var uB) (.ex wC (.ex wL (.and
        (hornLedger (.var wB) (.var wC) (.var wL) body)
        (hasBefore (.var wB) (.var wC) (.var wL) t))))
      (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (hasBefore_boundIn _ _ _ _) (termOutside_var_ge (by omega))⟩⟩⟩) ?_
    rw [show (Form.ex wC (.ex wL (.and
          (hornLedger (.var wB) (.var wC) (.var wL) body)
          (hasBefore (.var wB) (.var wC) (.var wL) t)))).subst wB (.var uB) =
        .ex wC (.ex wL (.and
          (hornLedger (.var uB) (.var wC) (.var wL) body)
          (hasBefore (.var uB) (.var wC) (.var wL) t))) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hBC, Ne.symm hBL,
            hornLedger_subst hvBody _ _ _ (x := wB) (Or.inr (Or.inr (Or.inr (by omega)))),
            hasBefore_subst _ _ _ _ wB (.var uB) (by omega) (by omega),
            term_subst_of_not_free t wB (.var uB) (termBelow_not_mem ht900 (by omega))]]
    refine exI wC (.var uC) (.ex wL (.and
        (hornLedger (.var uB) (.var wC) (.var wL) body)
        (hasBefore (.var uB) (.var wC) (.var wL) t)))
      (Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (hasBefore_boundIn _ _ _ _) (termOutside_var_ge (by omega))⟩⟩) ?_
    rw [show (Form.ex wL (.and
          (hornLedger (.var uB) (.var wC) (.var wL) body)
          (hasBefore (.var uB) (.var wC) (.var wL) t))).subst wC (.var uC) =
        .ex wL (.and
          (hornLedger (.var uB) (.var uC) (.var wL) body)
          (hasBefore (.var uB) (.var uC) (.var wL) t)) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hCL, show uB ≠ wC by omega,
            hornLedger_subst hvBody _ _ _ (x := wC) (Or.inr (Or.inr (Or.inr (by omega)))),
            hasBefore_subst _ _ _ _ wC (.var uC) (by omega) (by omega),
            term_subst_of_not_free t wC (.var uC) (termBelow_not_mem ht900 (by omega))]]
    refine exI wL (.succ (.var uL)) (.and
        (hornLedger (.var uB) (.var uC) (.var wL) body)
        (hasBefore (.var uB) (.var uC) (.var wL) t))
      ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_succ (termOutside_var_ge (by omega))),
       safe_of_boundIn_outside (hasBefore_boundIn _ _ _ _) (termOutside_succ (termOutside_var_ge (by omega)))⟩ ?_
    rw [show (Form.and
          (hornLedger (.var uB) (.var uC) (.var wL) body)
          (hasBefore (.var uB) (.var uC) (.var wL) t)).subst wL (.succ (.var uL)) =
        .and (hornLedger (.var uB) (.var uC) (.succ (.var uL)) body)
             (hasBefore (.var uB) (.var uC) (.succ (.var uL)) t) by
      simp [Form.and, Form.subst, Term.subst, show uB ≠ wL by omega, show uC ≠ wL by omega,
            hornLedger_subst hvBody _ _ _ (x := wL) (Or.inr (Or.inr (Or.inr (by omega)))),
            hasBefore_subst _ _ _ _ wL (.succ (.var uL)) (by omega) (by omega),
            term_subst_of_not_free t wL (.succ (.var uL)) (termBelow_not_mem ht900 (by omega))]]
    refine andI (andEL assumeHead) ?_
    refine bExI hornJ (.succ (.var uL)) (.var uL) (betaAt hornQ (.var uB) (.var uC) (.var hornJ) t)
      (by simp [Term.vars]; omega) (betaAt_safe (Or.inr (by simp [Term.vars]; omega)))
      (ltSuccSelf (.var uL)) ?_
    rw [show (betaAt hornQ (.var uB) (.var uC) (.var hornJ) t).subst hornJ (.var uL) =
        betaAt hornQ (.var uB) (.var uC) (.var uL) t by
      simp [betaAt_subst (show hornQ ≠ hornJ by omega), Term.subst,
            show uB ≠ hornJ by omega, show uC ≠ hornJ by omega,
            term_subst_of_not_free t hornJ (.var uL) (termBelow_not_mem ht900 (by omega))]]
    exact andER assumeHead
  | or a b iha ihb =>
    intro wB wC wL hwB hwC hwL hBC hBL hCL
    let goal := Form.ex wB (.ex wC (.ex wL (.and
      (hornLedger (.var wB) (.var wC) (.var wL) body)
      (.or (a.eval (hasBefore (.var wB) (.var wC) (.var wL)))
           (b.eval (hasBefore (.var wB) (.var wC) (.var wL)))))))
    let base := max (max wB wC) wL + 1
    let uB := base; let uC := base + 1; let uL := base + 2
    have hNotInEv : ∀ (s : HornBody) (hs : s.Valid bound) (u : Nat), 906 ≤ u →
        u ∉ (s.eval (hornDerivable body)).freeVars := fun s hs u hu hm => by
      rcases HornBody.valid_eval_freeVars (P := fun _ => False)
          (fun t w hw => Or.inl (hornDerivable_freeVars hvBody t w hw)) hs u hm with rfl | hbd | hf
      · omega
      · have := (hb u hbd).2; omega
      · exact hf
    have huGoal : ∀ k, (base + k) ∉ goal.freeVars := fun k hm => by
      simp only [goal, Form.ex, Form.and, Form.or, Form.freeVars, List.mem_filter,
        List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨h1 | (h2 | h3), _⟩, _⟩, _⟩
      · rcases hornLedger_freeVars (.var wB) (.var wC) (.var wL) hvBody (base + k) h1 with h | h | h <;>
          (simp [Term.vars] at h; omega)
      · rcases HornBody.valid_eval_freeVars (P := fun w => w = wB ∨ w = wC ∨ w = wL)
          (fun t w hw => by
            rcases hasBefore_freeVars (.var wB) (.var wC) (.var wL) t w hw with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inl h)
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv.1 (base + k) h2 with h | hbd | h
        · omega
        · have := (hb (base + k) hbd).2; omega
        · omega
      · rcases HornBody.valid_eval_freeVars (P := fun w => w = wB ∨ w = wC ∨ w = wL)
          (fun t w hw => by
            rcases hasBefore_freeVars (.var wB) (.var wC) (.var wL) t w hw with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inl h)
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv.2 (base + k) h3 with h | hbd | h
        · omega
        · have := (hb (base + k) hbd).2; omega
        · omega
    refine orE assumeHead ?_ ?_
    · have hA : Prov [a.eval (hornDerivable body), .or (a.eval (hornDerivable body)) (b.eval (hornDerivable body))] _ :=
        weakSub (fun f hf => by
          have := List.mem_singleton.mp hf; subst this; exact List.mem_cons_self)
          (iha hb hv.1 uB uC uL (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      have hFA : ∀ k, FreshInCtx (base + k) [a.eval (hornDerivable body),
          .or (a.eval (hornDerivable body)) (b.eval (hornDerivable body))] := fun k =>
        freshInCtx_cons (hNotInEv a hv.1 (base + k) (by omega))
          (freshInCtx_cons (not_mem_freeVars_or (hNotInEv a hv.1 (base + k) (by omega))
            (hNotInEv b hv.2 (base + k) (by omega))) (freshInCtx_nil _))
      refine exE3 uB uC uL (hFA 0) (hFA 1) (hFA 2) (huGoal 0) (huGoal 1) (huGoal 2) hA ?_
      refine exI wB (.var uB) (.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
          (.or (a.eval (hasBefore (.var wB) (.var wC) (.var wL))) (b.eval (hasBefore (.var wB) (.var wC) (.var wL)))))))
        (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
           safe_of_boundIn_outside (allBoundIn_or
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩⟩⟩) ?_
      rw [show (Form.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
            (.or (a.eval (hasBefore (.var wB) (.var wC) (.var wL))) (b.eval (hasBefore (.var wB) (.var wC) (.var wL))))))).subst wB (.var uB) =
          .ex wC (.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var wC) (.var wL))) (b.eval (hasBefore (.var uB) (.var wC) (.var wL)))))) by
        simp [Form.ex, Form.and, Form.or, Form.subst, Term.subst, Ne.symm hBC, Ne.symm hBL,
              hornLedger_subst hvBody _ _ _ (x := wB) (Or.inr (Or.inr (Or.inr (by omega)))),
              valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wB) (by omega) (by omega) (by omega),
              valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wB) (by omega) (by omega) (by omega)]]
      refine exI wC (.var uC) (.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
          (.or (a.eval (hasBefore (.var uB) (.var wC) (.var wL))) (b.eval (hasBefore (.var uB) (.var wC) (.var wL))))))
        (Or.inr ⟨by simp [Term.vars]; omega,
          ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
           safe_of_boundIn_outside (allBoundIn_or
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩⟩) ?_
      rw [show (Form.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var wC) (.var wL))) (b.eval (hasBefore (.var uB) (.var wC) (.var wL)))))).subst wC (.var uC) =
          .ex wL (.and (hornLedger (.var uB) (.var uC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var uC) (.var wL))) (b.eval (hasBefore (.var uB) (.var uC) (.var wL))))) by
        simp [Form.ex, Form.and, Form.or, Form.subst, Term.subst, Ne.symm hCL, show uB ≠ wC by omega,
              hornLedger_subst hvBody _ _ _ (x := wC) (Or.inr (Or.inr (Or.inr (by omega)))),
              valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wC) (by omega) (by omega) (by omega),
              valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wC) (by omega) (by omega) (by omega)]]
      refine exI wL (.var uL) (.and (hornLedger (.var uB) (.var uC) (.var wL) body)
          (.or (a.eval (hasBefore (.var uB) (.var uC) (.var wL))) (b.eval (hasBefore (.var uB) (.var uC) (.var wL)))))
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (allBoundIn_or
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩ ?_
      rw [show (Form.and (hornLedger (.var uB) (.var uC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var uC) (.var wL))) (b.eval (hasBefore (.var uB) (.var uC) (.var wL))))).subst wL (.var uL) =
          .and (hornLedger (.var uB) (.var uC) (.var uL) body)
            (.or (a.eval (hasBefore (.var uB) (.var uC) (.var uL))) (b.eval (hasBefore (.var uB) (.var uC) (.var uL)))) by
        simp [Form.and, Form.or, Form.subst, Term.subst, show uB ≠ wL by omega, show uC ≠ wL by omega,
              hornLedger_subst hvBody _ _ _ (x := wL) (Or.inr (Or.inr (Or.inr (by omega)))),
              valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wL) (by omega) (by omega) (by omega),
              valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wL) (by omega) (by omega) (by omega)]]
      exact andI (andEL assumeHead) (orIL (andER assumeHead))
    · have hB : Prov [b.eval (hornDerivable body), .or (a.eval (hornDerivable body)) (b.eval (hornDerivable body))] _ :=
        weakSub (fun f hf => by
          have := List.mem_singleton.mp hf; subst this; exact List.mem_cons_self)
          (ihb hb hv.2 uB uC uL (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      have hFB : ∀ k, FreshInCtx (base + k) [b.eval (hornDerivable body),
          .or (a.eval (hornDerivable body)) (b.eval (hornDerivable body))] := fun k =>
        freshInCtx_cons (hNotInEv b hv.2 (base + k) (by omega))
          (freshInCtx_cons (not_mem_freeVars_or (hNotInEv a hv.1 (base + k) (by omega))
            (hNotInEv b hv.2 (base + k) (by omega))) (freshInCtx_nil _))
      refine exE3 uB uC uL (hFB 0) (hFB 1) (hFB 2) (huGoal 0) (huGoal 1) (huGoal 2) hB ?_
      refine exI wB (.var uB) (.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
          (.or (a.eval (hasBefore (.var wB) (.var wC) (.var wL))) (b.eval (hasBefore (.var wB) (.var wC) (.var wL)))))))
        (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
           safe_of_boundIn_outside (allBoundIn_or
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩⟩⟩) ?_
      rw [show (Form.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
            (.or (a.eval (hasBefore (.var wB) (.var wC) (.var wL))) (b.eval (hasBefore (.var wB) (.var wC) (.var wL))))))).subst wB (.var uB) =
          .ex wC (.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var wC) (.var wL))) (b.eval (hasBefore (.var uB) (.var wC) (.var wL)))))) by
        simp [Form.ex, Form.and, Form.or, Form.subst, Term.subst, Ne.symm hBC, Ne.symm hBL,
              hornLedger_subst hvBody _ _ _ (x := wB) (Or.inr (Or.inr (Or.inr (by omega)))),
              valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wB) (by omega) (by omega) (by omega),
              valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wB) (by omega) (by omega) (by omega)]]
      refine exI wC (.var uC) (.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
          (.or (a.eval (hasBefore (.var uB) (.var wC) (.var wL))) (b.eval (hasBefore (.var uB) (.var wC) (.var wL))))))
        (Or.inr ⟨by simp [Term.vars]; omega,
          ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
           safe_of_boundIn_outside (allBoundIn_or
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
             (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩⟩) ?_
      rw [show (Form.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var wC) (.var wL))) (b.eval (hasBefore (.var uB) (.var wC) (.var wL)))))).subst wC (.var uC) =
          .ex wL (.and (hornLedger (.var uB) (.var uC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var uC) (.var wL))) (b.eval (hasBefore (.var uB) (.var uC) (.var wL))))) by
        simp [Form.ex, Form.and, Form.or, Form.subst, Term.subst, Ne.symm hCL, show uB ≠ wC by omega,
              hornLedger_subst hvBody _ _ _ (x := wC) (Or.inr (Or.inr (Or.inr (by omega)))),
              valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wC) (by omega) (by omega) (by omega),
              valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wC) (by omega) (by omega) (by omega)]]
      refine exI wL (.var uL) (.and (hornLedger (.var uB) (.var uC) (.var wL) body)
          (.or (a.eval (hasBefore (.var uB) (.var uC) (.var wL))) (b.eval (hasBefore (.var uB) (.var uC) (.var wL)))))
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (allBoundIn_or
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩ ?_
      rw [show (Form.and (hornLedger (.var uB) (.var uC) (.var wL) body)
            (.or (a.eval (hasBefore (.var uB) (.var uC) (.var wL))) (b.eval (hasBefore (.var uB) (.var uC) (.var wL))))).subst wL (.var uL) =
          .and (hornLedger (.var uB) (.var uC) (.var uL) body)
            (.or (a.eval (hasBefore (.var uB) (.var uC) (.var uL))) (b.eval (hasBefore (.var uB) (.var uC) (.var uL)))) by
        simp [Form.and, Form.or, Form.subst, Term.subst, show uB ≠ wL by omega, show uC ≠ wL by omega,
              hornLedger_subst hvBody _ _ _ (x := wL) (Or.inr (Or.inr (Or.inr (by omega)))),
              valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wL) (by omega) (by omega) (by omega),
              valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wL) (by omega) (by omega) (by omega)]]
      exact andI (andEL assumeHead) (orIR (andER assumeHead))
  | ex x s ih =>
    intro wB wC wL hwB hwC hwL hBC hBL hCL
    have hxlo := hv.1; have hxhi := hv.2.1; have hxnb := hv.2.2.1; have hvs := hv.2.2.2
    let goal := Form.ex wB (.ex wC (.ex wL (.and
      (hornLedger (.var wB) (.var wC) (.var wL) body)
      (.ex x (s.eval (hasBefore (.var wB) (.var wC) (.var wL)))))))
    have hxGoal : x ∉ goal.freeVars := by
      intro hm
      simp only [goal, Form.ex, Form.and, Form.freeVars, List.mem_filter,
        List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨h1 | ⟨_, hxne⟩, _⟩, _⟩, _⟩
      · rcases hornLedger_freeVars (.var wB) (.var wC) (.var wL) hvBody x h1 with h | h | h <;>
          (simp [Term.vars] at h; omega)
      · exact hxne trivial
    refine exE x (freshInCtx_cons (not_mem_freeVars_ex_self x _) (freshInCtx_nil _)) hxGoal assumeHead ?_
    let base := max (max wB wC) wL + 1
    let uB := base; let uC := base + 1; let uL := base + 2
    have hS : Prov [s.eval (hornDerivable body), .ex x (s.eval (hornDerivable body))] _ :=
      weakSub (fun f hf => by
        have := List.mem_singleton.mp hf; subst this; exact List.mem_cons_self)
        (ih (HornBody.boundInBand_cons hxlo hxhi hb) hvs uB uC uL
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hNotS : ∀ k, (base + k) ∉ (s.eval (hornDerivable body)).freeVars := fun k hm => by
      rcases HornBody.valid_eval_freeVars (P := fun _ => False)
          (fun t w hw => Or.inl (hornDerivable_freeVars hvBody t w hw)) hvs (base + k) hm with h | hbd | hf
      · omega
      · rcases List.mem_cons.mp hbd with h | hbd2
        · omega
        · have := (hb (base + k) hbd2).2; omega
      · exact hf
    have huF : ∀ k, FreshInCtx (base + k)
        [s.eval (hornDerivable body), .ex x (s.eval (hornDerivable body))] ∧ (base + k) ∉ goal.freeVars := by
      intro k
      refine ⟨freshInCtx_cons (hNotS k)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNotS k))) (freshInCtx_nil _)), ?_⟩
      intro hm
      simp only [goal, Form.ex, Form.and, Form.freeVars, List.mem_filter,
        List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨h1 | ⟨h2, _⟩, _⟩, _⟩, _⟩
      · rcases hornLedger_freeVars (.var wB) (.var wC) (.var wL) hvBody (base + k) h1 with h | h | h <;>
          (simp [Term.vars] at h; omega)
      · rcases HornBody.valid_eval_freeVars (P := fun w => w = wB ∨ w = wC ∨ w = wL)
          (fun t w hw => by
            rcases hasBefore_freeVars (.var wB) (.var wC) (.var wL) t w hw with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inl h)
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hvs (base + k) h2 with h | hbd | h
        · omega
        · rcases List.mem_cons.mp hbd with h | hbd2
          · omega
          · have := (hb (base + k) hbd2).2; omega
        · omega
    refine exE3 uB uC uL (huF 0).1 (huF 1).1 (huF 2).1 (huF 0).2 (huF 1).2 (huF 2).2 hS ?_
    refine exI wB (.var uB) (.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
        (.ex x (s.eval (hasBefore (.var wB) (.var wC) (.var wL)))))))
      (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (allBoundIn_ex hxlo (by omega)
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hvs)) (termOutside_var_ge (by omega))⟩⟩⟩) ?_
    rw [show (Form.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
          (.ex x (s.eval (hasBefore (.var wB) (.var wC) (.var wL))))))).subst wB (.var uB) =
        .ex wC (.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
          (.ex x (s.eval (hasBefore (.var uB) (.var wC) (.var wL)))))) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hBC, Ne.symm hBL, show x ≠ wB by omega,
            hornLedger_subst hvBody _ _ _ (x := wB) (Or.inr (Or.inr (Or.inr (by omega)))),
            valid_eval_hasBefore_subst (HornBody.boundInBand_cons hxlo hxhi hb) hvs _ _ _ (x := wB) (by omega) (by omega) (by omega)]]
    refine exI wC (.var uC) (.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
        (.ex x (s.eval (hasBefore (.var uB) (.var wC) (.var wL))))))
      (Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (allBoundIn_ex hxlo (by omega)
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hvs)) (termOutside_var_ge (by omega))⟩⟩) ?_
    rw [show (Form.ex wL (.and (hornLedger (.var uB) (.var wC) (.var wL) body)
          (.ex x (s.eval (hasBefore (.var uB) (.var wC) (.var wL)))))).subst wC (.var uC) =
        .ex wL (.and (hornLedger (.var uB) (.var uC) (.var wL) body)
          (.ex x (s.eval (hasBefore (.var uB) (.var uC) (.var wL))))) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hCL, show uB ≠ wC by omega, show x ≠ wC by omega,
            hornLedger_subst hvBody _ _ _ (x := wC) (Or.inr (Or.inr (Or.inr (by omega)))),
            valid_eval_hasBefore_subst (HornBody.boundInBand_cons hxlo hxhi hb) hvs _ _ _ (x := wC) (by omega) (by omega) (by omega)]]
    refine exI wL (.var uL) (.and (hornLedger (.var uB) (.var uC) (.var wL) body)
        (.ex x (s.eval (hasBefore (.var uB) (.var uC) (.var wL)))))
      ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
       safe_of_boundIn_outside (allBoundIn_ex hxlo (by omega)
         (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hvs)) (termOutside_var_ge (by omega))⟩ ?_
    rw [show (Form.and (hornLedger (.var uB) (.var uC) (.var wL) body)
          (.ex x (s.eval (hasBefore (.var uB) (.var uC) (.var wL))))).subst wL (.var uL) =
        .and (hornLedger (.var uB) (.var uC) (.var uL) body)
          (.ex x (s.eval (hasBefore (.var uB) (.var uC) (.var uL)))) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, show uB ≠ wL by omega, show uC ≠ wL by omega, show x ≠ wL by omega,
            hornLedger_subst hvBody _ _ _ (x := wL) (Or.inr (Or.inr (Or.inr (by omega)))),
            valid_eval_hasBefore_subst (HornBody.boundInBand_cons hxlo hxhi hb) hvs _ _ _ (x := wL) (by omega) (by omega) (by omega)]]
    exact andI (andEL assumeHead) (exI_self x _ (andER assumeHead))
  | and a b iha ihb =>
    intro wB wC wL hwB hwC hwL hBC hBL hCL
    let base := max (max wB wC) wL + 1
    let b1 := base; let c1 := base + 1; let l1 := base + 2
    let b2 := base + 3; let c2 := base + 4; let l2 := base + 5
    let b3 := base + 6; let c3 := base + 7
    let jM := base + 8; let vM := base + 9; let dV := base + 10
    let goal := Form.ex wB (.ex wC (.ex wL (.and
      (hornLedger (.var wB) (.var wC) (.var wL) body)
      (.and (a.eval (hasBefore (.var wB) (.var wC) (.var wL)))
            (b.eval (hasBefore (.var wB) (.var wC) (.var wL)))))))
    have hNotInEv : ∀ (s : HornBody) (hs : s.Valid bound) (u : Nat), 906 ≤ u →
        u ∉ (s.eval (hornDerivable body)).freeVars := fun s hs u hu hm => by
      rcases HornBody.valid_eval_freeVars (P := fun _ => False)
          (fun t w hw => Or.inl (hornDerivable_freeVars hvBody t w hw)) hs u hm with rfl | hbd | hf
      · omega
      · have := (hb u hbd).2; omega
      · exact hf
    have hNotInHB : ∀ (s : HornBody) (hs : s.Valid bound) (xb xc xl u : Nat),
        906 ≤ u → u ≠ xb → u ≠ xc → u ≠ xl →
        u ∉ (s.eval (hasBefore (.var xb) (.var xc) (.var xl))).freeVars := by
      intro s hs xb xc xl u hu h1 h2 h3 hm
      rcases HornBody.valid_eval_freeVars (P := fun w => w = xb ∨ w = xc ∨ w = xl)
        (fun t w hw => by
          rcases hasBefore_freeVars (.var xb) (.var xc) (.var xl) t w hw with h | h | h | h
          · exact Or.inl h
          · simp [Term.vars] at h; exact Or.inr (Or.inl h)
          · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hs u hm with rfl | hbd | h
      · omega
      · have := (hb u hbd).2; omega
      · rcases h with rfl | rfl | rfl <;> contradiction
    have hNotInLed : ∀ (xb xc xl u : Nat), u ≠ xb → u ≠ xc → u ≠ xl →
        u ∉ (hornLedger (.var xb) (.var xc) (.var xl) body).freeVars := fun xb xc xl u h1 h2 h3 hm => by
      rcases hornLedger_freeVars (.var xb) (.var xc) (.var xl) hvBody u hm with h | h | h <;>
        (simp [Term.vars] at h; omega)
    have hNotInGoal : ∀ k, (base + k) ∉ goal.freeVars := fun k hm => by
      simp only [goal, Form.ex, Form.and, Form.freeVars, List.mem_filter,
        List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨h1 | (h2 | h3), _⟩, _⟩, _⟩
      · exact hNotInLed wB wC wL (base + k) (by omega) (by omega) (by omega) h1
      · exact hNotInHB a hv.1 wB wC wL (base + k) (by omega) (by omega) (by omega) (by omega) h2
      · exact hNotInHB b hv.2 wB wC wL (base + k) (by omega) (by omega) (by omega) (by omega) h3
    have hA : Prov [Form.and (a.eval (hornDerivable body)) (b.eval (hornDerivable body))]
        (.ex b1 (.ex c1 (.ex l1 (.and (hornLedger (.var b1) (.var c1) (.var l1) body)
                                      (a.eval (hasBefore (.var b1) (.var c1) (.var l1))))))) :=
      cut (andEL assumeHead) (weakSub (fun f hf => by
        have := List.mem_singleton.mp hf; subst this; exact List.mem_cons_self)
        (iha hb hv.1 b1 c1 l1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have hF0 : ∀ k, FreshInCtx (base + k) [Form.and (a.eval (hornDerivable body)) (b.eval (hornDerivable body))] :=
      fun k => freshInCtx_cons (not_mem_freeVars_and (hNotInEv a hv.1 (base + k) (by omega))
        (hNotInEv b hv.2 (base + k) (by omega))) (freshInCtx_nil _)
    refine exE3 b1 c1 l1 (hF0 0) (hF0 1) (hF0 2) (hNotInGoal 0) (hNotInGoal 1) (hNotInGoal 2) hA ?_
    let f1 := Form.and (hornLedger (.var b1) (.var c1) (.var l1) body) (a.eval (hasBefore (.var b1) (.var c1) (.var l1)))
    have hB : Prov [f1, Form.and (a.eval (hornDerivable body)) (b.eval (hornDerivable body))]
        (.ex b2 (.ex c2 (.ex l2 (.and (hornLedger (.var b2) (.var c2) (.var l2) body)
                                      (b.eval (hasBefore (.var b2) (.var c2) (.var l2))))))) :=
      cut (andER (weakHead assumeHead)) (weakSub (fun f hf => by
        have := List.mem_singleton.mp hf; subst this; exact List.mem_cons_self)
        (ihb hb hv.2 b2 c2 l2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have hF1 : ∀ k, 3 ≤ k → FreshInCtx (base + k)
        [f1, Form.and (a.eval (hornDerivable body)) (b.eval (hornDerivable body))] := fun k hk =>
      freshInCtx_cons (not_mem_freeVars_and
        (hNotInLed b1 c1 l1 (base + k) (by omega) (by omega) (by omega))
        (hNotInHB a hv.1 b1 c1 l1 (base + k) (by omega) (by omega) (by omega) (by omega))) (hF0 k)
    refine exE3 b2 c2 l2 (hF1 3 (by omega)) (hF1 4 (by omega)) (hF1 5 (by omega))
      (hNotInGoal 3) (hNotInGoal 4) (hNotInGoal 5) hB ?_
    let f2 := Form.and (hornLedger (.var b2) (.var c2) (.var l2) body) (b.eval (hasBefore (.var b2) (.var c2) (.var l2)))
    let Γ2 := [f2, f1, Form.and (a.eval (hornDerivable body)) (b.eval (hornDerivable body))]
    have hF2 : ∀ k, 6 ≤ k → FreshInCtx (base + k) Γ2 := fun k hk =>
      freshInCtx_cons (not_mem_freeVars_and
        (hNotInLed b2 c2 l2 (base + k) (by omega) (by omega) (by omega))
        (hNotInHB b hv.2 b2 c2 l2 (base + k) (by omega) (by omega) (by omega) (by omega))) (hF1 k (by omega))
    have hBand2 : ∀ y, 800 ≤ y → y < 906 → y ∉ bound → y ≠ hornV → FreshInCtx y Γ2 := by
      intro y hy1 hy2 hynb hyv
      have hN1 : ∀ (s : HornBody) (hs : s.Valid bound), y ∉ (s.eval (hornDerivable body)).freeVars := fun s hs hm => by
        rcases HornBody.valid_eval_freeVars (P := fun _ => False)
          (fun t w hw => Or.inl (hornDerivable_freeVars hvBody t w hw)) hs y hm with rfl | hbd | hf
        · exact hyv rfl
        · exact hynb hbd
        · exact hf
      have hNH : ∀ (s : HornBody) (hs : s.Valid bound) (xb xc xl : Nat), 910 ≤ xb → 910 ≤ xc → 910 ≤ xl →
          y ∉ (s.eval (hasBefore (.var xb) (.var xc) (.var xl))).freeVars := fun s hs xb xc xl hxb hxc hxl hm => by
        rcases HornBody.valid_eval_freeVars (P := fun w => w = xb ∨ w = xc ∨ w = xl)
          (fun t w hw => by
            rcases hasBefore_freeVars (.var xb) (.var xc) (.var xl) t w hw with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inl h)
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hs y hm with rfl | hbd | h
        · exact hyv rfl
        · exact hynb hbd
        · rcases h with rfl | rfl | rfl <;> omega
      refine freshInCtx_cons (not_mem_freeVars_and (hNotInLed b2 c2 l2 y (by omega) (by omega) (by omega))
        (hNH b hv.2 b2 c2 l2 (by omega) (by omega) (by omega))) ?_
      refine freshInCtx_cons (not_mem_freeVars_and (hNotInLed b1 c1 l1 y (by omega) (by omega) (by omega))
        (hNH a hv.1 b1 c1 l1 (by omega) (by omega) (by omega))) ?_
      exact freshInCtx_cons (not_mem_freeVars_and (hN1 a hv.1) (hN1 b hv.2)) (freshInCtx_nil _)
    have hCat := beta_concat (Γ := Γ2) b3 c3 jM vM hornQ
      (.var b1) (.var c1) (.var l1) (.var b2) (.var c2) (.var l2)
      (by simp [List.nodup_cons]; omega)
      (by intro u hu
          have huN : u ≠ b1 ∧ u ≠ c1 ∧ u ≠ l1 ∧ u ≠ b2 ∧ u ≠ c2 ∧ u ≠ l2 := by
            rcases (by simpa using hu : u = b3 ∨ u = c3 ∨ u = jM ∨ u = vM ∨ u = hornQ) with
              rfl | rfl | rfl | rfl | rfl <;> omega
          simp [Term.vars, huN])
      (by intro u hu
          rcases (by simpa using hu : u = b3 ∨ u = c3 ∨ u = jM ∨ u = vM ∨ u = hornQ) with
            rfl | rfl | rfl | rfl | rfl
          · exact hF2 6 (by omega)
          · exact hF2 7 (by omega)
          · exact hF2 8 (by omega)
          · exact hF2 9 (by omega)
          · exact hBand2 hornQ (by omega) (by omega) (fun hm => by have := (hb hornQ hm).2; omega) (by omega))
    refine exE2 b3 c3 (hF2 6 (by omega)) (hF2 7 (by omega)) (hNotInGoal 6) (hNotInGoal 7) hCat ?_
    let map1 := Form.bAll jM (.var l1) (.all vM
      (.imp (betaAt hornQ (.var b1) (.var c1) (.var jM) (.var vM))
            (betaAt hornQ (.var b3) (.var c3) (.var jM) (.var vM))))
    let map2 := Form.bAll jM (.var l2) (.all vM
      (.imp (betaAt hornQ (.var b2) (.var c2) (.var jM) (.var vM))
            (betaAt hornQ (.var b3) (.var c3) (.add (.var l1) (.var jM)) (.var vM))))
    let Γ3 := Form.and map1 map2 :: Γ2
    have hMapNF : ∀ u, u < 906 → u ∉ map1.freeVars ∧ u ∉ map2.freeVars := fun u hu =>
      ⟨not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩),
       not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)⟩
    have hBand3 : ∀ y, 800 ≤ y → y < hornV → y ∉ bound → FreshInCtx y Γ3 := fun y hy1 hy2 hynb =>
      freshInCtx_cons (not_mem_freeVars_and (hMapNF y (by omega)).1 (hMapNF y (by omega)).2)
        (hBand2 y hy1 (by omega) hynb (by omega))
    have hLed1 : Prov Γ3 (hornLedger (.var b1) (.var c1) (.var l1) body) :=
      andEL (assume (Γ := Γ3) (p := f1) (by simp [Γ3, Γ2]))
    have hLed2 : Prov Γ3 (hornLedger (.var b2) (.var c2) (.var l2) body) :=
      andEL (assume (Γ := Γ3) (p := f2) (by simp [Γ3, Γ2]))
    have hMap1 : Prov Γ3 map1 := andEL assumeHead
    have hMap2 : Prov Γ3 map2 := andER assumeHead
    have hA1 : Prov Γ3 (a.eval (hasBefore (.var b1) (.var c1) (.var l1))) :=
      andER (assume (Γ := Γ3) (p := f1) (by simp [Γ3, Γ2]))
    have hB2 : Prov Γ3 (b.eval (hasBefore (.var b2) (.var c2) (.var l2))) :=
      andER (assume (Γ := Γ3) (p := f2) (by simp [Γ3, Γ2]))
    have hCatCore := hornLedger_concat hvBody b1 c1 l1 b2 c2 l2 b3 c3 jM vM dV
      (by omega) (by omega)
    have hLed3 : Prov Γ3 (hornLedger (.var b3) (.var c3) (.add (.var l1) (.var l2)) body) :=
      cut hLed1 (cut (weakHead hLed2) (cut (weakHead (weakHead hMap1)) (cut (weakHead (weakHead (weakHead hMap2)))
        (weakSub (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · have heq := List.mem_singleton.mp h3; subst heq; exact List.mem_cons_self) hCatCore))))
    have hA3 : Prov Γ3 (a.eval (hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2)))) := by
      have hMono := HornBody.mono (Γ := Γ3)
        (H1 := hasBefore (.var b1) (.var c1) (.var l1))
        (H2 := hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2)))
        (fun t z hz => by
          rcases hasBefore_freeVars (.var b1) (.var c1) (.var l1) t z hz with h | h | h | h
          · exact Or.inl h
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega)))
        (fun Δ' t hsub htBand => by
          have ht : TermBelow 900 t := fun z hz => (htBand z hz).2
          have hBase : Prov [hasBefore (.var b1) (.var c1) (.var l1) t, map1]
              (hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2)) t) :=
            hasBefore_map jM vM (by omega) (by omega) (by omega)
              (by intro u hu; rcases (by simpa using hu : u = jM ∨ u = vM) with rfl | rfl <;>
                    (simp [Term.vars]; omega))
              (by simp [Term.vars]; omega) ht
              (freshInCtx_cons (hMapNF hornJ (by omega)).1 (freshInCtx_nil _))
              assumeHead (leRefl (.var l1)) (leftLeAdd (.var l1) (.var l2))
          exact cut (weakSub (fun f hf => List.mem_cons_of_mem _ (hsub f hf)) hMap1)
            (weakSub (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hm
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · have heq := List.mem_singleton.mp hm; subst heq; exact List.mem_cons_self) hBase))
        hb hv.1 hBand3
      exact cut hA1 (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hm) hMono)
    have hB3 : Prov Γ3 (b.eval (hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2)))) := by
      have hMono := HornBody.mono (Γ := Γ3)
        (H1 := hasBefore (.var b2) (.var c2) (.var l2))
        (H2 := hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2)))
        (fun t z hz => by
          rcases hasBefore_freeVars (.var b2) (.var c2) (.var l2) t z hz with h | h | h | h
          · exact Or.inl h
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega)))
        (fun Δ' t hsub htBand => by
          have ht : TermBelow 900 t := fun z hz => (htBand z hz).2
          have hBase : Prov [hasBefore (.var b2) (.var c2) (.var l2) t, map2]
              (hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2)) t) :=
            hasBefore_map_shift jM vM (by omega) (by omega) (by omega)
              (by intro u hu; rcases (by simpa using hu : u = jM ∨ u = vM) with rfl | rfl <;>
                    (simp [Term.vars]; omega))
              (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega))
              (termOutside_var_ge (by omega)) (by simp [Term.vars]; omega) ht
              (freshInCtx_cons (hMapNF hornJ (by omega)).2 (freshInCtx_nil _))
              assumeHead (leRefl (.var l2)) (leRefl (.add (.var l1) (.var l2)))
          exact cut (weakSub (fun f hf => List.mem_cons_of_mem _ (hsub f hf)) hMap2)
            (weakSub (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hm
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · have heq := List.mem_singleton.mp hm; subst heq; exact List.mem_cons_self) hBase))
        hb hv.2 hBand3
      exact cut hB2 (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hm) hMono)
    -- Witness wB = b3, wC = c3, wL = l1 + l2
    refine exI wB (.var b3) (.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
        (.and (a.eval (hasBefore (.var wB) (.var wC) (.var wL))) (b.eval (hasBefore (.var wB) (.var wC) (.var wL)))))))
      (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (allBoundIn_and
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩⟩⟩) ?_
    rw [show (Form.ex wC (.ex wL (.and (hornLedger (.var wB) (.var wC) (.var wL) body)
          (.and (a.eval (hasBefore (.var wB) (.var wC) (.var wL))) (b.eval (hasBefore (.var wB) (.var wC) (.var wL))))))).subst wB (.var b3) =
        .ex wC (.ex wL (.and (hornLedger (.var b3) (.var wC) (.var wL) body)
          (.and (a.eval (hasBefore (.var b3) (.var wC) (.var wL))) (b.eval (hasBefore (.var b3) (.var wC) (.var wL)))))) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hBC, Ne.symm hBL,
            hornLedger_subst hvBody _ _ _ (x := wB) (Or.inr (Or.inr (Or.inr (by omega)))),
            valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wB) (by omega) (by omega) (by omega),
            valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wB) (by omega) (by omega) (by omega)]]
    refine exI wC (.var c3) (.ex wL (.and (hornLedger (.var b3) (.var wC) (.var wL) body)
        (.and (a.eval (hasBefore (.var b3) (.var wC) (.var wL))) (b.eval (hasBefore (.var b3) (.var wC) (.var wL))))))
      (Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_var_ge (by omega)),
         safe_of_boundIn_outside (allBoundIn_and
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
           (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2)) (termOutside_var_ge (by omega))⟩⟩) ?_
    rw [show (Form.ex wL (.and (hornLedger (.var b3) (.var wC) (.var wL) body)
          (.and (a.eval (hasBefore (.var b3) (.var wC) (.var wL))) (b.eval (hasBefore (.var b3) (.var wC) (.var wL)))))).subst wC (.var c3) =
        .ex wL (.and (hornLedger (.var b3) (.var c3) (.var wL) body)
          (.and (a.eval (hasBefore (.var b3) (.var c3) (.var wL))) (b.eval (hasBefore (.var b3) (.var c3) (.var wL))))) by
      simp [Form.ex, Form.and, Form.subst, Term.subst, Ne.symm hCL, show b3 ≠ wC by omega,
            hornLedger_subst hvBody _ _ _ (x := wC) (Or.inr (Or.inr (Or.inr (by omega)))),
            valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wC) (by omega) (by omega) (by omega),
            valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wC) (by omega) (by omega) (by omega)]]
    refine exI wL (.add (.var l1) (.var l2)) (.and (hornLedger (.var b3) (.var c3) (.var wL) body)
        (.and (a.eval (hasBefore (.var b3) (.var c3) (.var wL))) (b.eval (hasBefore (.var b3) (.var c3) (.var wL)))))
      ⟨safe_of_boundIn_outside (hornLedger_boundIn _ _ _ hvBody) (termOutside_add (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega))),
       safe_of_boundIn_outside (allBoundIn_and
         (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.1)
         (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv.2))
         (termOutside_add (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega)))⟩ ?_
    rw [show (Form.and (hornLedger (.var b3) (.var c3) (.var wL) body)
          (.and (a.eval (hasBefore (.var b3) (.var c3) (.var wL))) (b.eval (hasBefore (.var b3) (.var c3) (.var wL))))).subst wL (.add (.var l1) (.var l2)) =
        .and (hornLedger (.var b3) (.var c3) (.add (.var l1) (.var l2)) body)
          (.and (a.eval (hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2))))
                (b.eval (hasBefore (.var b3) (.var c3) (.add (.var l1) (.var l2))))) by
      simp [Form.and, Form.subst, Term.subst, show b3 ≠ wL by omega, show c3 ≠ wL by omega,
            hornLedger_subst hvBody _ _ _ (x := wL) (Or.inr (Or.inr (Or.inr (by omega)))),
            valid_eval_hasBefore_subst hb hv.1 _ _ _ (x := wL) (by omega) (by omega) (by omega),
            valid_eval_hasBefore_subst hb hv.2 _ _ _ (x := wL) (by omega) (by omega) (by omega)]]
    exact andI hLed3 (andI hA3 hB3)

/-- Closed soundness of all Horn clauses at once (`horn_intro_closed`). -/
theorem horn_intro_closed {body : HornBody} (hv : body.Valid []) :
    Derives (.all hornV (.imp (body.eval (hornDerivable body)) (hornDerivable body (.var hornV)))) := by
  refine allI hornV (freshInCtx_nil _) (impI ?_)
  have hAux := horn_intro_aux hv HornBody.boundInBand_nil hv 910 911 912
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hNotEv : ∀ u, 906 ≤ u → u ∉ (body.eval (hornDerivable body)).freeVars := fun u hu hm => by
    rcases HornBody.valid_eval_freeVars (P := fun _ => False)
      (fun t w hw => Or.inl (hornDerivable_freeVars hv t w hw)) hv u hm with rfl | hnil | hf
    · omega
    · exact nomatch hnil
    · exact hf
  have hGoalNF : ∀ u, 906 ≤ u → u ∉ (hornDerivable body (.var hornV)).freeVars := fun u hu =>
    hornDerivable_not_free hv (by simp [Term.vars]; omega)
  refine exE3 910 911 912
    (freshInCtx_cons (hNotEv 910 (by omega)) (freshInCtx_nil _))
    (freshInCtx_cons (hNotEv 911 (by omega)) (freshInCtx_nil _))
    (freshInCtx_cons (hNotEv 912 (by omega)) (freshInCtx_nil _))
    (hGoalNF 910 (by omega)) (hGoalNF 911 (by omega)) (hGoalNF 912 (by omega)) hAux ?_
  let f0 := Form.and (hornLedger (.var 910) (.var 911) (.var 912) body)
      (body.eval (hasBefore (.var 910) (.var 911) (.var 912)))
  let Γ1 := [f0, body.eval (hornDerivable body)]
  have hApp := beta_append_any (Γ := Γ1) 913 914 915 916 hornQ
    (.var 910) (.var 911) (.var 912) (.var hornV)
    (by simp [List.nodup_cons])
    (by intro u hu
        rcases (by simpa using hu : u = 913 ∨ u = 914 ∨ u = 915 ∨ u = 916 ∨ u = hornQ) with
          rfl | rfl | rfl | rfl | rfl <;> simp [Term.vars])
  have hF1 : ∀ u, 913 ≤ u → FreshInCtx u Γ1 := fun u hu =>
    freshInCtx_cons (not_mem_freeVars_and
      (fun hm => by rcases hornLedger_freeVars (.var 910) (.var 911) (.var 912) hv u hm with h | h | h <;> (simp [Term.vars] at h; omega))
      (fun hm => by
        rcases HornBody.valid_eval_freeVars (P := fun w => w = 910 ∨ w = 911 ∨ w = 912)
          (fun t w hw => by
            rcases hasBefore_freeVars (.var 910) (.var 911) (.var 912) t w hw with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inl h)
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv u hm with rfl | hnil | h
        · omega
        · exact nomatch hnil
        · omega))
      (freshInCtx_cons (hNotEv u (by omega)) (freshInCtx_nil _))
  refine exE2 913 914 (hF1 913 (by omega)) (hF1 914 (by omega))
    (hGoalNF 913 (by omega)) (hGoalNF 914 (by omega)) hApp ?_
  let mapA := Form.bAll 915 (.var 912) (.all 916
    (.imp (betaAt hornQ (.var 910) (.var 911) (.var 915) (.var 916))
          (betaAt hornQ (.var 913) (.var 914) (.var 915) (.var 916))))
  let betA := betaAt hornQ (.var 913) (.var 914) (.var 912) (.var hornV)
  let Γ2 := Form.and mapA betA :: Γ1
  have hMapNF : ∀ u, u < 906 → u ∉ mapA.freeVars := fun u hu =>
    not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
      not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)
  have hBand2 : ∀ y, 800 ≤ y → y < 906 → y ≠ hornV → FreshInCtx y Γ2 := fun y hy1 hy2 hyv => by
    refine freshInCtx_cons (not_mem_freeVars_and (hMapNF y hy2)
      (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
    refine freshInCtx_cons (not_mem_freeVars_and
      (fun hm => by rcases hornLedger_freeVars (.var 910) (.var 911) (.var 912) hv y hm with h | h | h <;> (simp [Term.vars] at h; omega))
      (fun hm => by
        rcases HornBody.valid_eval_freeVars (P := fun w => w = 910 ∨ w = 911 ∨ w = 912)
          (fun t w hw => by
            rcases hasBefore_freeVars (.var 910) (.var 911) (.var 912) t w hw with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inl h)
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv y hm with rfl | hnil | h
        · exact hyv rfl
        · exact nomatch hnil
        · omega)) ?_
    refine freshInCtx_cons (fun hm => by
      rcases HornBody.valid_eval_freeVars (P := fun _ => False)
        (fun t w hw => Or.inl (hornDerivable_freeVars hv t w hw)) hv y hm with rfl | hnil | hf
      · exact hyv rfl
      · exact nomatch hnil
      · exact hf) (freshInCtx_nil _)
  have hLedOld : Prov Γ2 (hornLedger (.var 910) (.var 911) (.var 912) body) :=
    andEL (weakHead assumeHead)
  have hEvOld : Prov Γ2 (body.eval (hasBefore (.var 910) (.var 911) (.var 912))) :=
    andER (weakHead assumeHead)
  have hMapA : Prov Γ2 mapA := andEL assumeHead
  have hBetA : Prov Γ2 betA := andER assumeHead
  have hLedCopy : Prov Γ2 (hornLedger (.var 913) (.var 914) (.var 912) body) :=
    cut hLedOld (cut (weakHead hMapA)
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · have heq := List.mem_singleton.mp hm; subst heq; exact List.mem_cons_self)
        (hornLedger_copy hv 910 911 912 913 914 915 916 (by omega) (by simp [List.nodup_cons]))))
  have hLedNew : Prov Γ2 (hornLedger (.var 913) (.var 914) (.succ (.var 912)) body) := by
    refine bAllI hornI (.succ (.var 912)) (hBand2 hornI (by omega) (by omega) (by omega)) ?_
    refine ltSuccE assumeHead ?_ ?_
    · exact bAllE_self hornI (.var 912)
        (.ex hornV (.and (betaAt hornQ (.var 913) (.var 914) (.var hornI) (.var hornV))
                         (body.eval (hasBefore (.var 913) (.var 914) (.var hornI)))))
        (weakHead (weakHead hLedCopy)) assumeHead
    · let ΔEq := Form.eq (.var hornI) (.var 912) :: Form.lt (.var hornI) (.succ (.var 912)) :: Γ2
      have hEqI : Prov ΔEq (.eq (.var hornI) (.var 912)) := assumeHead
      have hBetI : Prov ΔEq (betaAt hornQ (.var 913) (.var 914) (.var hornI) (.var hornV)) :=
        beta_congr hornQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (eqRefl (.var 913)) (eqRefl (.var 914)) (eqSymm hEqI) (eqRefl (.var hornV))
          (weakHead (weakHead hBetA))
      have hEvI : Prov ΔEq (body.eval (hasBefore (.var 913) (.var 914) (.var hornI))) := by
        have hMono := HornBody.mono (Γ := ΔEq)
          (H1 := hasBefore (.var 910) (.var 911) (.var 912))
          (H2 := hasBefore (.var 913) (.var 914) (.var hornI))
          (fun t z hz => by
            rcases hasBefore_freeVars (.var 910) (.var 911) (.var 912) t z hz with h | h | h | h
            · exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
            · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega)))
          (fun Δ' t hsub htBand => by
            have ht : TermBelow 900 t := fun z hz => (htBand z hz).2
            have hBase : Prov [hasBefore (.var 910) (.var 911) (.var 912) t,
                .eq (.var hornI) (.var 912), mapA]
                (hasBefore (.var 913) (.var 914) (.var hornI) t) :=
              hasBefore_map 915 916 (by omega) (by omega) (by omega)
                (by intro u hu; rcases (by simpa using hu : u = 915 ∨ u = 916) with rfl | rfl <;>
                      simp [Term.vars])
                (by simp [Term.vars]) ht
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
                  (freshInCtx_cons (hMapNF hornJ (by omega)) (freshInCtx_nil _)))
                (weakHead assumeHead) (leRefl (.var 912)) (leOfEq (eqSymm assumeHead))
            exact cut (weakSub (fun f hf => List.mem_cons_of_mem _ (hsub f hf)) (weakHead (weakHead hMapA)))
              (weakSub (fun f hf => by
                rcases List.mem_cons.mp hf with rfl | h1
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub _ (by simp [ΔEq])))
                  · have heq := List.mem_singleton.mp h2; subst heq; exact List.mem_cons_self) hBase))
          HornBody.boundInBand_nil hv
          (fun y hy1 hy2 _ =>
            freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                (hBand2 y hy1 (by omega) (by omega))))
        exact cut (weakHead (weakHead hEvOld)) (weakSub (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hm) hMono)
      exact exI_self hornV _ (andI hBetI hEvI)
  refine exI hornB (.var 913) (.ex hornC (.ex hornLen (.and
      (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
      (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) (.var hornV)))))
    (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (hornLedger_boundIn _ _ _ hv) (allBoundIn_betaAt (by omega) (by omega)))))
      (termOutside_var_ge (by omega))) ?_
  rw [show (Form.ex hornC (.ex hornLen (.and
        (hornLedger (.var hornB) (.var hornC) (.succ (.var hornLen)) body)
        (betaAt hornQ (.var hornB) (.var hornC) (.var hornLen) (.var hornV))))).subst hornB (.var 913) =
      .ex hornC (.ex hornLen (.and
        (hornLedger (.var 913) (.var hornC) (.succ (.var hornLen)) body)
        (betaAt hornQ (.var 913) (.var hornC) (.var hornLen) (.var hornV)))) by
    simp [Form.ex, Form.and, Form.subst, Term.subst, hornLedger_subst hv _ _ _ (Or.inl rfl),
          betaAt_subst (show hornQ ≠ hornB by omega)]]
  refine exI hornC (.var 914) (.ex hornLen (.and
      (hornLedger (.var 913) (.var hornC) (.succ (.var hornLen)) body)
      (betaAt hornQ (.var 913) (.var hornC) (.var hornLen) (.var hornV))))
    (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (hornLedger_boundIn _ _ _ hv) (allBoundIn_betaAt (by omega) (by omega))))
      (termOutside_var_ge (by omega))) ?_
  rw [show (Form.ex hornLen (.and
        (hornLedger (.var 913) (.var hornC) (.succ (.var hornLen)) body)
        (betaAt hornQ (.var 913) (.var hornC) (.var hornLen) (.var hornV)))).subst hornC (.var 914) =
      .ex hornLen (.and
        (hornLedger (.var 913) (.var 914) (.succ (.var hornLen)) body)
        (betaAt hornQ (.var 913) (.var 914) (.var hornLen) (.var hornV))) by
    simp [Form.ex, Form.and, Form.subst, Term.subst, hornLedger_subst hv _ _ _ (Or.inr (Or.inl rfl)),
          betaAt_subst (show hornQ ≠ hornC by omega)]]
  refine exI hornLen (.var 912) (.and
      (hornLedger (.var 913) (.var 914) (.succ (.var hornLen)) body)
      (betaAt hornQ (.var 913) (.var 914) (.var hornLen) (.var hornV)))
    (safe_of_boundIn_outside
      (allBoundIn_and (hornLedger_boundIn _ _ _ hv) (allBoundIn_betaAt (by omega) (by omega)))
      (termOutside_var_ge (by omega))) ?_
  rw [show (Form.and
        (hornLedger (.var 913) (.var 914) (.succ (.var hornLen)) body)
        (betaAt hornQ (.var 913) (.var 914) (.var hornLen) (.var hornV))).subst hornLen (.var 912) =
      .and (hornLedger (.var 913) (.var 914) (.succ (.var 912)) body)
           (betaAt hornQ (.var 913) (.var 914) (.var 912) (.var hornV)) by
    simp [Form.and, Form.subst, Term.subst, hornLedger_subst hv _ _ _ (Or.inr (Or.inr (Or.inl rfl))),
          betaAt_subst (show hornQ ≠ hornLen by omega)]]
  exact andI hLedNew hBetA

/-- Introduction (`horn_intro`) for any user term `t` with `TermBelow 800 t`. -/
theorem horn_intro {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {t : Term} (ht : TermBelow 800 t)
    (h : Prov Γ ((body.eval (hornDerivable body)).subst hornV t)) :
    Prov Γ (hornDerivable body t) := by
  have h1 := allE hornV t
    (.imp (body.eval (hornDerivable body)) (hornDerivable body (.var hornV)))
    (safe_of_boundIn_below
      (allBoundIn_imp (HornBody.valid_eval_boundIn (fun u => hornDerivable_boundIn hv u) hv)
                      (hornDerivable_boundIn hv _))
      ht)
    (ofDerives (Γ := Γ) (horn_intro_closed hv))
  rw [show (Form.imp (body.eval (hornDerivable body)) (hornDerivable body (.var hornV))).subst hornV t =
      .imp ((body.eval (hornDerivable body)).subst hornV t) (hornDerivable body t) by
    simp only [Form.subst, hornDerivable_subst hv (.var hornV) (x := hornV) (Or.inl (by omega)),
      Term.subst, ↓reduceIte]] at h1
  exact impE h1 h

/-- Substitution-free instantiation of `P` at term `u`: `∃ vUser, vUser = u ∧ P`. -/
def PAt (vUser : Nat) (P : Form) (u : Term) : Form :=
  .ex vUser (.and (.eq (.var vUser) u) P)

/-- Strong structural induction on any `HornBody` derivation (`horn_ind`).
    Requires zero `SafeSubst` assumptions on `P` — only `vUser < 800`,
    `vUser ∉ boundVars P`, and free variables of `P` and `Γ` below `800`. -/
theorem horn_ind {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    (vUser : Nat) (hvLo : vUser < 800) (P : Form)
    (hP_nb : vUser ∉ boundVars P)
    (hP_free : ∀ z ∈ P.freeVars, z < 800)
    (hCtxV : FreshInCtx vUser Γ)
    (hCtxLow : ∀ y, 800 ≤ y → FreshInCtx y Γ)
    (hStep : Prov Γ (.all hornV (.imp
      (body.eval (fun u => .and (hornDerivable body u) (PAt vUser P u)))
      (PAt vUser P (.var hornV))))) :
    Prov Γ (.all vUser (.imp (hornDerivable body (.var vUser)) P)) := by
  refine allI vUser hCtxV (impI ?_)
  let Γ1 := hornDerivable body (.var vUser) :: Γ
  let w0 : Nat := max 910 (freshVar (boundVars P))
  have hw0_910 : 910 ≤ w0 := Nat.le_max_left _ _
  have hbwP : Below w0 (boundVars P) := below_mono (Nat.le_max_right _ _) (below_freshVar (boundVars P))
  have hw_nb : ∀ k, w0 + k ∉ boundVars P := fun k => below_not_mem hbwP (by omega)
  have hw_nfP : ∀ k, w0 + k ∉ P.freeVars := fun k hm => by have := hP_free (w0 + k) hm; omega
  have hw_ctx : ∀ k, FreshInCtx (w0 + k) Γ1 := fun k =>
    freshInCtx_cons (hornDerivable_not_free hv (by simp [Term.vars]; omega)) (hCtxLow (w0 + k) (by omega))
  let wB := w0; let wC := w0 + 1; let wL := w0 + 2
  let wP := w0 + 3; let wK := w0 + 4; let wY := w0 + 5
  let wU := w0 + 6; let wJ := w0 + 7; let wT := w0 + 8
  have hunp := hornDerivable_unpack (Γ := Γ1) hv wB wC wL (.var vUser)
    (by omega) (by omega)
    (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> (simp [Term.vars]; omega))
    (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> (simp [Term.vars]; omega))
    (by intro u hu; refine freshInCtx_cons (hornDerivable_not_free hv ?_) (hCtxLow u ?_)
        · simp at hu; rcases hu with rfl | rfl | rfl <;> (simp [Term.vars]; omega)
        · simp at hu; rcases hu with rfl | rfl | rfl <;> omega)
    assumeHead
  refine exE3 wB wC wL (hw_ctx 0) (hw_ctx 1) (hw_ctx 2)
    (hw_nfP 0) (hw_nfP 1) (hw_nfP 2) hunp ?_
  let led := hornLedger (.var wB) (.var wC) (.succ (.var wL)) body
  let bet := betaAt hornQ (.var wB) (.var wC) (.var wL) (.var vUser)
  let Γ2 := Form.and led bet :: Γ1
  let Pw (u : Term) : Form := .ex wP (.and (.eq (.var wP) u) (P.subst vUser (.var wP)))
  have hPw_free : ∀ (u : Term) (z : Nat), z ∈ (Pw u).freeVars → z ∈ u.vars ∨ z < 800 := by
    intro u z hz
    simp only [Pw, Form.ex, Form.and, Form.freeVars, List.mem_filter,
      List.mem_append, Term.vars, List.mem_singleton, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨(rfl | hu) | hp, hzw⟩
    · exact absurd rfl hzw
    · exact Or.inl hu
    · by_cases h800 : z < 800
      · exact Or.inr h800
      · exfalso
        refine not_mem_freeVars_subst (x := vUser) (y := z) (s := .var wP) (p := P)
          (Or.inl (fun hm => h800 (hP_free z hm))) (by simp [Term.vars, hzw]) hp
  have hPw_safe : ∀ (x : Nat) (s u : Term), wP ∉ s.vars →
      (∀ y ∈ boundVars P, y ∉ s.vars) → SafeSubst x s (Pw u) := fun x s u hws hbp =>
    Or.inr ⟨hws, ⟨trivial, safe_of_not_bound (fun y hy => hbp y (by simp only [boundVars, boundVars_subst] at hy; exact hy))⟩⟩
  have hPw_subst : ∀ (x : Nat) (s u : Term), x ≠ wP → 800 ≤ x →
      (Pw u).subst x s = Pw (u.subst x s) := by
    intro x s u hxw hx800
    have hnf : x ∉ (P.subst vUser (.var wP)).freeVars :=
      not_mem_freeVars_subst (Or.inl (fun hm => by have := hP_free x hm; omega)) (by simp [Term.vars, hxw])
    simp only [Pw, Form.ex, Form.and, Form.subst, Ne.symm hxw, ↓reduceIte,
      Term.subst, form_subst_of_not_free _ x s hnf]
  have hPAt_to_Pw : ∀ u : Term, vUser ∉ u.vars → wP ∉ u.vars →
      Prov [PAt vUser P u] (Pw u) := by
    intro u hvu hwu
    refine exE vUser (freshInCtx_cons (not_mem_freeVars_ex_self vUser _) (freshInCtx_nil _))
      (fun hm => by
        rcases hPw_free u vUser hm with hu | _
        · exact hvu hu
        · simp only [Pw, Form.ex, Form.and, Form.freeVars, List.mem_filter,
            List.mem_append, Term.vars, List.mem_singleton, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨(h | hu) | hp, _⟩
          · omega
          · exact hvu hu
          · exact not_mem_freeVars_subst (Or.inr rfl) (by simp [Term.vars]; omega) hp)
      assumeHead ?_
    refine exI wP (.var vUser) (.and (.eq (.var wP) u) (P.subst vUser (.var wP)))
      ⟨trivial, safe_of_not_bound (fun y hy hm => by
        simp only [boundVars, boundVars_subst] at hy; simp [Term.vars] at hm; subst hm; exact hP_nb hy)⟩ ?_
    rw [show (Form.and (.eq (.var wP) u) (P.subst vUser (.var wP))).subst wP (.var vUser) =
        .and (.eq (.var vUser) u) P by
      simp [Form.and, Form.subst, Term.subst, term_subst_of_not_free u wP _ hwu,
            form_subst_comp_not_mem P vUser wP (.var vUser) (hw_nfP 3) (hw_nb 3), form_subst_self]]
    exact assumeHead
  have hPw_to_PAt : ∀ u : Term, vUser ∉ u.vars → wP ∉ u.vars →
      Prov [Pw u] (PAt vUser P u) := by
    intro u hvu hwu
    refine exE wP (freshInCtx_cons (not_mem_freeVars_ex_self wP _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (by simp [Form.freeVars, Term.vars, hwu]; omega) (hw_nfP 3))))
      assumeHead ?_
    refine exI vUser (.var wP) (.and (.eq (.var vUser) u) P)
      ⟨trivial, safe_of_not_bound (fun y hy hm => by simp [Term.vars] at hm; subst hm; exact hw_nb 3 hy)⟩ ?_
    rw [show (Form.and (.eq (.var vUser) u) P).subst vUser (.var wP) =
        .and (.eq (.var wP) u) (P.subst vUser (.var wP)) by
      simp [Form.and, Form.subst, Term.subst, term_subst_of_not_free u vUser _ hvu]]
    exact assumeHead
  have hPw_congr : ∀ {Δ : List Form} {u1 u2 : Term}, wP ∉ u1.vars → wP ∉ u2.vars →
      Prov Δ (.eq u1 u2) → Prov Δ (Pw u1) → Prov Δ (Pw u2) := by
    intro Δ u1 u2 hu1 hu2 heq hpw
    have hBase : Prov [.eq u1 u2, Pw u1] (Pw u2) := by
      refine exE wP (freshInCtx_cons (by simp [Form.freeVars, hu1, hu2])
        (freshInCtx_cons (not_mem_freeVars_ex_self wP _) (freshInCtx_nil _)))
        (not_mem_freeVars_ex_self wP _) (weakHead assumeHead) ?_
      exact exI_self wP _ (andI (eqTrans (andEL assumeHead) (weakHead assumeHead)) (andER assumeHead))
    exact cut heq (cut (weakHead hpw) (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · have heq' := List.mem_singleton.mp hm; subst heq'; exact List.mem_cons_self) hBase))
  have hPw_to_P : Prov [Pw (.var vUser)] P := by
    refine exE wP (freshInCtx_cons (not_mem_freeVars_ex_self wP _) (freshInCtx_nil _))
      (hw_nfP 3) assumeHead ?_
    have hEq : Prov [Form.and (.eq (.var wP) (.var vUser)) (P.subst vUser (.var wP)), Pw (.var vUser)]
        (.eq (.var wP) (.var vUser)) := andEL assumeHead
    have hPsub : Prov [Form.and (.eq (.var wP) (.var vUser)) (P.subst vUser (.var wP)), Pw (.var vUser)]
        ((P.subst vUser (.var wP)).subst wP (.var wP)) := by
      rw [form_subst_self]; exact andER assumeHead
    have hRes := eqSubstCtx wP (.var wP) (.var vUser) (P.subst vUser (.var wP))
      (safe_self wP _)
      (safe_of_not_bound (fun y hy hm => by rw [boundVars_subst] at hy; simp [Term.vars] at hm; subst hm; exact hP_nb hy))
      hEq hPsub
    rwa [form_subst_comp_not_mem P vUser wP (.var vUser) (hw_nfP 3) (hw_nb 3), form_subst_self] at hRes
  -- Main strong induction on k < S wL
  let Q (k : Term) : Form :=
    .imp (.lt k (.succ (.var wL)))
      (.all wU (.imp (betaAt hornQ (.var wB) (.var wC) k (.var wU)) (Pw (.var wU))))
  have hQ_sub : ∀ t : Term, (Q (.var wK)).subst wK t = Q t := by
    intro t
    have hnfU : wK ∉ (Pw (.var wU)).freeVars := fun hm => by
      rcases hPw_free (.var wU) wK hm with h | h
      · simp [Term.vars] at h; omega
      · omega
    simp only [Q, Form.subst, Term.subst, show wL ≠ wK by omega, show wU ≠ wK by omega,
      show wB ≠ wK by omega, show wC ≠ wK by omega, ↓reduceIte,
      betaAt_subst (show hornQ ≠ wK by omega), form_subst_of_not_free _ wK t hnfU]
  have hQ_safe : ∀ t : Term, wU ∉ t.vars → wP ∉ t.vars → hornQ ∉ t.vars →
      (∀ y ∈ boundVars P, y ∉ t.vars) → SafeSubst wK t (Q (.var wK)) := fun t hu hp hq hbp =>
    ⟨trivial, Or.inr ⟨hu, ⟨betaAt_safe (Or.inr hq), hPw_safe wK t (.var wU) hp hbp⟩⟩⟩
  have hF2 : ∀ k, 3 ≤ k → FreshInCtx (w0 + k) Γ2 := fun k hk =>
    freshInCtx_cons (not_mem_freeVars_and
      (fun hm => by rcases hornLedger_freeVars (.var wB) (.var wC) (.succ (.var wL)) hv (w0 + k) hm with h | h | h <;> (simp [Term.vars] at h; omega))
      (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hw_ctx k)
  have hBand2 : ∀ y, 800 ≤ y → y < 906 → FreshInCtx y Γ2 := fun y hy1 hy2 =>
    freshInCtx_cons (not_mem_freeVars_and
      (fun hm => by rcases hornLedger_freeVars (.var wB) (.var wC) (.succ (.var wL)) hv y hm with h | h | h <;> (simp [Term.vars] at h; omega))
      (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
      (freshInCtx_cons (hornDerivable_not_free hv (by simp [Term.vars]; omega)) (hCtxLow y hy1))
  have hAllQ : Prov Γ2 (.all wK (Q (.var wK))) := by
    refine strongIndOn wK wY (Q (.var wK)) (by omega) (hF2 4 (by omega)) (hF2 5 (by omega))
      (hQ_safe (.var wY) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (fun y hy hm => by simp [Term.vars] at hm; subst hm; exact hw_nb 5 hy)) ?_
    rw [hQ_sub (.var wY)]
    refine impI (allI wU ?_ (impI ?_))
    · refine freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) ?_
      refine freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
        not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_all (Or.inl rfl))⟩)) (hF2 6 (by omega))
    let ihAll := Form.bAll wY (.var wK) (Q (.var wY))
    let Δ0 := betaAt hornQ (.var wB) (.var wC) (.var wK) (.var wU) ::
              .lt (.var wK) (.succ (.var wL)) :: ihAll :: Γ2
    have hLedΔ : Prov Δ0 led := andEL (assume (Γ := Δ0) (p := Form.and led bet) (by simp [Δ0, Γ2]))
    have hltK : Prov Δ0 (.lt (.var wK) (.succ (.var wL))) := assume (Γ := Δ0) (by simp [Δ0])
    have hBetU : Prov Δ0 (betaAt hornQ (.var wB) (.var wC) (.var wK) (.var wU)) := assumeHead
    have hihΔ : Prov Δ0 ihAll := assume (Γ := Δ0) (by simp [Δ0])
    have hAtK := bAllE (Γ := Δ0) hornI (.succ (.var wL)) (.var wK)
      (.ex hornV (.and (betaAt hornQ (.var wB) (.var wC) (.var hornI) (.var hornV))
                       (body.eval (hasBefore (.var wB) (.var wC) (.var hornI)))))
      (by simp [Term.vars]; omega)
      (safe_of_boundIn_outside (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
          (HornBody.valid_eval_boundIn (fun _ => hasBefore_boundIn _ _ _ _) hv)))
        (termOutside_var_ge (by omega)))
      hLedΔ hltK
    have hsubAtK : (Form.ex hornV (.and (betaAt hornQ (.var wB) (.var wC) (.var hornI) (.var hornV))
        (body.eval (hasBefore (.var wB) (.var wC) (.var hornI))))).subst hornI (.var wK) =
        .ex hornV (.and (betaAt hornQ (.var wB) (.var wC) (.var wK) (.var hornV))
                        (body.eval (hasBefore (.var wB) (.var wC) (.var wK)))) := by
      have hev := valid_eval_hasBefore_subst HornBody.boundInBand_nil hv
        (.var wB) (.var wC) (.var hornI) (x := hornI) (by omega) (by omega) (by omega) (.var wK)
      simp [Form.ex, Form.and, Form.subst, betaAt_subst (show hornQ ≠ hornI by omega),
            Term.subst, show wB ≠ hornI by omega, show wC ≠ hornI by omega, hev]
    rw [hsubAtK] at hAtK
    have hBandΔ0 : ∀ y, 800 ≤ y → y < 906 → FreshInCtx y Δ0 := fun y hy1 hy2 =>
      freshInCtx_cons (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
          (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
            not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars]; omega)
              (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
                (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                  (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (fun hm => by rcases hPw_free (.var wU) y hm with h | h; (simp [Term.vars] at h; omega); omega))))⟩))
            (hBand2 y hy1 hy2)))
    refine exE hornV (hBandΔ0 hornV (by omega) (by omega))
      (fun hm => by rcases hPw_free (.var wU) hornV hm with h | h; (simp [Term.vars] at h; omega); omega) hAtK ?_
    let Δ := Form.and (betaAt hornQ (.var wB) (.var wC) (.var wK) (.var hornV))
        (body.eval (hasBefore (.var wB) (.var wC) (.var wK))) :: Δ0
    have hEqVU : Prov Δ (.eq (.var hornV) (.var wU)) :=
      beta_unique hornQ hornQ
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (andEL assumeHead) (weakHead hBetU)
    have hLedK : Prov Δ (hornLedger (.var wB) (.var wC) (.var wK) body) :=
      hornLedger_prefix (freshInCtx_cons (not_mem_freeVars_and
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]))
        (fun hm => by
          rcases HornBody.valid_eval_freeVars (P := fun w => w = wB ∨ w = wC ∨ w = wK)
            (fun t w hw => by
              rcases hasBefore_freeVars (.var wB) (.var wC) (.var wK) t w hw with h | h | h | h
              · exact Or.inl h
              · simp [Term.vars] at h; exact Or.inr (Or.inl h)
              · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
              · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv hornI hm with h | h | h
          · omega
          · exact nomatch h
          · omega)) (hBandΔ0 hornI (by omega) (by omega)))
        (leOfLt (weakHead hltK)) (weakHead hLedΔ)
    have hBodyIH : Prov Δ (body.eval (fun u => .and (hornDerivable body u) (PAt vUser P u))) := by
      have hMono := HornBody.mono (Γ := Δ)
        (H1 := hasBefore (.var wB) (.var wC) (.var wK))
        (H2 := fun u => .and (hornDerivable body u) (PAt vUser P u))
        (fun t z hz => by
          rcases hasBefore_freeVars (.var wB) (.var wC) (.var wK) t z hz with h | h | h | h
          · exact Or.inl h
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (by omega)))
        (fun Δ' t hsub htBand => by
          have ht : TermBelow 900 t := fun z hz => (htBand z hz).2
          have hvt : vUser ∉ t.vars := fun hm => by have := (htBand vUser hm).1; omega
          -- 1. hornDerivable body t
          have hDerBase : Prov [hasBefore (.var wB) (.var wC) (.var wK) t,
              hornLedger (.var wB) (.var wC) (.var wK) body] (hornDerivable body t) :=
            hasBefore_to_derivable hv (termOutside_var_ge (by omega)) (termOutside_var_ge (by omega))
              (termOutside_var_ge (by omega)) ht
              (freshInCtx_cons (fun hm => by rcases hornLedger_freeVars (.var wB) (.var wC) (.var wK) hv hornI hm with h | h | h <;> (simp [Term.vars] at h; omega)) (freshInCtx_nil _))
              (freshInCtx_cons (fun hm => by rcases hornLedger_freeVars (.var wB) (.var wC) (.var wK) hv hornJ hm with h | h | h <;> (simp [Term.vars] at h; omega)) (freshInCtx_nil _))
              assumeHead
          have hDer : Prov (hasBefore (.var wB) (.var wC) (.var wK) t :: Δ') (hornDerivable body t) :=
            cut (weakSub (fun f hf => List.mem_cons_of_mem _ (hsub f hf)) hLedK)
              (weakSub (fun f hf => by
                rcases List.mem_cons.mp hf with rfl | hm
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · have heq' := List.mem_singleton.mp hm; subst heq'; exact List.mem_cons_self) hDerBase)
          -- 2. PAt vUser P t (in minimal context [hasBefore wB wC wK t, wK < S wL, ihAll])
          have hPAtBase : Prov [hasBefore (.var wB) (.var wC) (.var wK) t,
              .lt (.var wK) (.succ (.var wL)), ihAll] (PAt vUser P t) := by
            have hjGoal : hornJ ∉ (PAt vUser P t).freeVars :=
              not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
                (by simp [Form.freeVars, Term.vars, termBelow_not_mem (x := hornJ) ht (by omega)]; omega)
                (fun hm => by have := hP_free hornJ hm; omega)))
            refine bExE hornJ (.var wK)
              (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl))
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                  (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
                    not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars]; omega)
                      (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
                        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                        (fun hm => by rcases hPw_free (.var wU) hornJ hm with h | h; (simp [Term.vars] at h; omega); omega))))⟩))
                    (freshInCtx_nil _)))) hjGoal assumeHead ?_
            let S0 := Form.lt (.var hornJ) (.var wK) :: betaAt hornQ (.var wB) (.var wC) (.var hornJ) t ::
                      hasBefore (.var wB) (.var wC) (.var wK) t :: .lt (.var wK) (.succ (.var wL)) :: ihAll :: []
            have hFJT : ∀ k, k = 7 ∨ k = 8 → FreshInCtx (w0 + k) S0 ∧ (w0 + k) ∉ (PAt vUser P t).freeVars := fun k hk =>
              ⟨freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                (freshInCtx_cons (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                  (by simp [Term.vars]; omega) (termBelow_not_mem ht (by omega)))
                  (freshInCtx_cons (fun hm => by
                    rcases hasBefore_freeVars (.var wB) (.var wC) (.var wK) t (w0 + k) hm with h | h | h | h
                    · exact termBelow_not_mem ht (by omega) h
                    · simp [Term.vars] at h; omega
                    · simp [Term.vars] at h; omega
                    · simp [Term.vars] at h; omega)
                    (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                      (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
                        not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars]; omega)
                          (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
                            (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                              (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                            (fun hm => by rcases hPw_free (.var wU) (w0 + k) hm with h | h; (simp [Term.vars] at h; omega); omega))))⟩))
                        (freshInCtx_nil _))))),
               not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
                 (by simp [Form.freeVars, Term.vars, termBelow_not_mem (x := w0 + k) ht (by omega)]; omega) (hw_nfP k)))⟩
            refine exE wJ (hFJT 7 (Or.inl rfl)).1 (hFJT 7 (Or.inl rfl)).2
              (ex_eq_var wJ (.var hornJ) (by simp [Term.vars]; omega)) ?_
            refine exE wT (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (hFJT 8 (Or.inr rfl)).1)
              (hFJT 8 (Or.inr rfl)).2 (ex_eq_var wT t (termBelow_not_mem ht (by omega))) ?_
            let S1 := Form.eq (.var wT) t :: Form.eq (.var wJ) (.var hornJ) :: S0
            have hEqT : Prov S1 (.eq (.var wT) t) := assumeHead
            have hEqJ : Prov S1 (.eq (.var wJ) (.var hornJ)) := assume (Γ := S1) (by simp [S1])
            have hJltK : Prov S1 (.lt (.var wJ) (.var wK)) :=
              ltRwL (.var wK) (eqSymm hEqJ) (assume (Γ := S1) (by simp [S1, S0]))
            have hJltSL : Prov S1 (.lt (.var wJ) (.succ (.var wL))) :=
              ltTransCtx hJltK (assume (Γ := S1) (by simp [S1, S0]))
            have hBetJT : Prov S1 (betaAt hornQ (.var wB) (.var wC) (.var wJ) (.var wT)) :=
              beta_congr hornQ (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars]) (termBelow_not_mem ht (by omega))
                (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (eqRefl (.var wB)) (eqRefl (.var wC)) (eqSymm hEqJ) (eqSymm hEqT)
                (assume (Γ := S1) (by simp [S1, S0]))
            have hQInst := bAllE (Γ := S1) wY (.var wK) (.var wJ) (Q (.var wY))
              (by simp [Term.vars]; omega)
              ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega,
                ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
                 hPw_safe wY (.var wJ) (.var wU) (by simp [Term.vars]; omega)
                   (fun y hy hm => by simp [Term.vars] at hm; subst hm; exact hw_nb 7 hy)⟩⟩⟩
              (assume (Γ := S1) (p := ihAll) (by simp [S1, S0])) hJltK
            rw [show (Q (.var wY)).subst wY (.var wJ) = Q (.var wJ) by
              have hnfU : wY ∉ (Pw (.var wU)).freeVars := fun hm => by
                rcases hPw_free (.var wU) wY hm with h | h
                · simp [Term.vars] at h; omega
                · omega
              simp only [Q, Form.subst, Term.subst, show wL ≠ wY by omega, show wU ≠ wY by omega,
                show wB ≠ wY by omega, show wC ≠ wY by omega, ↓reduceIte,
                betaAt_subst (show hornQ ≠ wY by omega), form_subst_of_not_free _ wY _ hnfU]] at hQInst
            have hAllU := impE hQInst hJltSL
            have hInstT := allE wU (.var wT)
              (.imp (betaAt hornQ (.var wB) (.var wC) (.var wJ) (.var wU)) (Pw (.var wU)))
              ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
               hPw_safe wU (.var wT) (.var wU) (by simp [Term.vars]; omega)
                 (fun y hy hm => by simp [Term.vars] at hm; subst hm; exact hw_nb 8 hy)⟩ hAllU
            rw [show (Form.imp (betaAt hornQ (.var wB) (.var wC) (.var wJ) (.var wU)) (Pw (.var wU))).subst wU (.var wT) =
                .imp (betaAt hornQ (.var wB) (.var wC) (.var wJ) (.var wT)) (Pw (.var wT)) by
              simp [Form.subst, Term.subst, show wB ≠ wU by omega, show wC ≠ wU by omega, show wJ ≠ wU by omega,
                    betaAt_subst (show hornQ ≠ wU by omega), hPw_subst wU (.var wT) (.var wU) (by omega) (by omega)]] at hInstT
            have hPwT : Prov S1 (Pw (.var wT)) := impE hInstT hBetJT
            have hPwt : Prov S1 (Pw t) :=
              hPw_congr (by simp [Term.vars]; omega) (termBelow_not_mem ht (by omega)) hEqT hPwT
            exact cut hPwt (weakSub (fun f hf => by
              have heq' := List.mem_singleton.mp hf; subst heq'; exact List.mem_cons_self)
              (hPw_to_PAt t hvt (termBelow_not_mem ht (by omega))))
          have hPAt : Prov (hasBefore (.var wB) (.var wC) (.var wK) t :: Δ') (PAt vUser P t) :=
            weakSub (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact List.mem_cons_of_mem _ (hsub _ (by simp [Δ, Δ0]))
                · have heq' := List.mem_singleton.mp h2; subst heq'
                  exact List.mem_cons_of_mem _ (hsub _ (by simp [Δ, Δ0]))) hPAtBase
          exact andI hDer hPAt)
        HornBody.boundInBand_nil hv
        (fun y hy1 hy2 _ =>
          freshInCtx_cons (not_mem_freeVars_and
            (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
              (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (fun hm => by
              rcases HornBody.valid_eval_freeVars (P := fun w => w = wB ∨ w = wC ∨ w = wK)
                (fun t w hw => by
                  rcases hasBefore_freeVars (.var wB) (.var wC) (.var wK) t w hw with h | h | h | h
                  · exact Or.inl h
                  · simp [Term.vars] at h; exact Or.inr (Or.inl h)
                  · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
                  · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr h))) hv y hm with rfl | hnil | h
              · omega
              · exact nomatch hnil
              · omega)) (hBandΔ0 y hy1 (by omega)))
      exact cut (andER assumeHead) (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hm) hMono)
    have hStepΔ : Prov Δ (.all hornV (.imp
        (body.eval (fun u => .and (hornDerivable body u) (PAt vUser P u)))
        (PAt vUser P (.var hornV)))) :=
      weakSub (fun f hf => by simp [Δ, Δ0, Γ2, Γ1, hf]) hStep
    have hPAtV : Prov Δ (PAt vUser P (.var hornV)) :=
      impE (allE_self hornV _ hStepΔ) hBodyIH
    have hPwV : Prov Δ (Pw (.var hornV)) :=
      cut hPAtV (weakSub (fun f hf => by
        have heq' := List.mem_singleton.mp hf; subst heq'; exact List.mem_cons_self)
        (hPAt_to_Pw (.var hornV) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    exact hPw_congr (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hEqVU hPwV
  have hQL := allE wK (.var wL) (Q (.var wK))
    (hQ_safe (.var wL) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      (fun y hy hm => by simp [Term.vars] at hm; subst hm; exact hw_nb 2 hy)) hAllQ
  rw [hQ_sub (.var wL)] at hQL
  have hAllUL := impE hQL (ltSuccSelf (.var wL))
  have hInstV := allE wU (.var vUser)
    (.imp (betaAt hornQ (.var wB) (.var wC) (.var wL) (.var wU)) (Pw (.var wU)))
    ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
     hPw_safe wU (.var vUser) (.var wU) (by simp [Term.vars]; omega)
       (fun y hy hm => by simp [Term.vars] at hm; subst hm; exact hP_nb hy)⟩ hAllUL
  rw [show (Form.imp (betaAt hornQ (.var wB) (.var wC) (.var wL) (.var wU)) (Pw (.var wU))).subst wU (.var vUser) =
      .imp (betaAt hornQ (.var wB) (.var wC) (.var wL) (.var vUser)) (Pw (.var vUser)) by
    simp [Form.subst, Term.subst, show wB ≠ wU by omega, show wC ≠ wU by omega, show wL ≠ wU by omega,
          betaAt_subst (show hornQ ≠ wU by omega), hPw_subst wU (.var vUser) (.var wU) (by omega) (by omega)]] at hInstV
  have hPwVUser : Prov Γ2 (Pw (.var vUser)) := impE hInstV (andER assumeHead)
  exact cut hPwVUser (weakSub (fun f hf => by
    have heq' := List.mem_singleton.mp hf; subst heq'; exact List.mem_cons_self) hPw_to_P)

#print axioms hornDerivable_congr
#print axioms horn_elim
#print axioms horn_intro
#print axioms horn_ind

end PAKit.Horn
