import PAKit.PeelOmega3

/-!
# Buchholz Syntax & Environments Inside `BeeperPA.Spec.PA`

Defines and proves inside `BeeperPA.Spec.PA` (with zero custom axioms):
0. Tuple, quantifier-band, `CtxFreeBelow`, `exE*_high`/`exE*_low`, and `MaxN` utilities.
1. `ObjectCon` syntax Horn predicates matching `StairCore.ObjectCon` verbatim
   (`IsTermO`, `IsFormO`, `NotFreeTO`, `NotFreeFO`, `SafeSubstO`, `PaRankO`, `paRankO_le_code`).
2. Pair-coded lists & single-environment lookup (`MemL`, `SubL`, `LookupEnv`, `EnvBound`,
   `EnvOk`, `EnvEq`, `EnvAgreeExcept`).
-/
namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 0. Tuple, Quantifier-Band, and Horn Validity Utilities -/

/-- Dedicated binder band `[820, 828)` for non-Horn helper formulas (`Fold*`, `EnvEq`, etc.),
    disjoint from Horn-body local variables `hv0..hv7` (`800..807`). -/
macro "fb0" : term => `((820 : Nat))
macro "fb1" : term => `((821 : Nat))
macro "fb2" : term => `((822 : Nat))
macro "fb3" : term => `((823 : Nat))

abbrev pair4T (a b c d : Term) : Term := pairT (pair3T a b c) d
abbrev pair5T (a b c d e : Term) : Term := pairT (pair4T a b c d) e
abbrev pair6T (a b c d e f : Term) : Term := pairT (pair5T a b c d e) f

theorem termBelow_pair4T {N : Nat} {a b c d : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c) (hd : TermBelow N d) :
    TermBelow N (pair4T a b c d) :=
  termBelow_pairT (termBelow_pair3T ha hb hc) hd

theorem termBelow_pair5T {N : Nat} {a b c d e : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c) (hd : TermBelow N d) (he : TermBelow N e) :
    TermBelow N (pair5T a b c d e) :=
  termBelow_pairT (termBelow_pair4T ha hb hc hd) he

theorem termBelow_pair6T {N : Nat} {a b c d e f : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c) (hd : TermBelow N d) (he : TermBelow N e) (hf : TermBelow N f) :
    TermBelow N (pair6T a b c d e f) :=
  termBelow_pairT (termBelow_pair5T ha hb hc hd he) hf

theorem pair4T_subst (a b c d : Term) (x : Nat) (s : Term) :
    (pair4T a b c d).subst x s = pair4T (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) := by
  simp only [pair4T, Code.pairT_subst]

theorem pair5T_subst (a b c d e : Term) (x : Nat) (s : Term) :
    (pair5T a b c d e).subst x s = pair5T (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) (e.subst x s) := by
  simp only [pair5T, Code.pairT_subst]

theorem pair6T_subst (a b c d e f : Term) (x : Nat) (s : Term) :
    (pair6T a b c d e f).subst x s = pair6T (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) (e.subst x s) (f.subst x s) := by
  simp only [pair6T, Code.pairT_subst]

theorem pair4T_vars (a b c d : Term) (z : Nat) :
    z ∈ (pair4T a b c d).vars ↔ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars := by
  simp only [pair4T, pairT_vars, or_assoc]

theorem pair5T_vars (a b c d e : Term) (z : Nat) :
    z ∈ (pair5T a b c d e).vars ↔ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := by
  simp only [pair5T, pairT_vars, or_assoc]

theorem pair6T_vars (a b c d e f : Term) (z : Nat) :
    z ∈ (pair6T a b c d e f).vars ↔ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars ∨ z ∈ f.vars := by
  simp only [pair6T, pairT_vars, or_assoc]

theorem term_vars_num (n : Nat) : (Term.num n).vars = [] := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem tagT_subst (k : Nat) (a : Term) (x : Nat) (s : Term) :
    (tagT k a).subst x s = tagT k (a.subst x s) := by
  simp only [tagT, Code.pairT_subst, ND.term_subst_num]

theorem tagT_vars (k : Nat) (a : Term) (z : Nat) :
    z ∈ (tagT k a).vars ↔ z ∈ a.vars := by
  simp only [tagT, pairT_vars, term_vars_num, List.not_mem_nil, false_or]

theorem pair4_inj {Γ : List Form} {a1 b1 c1 d1 a2 b2 c2 d2 : Term}
    (h : Prov Γ (.eq (pair4T a1 b1 c1 d1) (pair4T a2 b2 c2 d2))) :
    Prov Γ (.and (.and (.and (.eq a1 a2) (.eq b1 b2)) (.eq c1 c2)) (.eq d1 d2)) :=
  andI (pair3_inj (pair_injL h)) (pair_injR h)

theorem pair4_congr {Γ : List Form} {a1 b1 c1 d1 a2 b2 c2 d2 : Term}
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hc : Prov Γ (.eq c1 c2)) (hd : Prov Γ (.eq d1 d2)) :
    Prov Γ (.eq (pair4T a1 b1 c1 d1) (pair4T a2 b2 c2 d2)) :=
  pair_congr (pair3_congr ha hb hc) hd

theorem pair5_congr {Γ : List Form} {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : Term}
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hc : Prov Γ (.eq c1 c2))
    (hd : Prov Γ (.eq d1 d2)) (he : Prov Γ (.eq e1 e2)) :
    Prov Γ (.eq (pair5T a1 b1 c1 d1 e1) (pair5T a2 b2 c2 d2 e2)) :=
  pair_congr (pair4_congr ha hb hc hd) he

theorem pair6_congr {Γ : List Form} {a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : Term}
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hc : Prov Γ (.eq c1 c2))
    (hd : Prov Γ (.eq d1 d2)) (he : Prov Γ (.eq e1 e2)) (hf : Prov Γ (.eq f1 f2)) :
    Prov Γ (.eq (pair6T a1 b1 c1 d1 e1 f1) (pair6T a2 b2 c2 d2 e2 f2)) :=
  pair_congr (pair5_congr ha hb hc hd he) hf

theorem tag_congr {Γ : List Form} (k : Nat) {a b : Term} (h : Prov Γ (.eq a b)) :
    Prov Γ (.eq (tagT k a) (tagT k b)) :=
  pair_congr (eqRefl (.num k)) h

theorem valid_term_num {bound : List Nat} (n : Nat) :
    ∀ z ∈ (Term.num n).vars, z = hornV ∨ z ∈ bound := fun _ hz => by
  simp [term_vars_num] at hz

theorem valid_term_tag {bound : List Nat} (k : Nat) {a : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (tagT k a).vars, z = hornV ∨ z ∈ bound := fun z hz =>
  ha z ((tagT_vars k a z).mp hz)

theorem valid_term_add {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (Term.add a b).vars, z = hornV ∨ z ∈ bound := fun z hz => by
  simp only [Term.vars, List.mem_append] at hz
  rcases hz with h | h; exact ha z h; exact hb z h

theorem valid_term_mul {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (Term.mul a b).vars, z = hornV ∨ z ∈ bound := fun z hz => by
  simp only [Term.vars, List.mem_append] at hz
  rcases hz with h | h; exact ha z h; exact hb z h

theorem valid_term_pair4 {bound : List Nat} {a b c d : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound)
    (hc : ∀ z ∈ c.vars, z = hornV ∨ z ∈ bound) (hd : ∀ z ∈ d.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (pair4T a b c d).vars, z = hornV ∨ z ∈ bound :=
  valid_term_pair (valid_term_pair3 ha hb hc) hd

theorem valid_term_pair5 {bound : List Nat} {a b c d e : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound)
    (hc : ∀ z ∈ c.vars, z = hornV ∨ z ∈ bound) (hd : ∀ z ∈ d.vars, z = hornV ∨ z ∈ bound)
    (he : ∀ z ∈ e.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (pair5T a b c d e).vars, z = hornV ∨ z ∈ bound :=
  valid_term_pair (valid_term_pair4 ha hb hc hd) he

theorem valid_term_pair6 {bound : List Nat} {a b c d e f : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound)
    (hc : ∀ z ∈ c.vars, z = hornV ∨ z ∈ bound) (hd : ∀ z ∈ d.vars, z = hornV ∨ z ∈ bound)
    (he : ∀ z ∈ e.vars, z = hornV ∨ z ∈ bound) (hf : ∀ z ∈ f.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (pair6T a b c d e f).vars, z = hornV ∨ z ∈ bound :=
  valid_term_pair (valid_term_pair5 ha hb hc hd he) hf

theorem valid_pure_lt {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    HornBody.Valid bound (.pure (.lt a b)) :=
  ⟨allBoundIn_lt _ _ _ _, fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h | h; exact ha z h; exact hb z h⟩

theorem valid_pure_le {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    HornBody.Valid bound (.pure (.le a b)) :=
  valid_pure_lt ha (valid_term_succ hb)

theorem valid_pure_ex {bound : List Nat} {x : Nat} {f : Form}
    (hlo : 800 ≤ x) (hhi : x < 906) (hf : HornBody.Valid (x :: bound) (.pure f)) :
    HornBody.Valid bound (.pure (.ex x f)) :=
  ⟨allBoundIn_ex hlo hhi hf.1, fun z hz => by
    have hmem : z ≠ x ∧ z ∈ f.freeVars := by
      simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
      exact ⟨hz.2, hz.1⟩
    rcases hf.2 z hmem.2 with rfl | hm
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hm with rfl | ht
      · exact absurd rfl hmem.1
      · exact Or.inr ht⟩

/-- Natural-number maximum relation `MaxN a b m`. -/
def MaxN (a b m : Term) : Form :=
  .or (.and (.le a b) (.eq m b)) (.and (.lt b a) (.eq m a))

theorem maxN_boundIn (a b m : Term) : AllBoundIn 800 906 (MaxN a b m) :=
  allBoundIn_or (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _))
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _))

theorem maxN_subst (a b m : Term) (x : Nat) (s : Term) :
    (MaxN a b m).subst x s = MaxN (a.subst x s) (b.subst x s) (m.subst x s) := by
  simp only [MaxN, Form.le, form_subst_or, form_subst_and, Form.subst, Term.subst]

theorem maxN_not_free {z : Nat} {a b m : Term}
    (ha : z ∉ a.vars) (hb : z ∉ b.vars) (hm : z ∉ m.vars) : z ∉ (MaxN a b m).freeVars :=
  not_mem_freeVars_or
    (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars, ha, hb]) (by simp [Form.freeVars, hm, hb]))
    (not_mem_freeVars_and (by simp [Form.freeVars, hb, ha]) (by simp [Form.freeVars, hm, ha]))

theorem maxN_valid {bound : List Nat} {a b m : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound)
    (hm : ∀ z ∈ m.vars, z = hornV ∨ z ∈ bound) : HornBody.Valid bound (.pure (MaxN a b m)) :=
  valid_pure_or (valid_pure_and (valid_pure_le ha hb) (valid_pure_eq hm hb))
    (valid_pure_and (valid_pure_lt hb ha) (valid_pure_eq hm ha))

theorem maxN_total {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (.ex hv0 (MaxN a b (.var hv0))) :=
  leOrGt a b
    (exI hv0 b (MaxN a b (.var hv0)) (safe_of_boundIn_below (maxN_boundIn _ _ _) hb) (by
      rw [maxN_subst, term_subst_of_not_free a hv0 b (termBelow_not_mem ha (by omega)),
        term_subst_of_not_free b hv0 b (termBelow_not_mem hb (by omega))]
      simp only [Term.subst, ↓reduceIte]
      exact orIL (andI assumeHead (eqRefl b))))
    (exI hv0 a (MaxN a b (.var hv0)) (safe_of_boundIn_below (maxN_boundIn _ _ _) ha) (by
      rw [maxN_subst, term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)),
        term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
      simp only [Term.subst, ↓reduceIte]
      exact orIR (andI assumeHead (eqRefl a))))

theorem maxN_unique {Γ : List Form} {a b m1 m2 : Term}
    (h1 : Prov Γ (MaxN a b m1)) (h2 : Prov Γ (MaxN a b m2)) : Prov Γ (.eq m1 m2) :=
  orE h1
    (orE (weakHead h2)
      (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
      (botE (negE (ltIrrefl a) (leLtTransCtx (andEL (weakHead assumeHead)) (andEL assumeHead)))))
    (orE (weakHead h2)
      (botE (negE (ltIrrefl a) (leLtTransCtx (andEL assumeHead) (andEL (weakHead assumeHead)))))
      (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead))))

theorem maxN_le_of_le_le {Γ : List Form} {a b m c : Term}
    (hm : Prov Γ (MaxN a b m)) (ha : Prov Γ (.le a c)) (hb : Prov Γ (.le b c)) : Prov Γ (.le m c) :=
  orE hm
    (leRwL c (eqSymm (andER assumeHead)) (weakHead hb))
    (leRwL c (eqSymm (andER assumeHead)) (weakHead ha))

theorem maxN_le_left {Γ : List Form} {a b m : Term} (hm : Prov Γ (MaxN a b m)) : Prov Γ (.le a m) :=
  orE hm (leRwR a (eqSymm (andER assumeHead)) (andEL assumeHead)) (leOfEq (eqSymm (andER assumeHead)))

theorem maxN_le_right {Γ : List Form} {a b m : Term} (hm : Prov Γ (MaxN a b m)) : Prov Γ (.le b m) :=
  orE hm (leOfEq (eqSymm (andER assumeHead))) (leRwR b (eqSymm (andER assumeHead)) (leOfLt (andEL assumeHead)))

theorem maxN_congr {Γ : List Form} {a1 b1 m1 a2 b2 m2 : Term}
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (hm : Prov Γ (.eq m1 m2))
    (h : Prov Γ (MaxN a1 b1 m1)) : Prov Γ (MaxN a2 b2 m2) :=
  orE h
    (orIL (andI (leRwL b2 (weakHead ha) (leRwR a1 (weakHead hb) (andEL assumeHead)))
      (eqTrans (eqSymm (weakHead hm)) (eqTrans (andER assumeHead) (weakHead hb)))))
    (orIR (andI (ltRwL a2 (weakHead hb) (ltRwR b1 (weakHead ha) (andEL assumeHead)))
      (eqTrans (eqSymm (weakHead hm)) (eqTrans (andER assumeHead) (weakHead ha)))))

/-- Helper: `not_mem_freeVars_ex` when the bound variable could match `z`. -/
theorem not_mem_freeVars_ex_if {z x : Nat} {A : Form}
    (h : z ≠ x → z ∉ A.freeVars) : z ∉ (Form.ex x A).freeVars :=
  if hx : z = x then not_mem_freeVars_ex (Or.inl hx) else not_mem_freeVars_ex (Or.inr (h hx))

theorem not_mem_freeVars_all_if {z x : Nat} {A : Form}
    (h : z ≠ x → z ∉ A.freeVars) : z ∉ (Form.all x A).freeVars :=
  if hx : z = x then not_mem_freeVars_all (Or.inl hx) else not_mem_freeVars_all (Or.inr (h hx))

theorem allBoundIn_iff {lo hi : Nat} {a b : Form} (ha : AllBoundIn lo hi a) (hb : AllBoundIn lo hi b) :
    AllBoundIn lo hi (.iff a b) :=
  allBoundIn_and (allBoundIn_imp ha hb) (allBoundIn_imp hb ha)

theorem allFreeBelow_iff {N : Nat} {a b : Form} (ha : AllFreeBelow N a) (hb : AllFreeBelow N b) :
    AllFreeBelow N (.iff a b) :=
  allFreeBelow_and (allFreeBelow_imp ha hb) (allFreeBelow_imp hb ha)

theorem allFreeBelow_le {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    AllFreeBelow N (.le a b) :=
  allFreeBelow_lt ha (termBelow_succ hb)

theorem allFreeBelow_maxN {N : Nat} {a b m : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hm : TermBelow N m) : AllFreeBelow N (MaxN a b m) :=
  allFreeBelow_or (allFreeBelow_and (allFreeBelow_le ha hb) (allFreeBelow_eq hm hb))
    (allFreeBelow_and (allFreeBelow_lt hb ha) (allFreeBelow_eq hm ha))

theorem allFreeBelow_bAll {N x : Nat} {u : Term} {a : Form}
    (hu : TermBelow N u) (ha : ∀ z ∈ a.freeVars, z = x ∨ z < N) : AllFreeBelow N (.bAll x u a) :=
  allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with (rfl | hu') | ha'
    · exact Or.inl rfl
    · exact Or.inr (hu z hu')
    · exact ha z ha'

theorem allFreeBelow_bEx {N x : Nat} {u : Term} {a : Form}
    (hu : TermBelow N u) (ha : ∀ z ∈ a.freeVars, z = x ∨ z < N) : AllFreeBelow N (.bEx x u a) :=
  allFreeBelow_ex fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with (rfl | hu') | ha'
    · exact Or.inl rfl
    · exact Or.inr (hu z hu')
    · exact ha z ha'

theorem allFreeBelow_subst {N x : Nat} {p : Form} {t : Term}
    (hp : ∀ z ∈ p.freeVars, z = x ∨ z < N) (ht : TermBelow N t) : AllFreeBelow N (p.subst x t) :=
  fun z hz => by
    rcases form_freeVars_subst_sub p x t hz with h1 | h2
    · rcases hp z h1.1 with rfl | hlt
      · exact absurd rfl h1.2
      · exact hlt
    · exact ht z h2

theorem allFreeBelow_ex_subst {N y1 v1 : Nat} {q : Form}
    (hq : AllFreeBelow N (.ex y1 q)) (hv : N ≤ v1) : AllFreeBelow (v1 + 1) (q.subst y1 (.var v1)) :=
  allFreeBelow_subst (fun z hz => by
    by_cases hzy : z = y1
    · exact Or.inl hzy
    · have hlt := hq z (by change z ∈ (q.freeVars.filter (· != y1)); simp [List.mem_filter, hz, hzy])
      exact Or.inr (by omega)) (termBelow_var (by omega))

/-- Every formula in `Γ` has all free variables `< N`. -/
def CtxFreeBelow (N : Nat) (Γ : List Form) : Prop := ∀ f ∈ Γ, AllFreeBelow N f

theorem ctxFreeBelow_nil (N : Nat) : CtxFreeBelow N [] := fun _ h => nomatch h
theorem ctxFreeBelow_cons {N : Nat} {a : Form} {Γ : List Form}
    (ha : AllFreeBelow N a) (hΓ : CtxFreeBelow N Γ) : CtxFreeBelow N (a :: Γ) := by
  intro f hf; rcases List.mem_cons.mp hf with rfl | hm; exact ha; exact hΓ f hm
theorem ctxFreeBelow_mono {M N : Nat} {Γ : List Form} (h : M ≤ N) (hΓ : CtxFreeBelow M Γ) :
    CtxFreeBelow N Γ := fun f hf => allFreeBelow_mono h (hΓ f hf)
theorem ctxFreeBelow_fresh {N z : Nat} {Γ : List Form} (hΓ : CtxFreeBelow N Γ) (hz : N ≤ z) :
    FreshInCtx z Γ := fun f hf => allFreeBelow_not_mem (hΓ f hf) hz

theorem exI_b {Γ : List Form} (x : Nat) (t : Term) (p : Form)
    (hp : AllBoundIn 800 906 p) (ht : TermBelow 800 t)
    (h : Prov Γ (p.subst x t)) : Prov Γ (.ex x p) :=
  exI x t p (safe_of_boundIn_below hp ht) h

/-- Unpack `∃ y, p` with `y ≥ 800` directly (no substitution; great for dead Horn branches). -/
theorem exE1_high {Γ : List Form} (y : Nat) {p q : Form}
    (hy : 800 ≤ y) (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hex : Prov Γ (.ex y p)) (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE y (ctxFreeBelow_fresh hΓ hy) (allFreeBelow_not_mem hq hy) hex hbody

theorem exE2_high {Γ : List Form} (y1 y2 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hex : Prov Γ (.ex y1 (.ex y2 p))) (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE1_high y1 hy1 hΓ hq hex
    (exE y2 (freshInCtx_cons (not_mem_freeVars_ex_self y2 _) (ctxFreeBelow_fresh hΓ hy2))
      (allFreeBelow_not_mem hq hy2) assumeHead
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

theorem exE3_high {Γ : List Form} (y1 y2 y3 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hy3 : 800 ≤ y3)
    (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 p)))) (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE2_high y1 y2 hy1 hy2 hΓ hq hex
    (exE y3 (freshInCtx_cons (not_mem_freeVars_ex_self y3 _) (ctxFreeBelow_fresh hΓ hy3))
      (allFreeBelow_not_mem hq hy3) assumeHead
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

theorem exE4_high {Γ : List Form} (y1 y2 y3 y4 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hy3 : 800 ≤ y3) (hy4 : 800 ≤ y4)
    (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 (.ex y4 p))))) (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE3_high y1 y2 y3 hy1 hy2 hy3 hΓ hq hex
    (exE y4 (freshInCtx_cons (not_mem_freeVars_ex_self y4 _) (ctxFreeBelow_fresh hΓ hy4))
      (allFreeBelow_not_mem hq hy4) assumeHead
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

/-- Unpack `∃ y, p` (`y ∈ [800, 906)`) into fresh `v` with `N ≤ v < 800`. -/
theorem exE1_low {Γ : List Form} {N : Nat} (y v : Nat) {p q : Form}
    (hex : Prov Γ (.ex y p)) (hy : 800 ≤ y) (hv : N ≤ v ∧ v < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y p))
    (hbody : CtxFreeBelow (v + 1) (p.subst y (.var v) :: Γ) → Prov (p.subst y (.var v) :: Γ) q) : Prov Γ q :=
  exE_as y v hex hBp hv.2
    (ctxFreeBelow_fresh hΓ (by omega)) (allFreeBelow_not_mem hq (by omega))
    (ctxFreeBelow_fresh hΓ hv.1) (allFreeBelow_not_mem hq hv.1)
    (fun hm => by
      have hne : v ≠ y := by omega
      have : v ∈ (Form.ex y p).freeVars := by
        simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨hm, hne⟩
      exact Nat.not_lt_of_ge hv.1 (hp v this))
    (hbody (ctxFreeBelow_cons (allFreeBelow_ex_subst hp hv.1) (ctxFreeBelow_mono (by omega) hΓ)))

theorem exE2_low {Γ : List Form} {N : Nat} (y1 y2 v1 v2 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 p))) (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hyne : y1 ≠ y2)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 p)))
    (hbody : Prov ((p.subst y1 (.var v1)).subst y2 (.var v2) :: Γ) q) : Prov Γ q :=
  exE2_as y1 y2 v1 v2 hex hy2 hyne hBp (by omega) hv.2.2 (by omega)
    (ctxFreeBelow_fresh hΓ (by omega)) (ctxFreeBelow_fresh hΓ (by omega))
    (allFreeBelow_not_mem hq (by omega)) (allFreeBelow_not_mem hq (by omega))
    (ctxFreeBelow_fresh hΓ hv.1) (ctxFreeBelow_fresh hΓ (by omega))
    (allFreeBelow_not_mem hq hv.1) (allFreeBelow_not_mem hq (by omega))
    (fun hm => by
      have : v1 ∈ (Form.ex y1 (.ex y2 p)).freeVars := by
        simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨⟨hm, by omega⟩, by omega⟩
      exact Nat.not_lt_of_ge hv.1 (hp v1 this))
    (fun hm => by
      have : v2 ∈ (Form.ex y1 (.ex y2 p)).freeVars := by
        simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨⟨hm, by omega⟩, by omega⟩
      exact Nat.not_lt_of_ge (show N ≤ v2 by omega) (hp v2 this))
    hbody

theorem exE3_low {Γ : List Form} {N : Nat} (y1 y2 y3 v1 v2 v3 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 p))))
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hylt : y1 < y2 ∧ y2 < y3)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 p))))
    (hbody : Prov (((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3) :: Γ) q) : Prov Γ q :=
  exE3_as y1 y2 y3 v1 v2 v3 hex hy2 hy3 hylt hBp hv.2
    ⟨ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega)⟩
    ⟨allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega)⟩
    ⟨ctxFreeBelow_fresh hΓ hv.1, ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega)⟩
    ⟨allFreeBelow_not_mem hq hv.1, allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega)⟩
    ⟨fun hm => Nat.not_lt_of_ge hv.1 (hp v1 (by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨⟨⟨hm, by omega⟩, by omega⟩, by omega⟩)),
     fun hm => Nat.not_lt_of_ge (show N ≤ v2 by omega) (hp v2 (by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨⟨⟨hm, by omega⟩, by omega⟩, by omega⟩)),
     fun hm => Nat.not_lt_of_ge (show N ≤ v3 by omega) (hp v3 (by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨⟨⟨hm, by omega⟩, by omega⟩, by omega⟩))⟩
    hbody

theorem exE4_low {Γ : List Form} {N : Nat} (y1 y2 y3 y4 v1 v2 v3 v4 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 (.ex y4 p)))))
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hy4 : 800 ≤ y4 ∧ y4 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 p)))))
    (hbody : Prov ((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4) :: Γ) q) : Prov Γ q :=
  exE4_as y1 y2 y3 y4 v1 v2 v3 v4 hex hy2 hy3 hy4 hylt hBp hv.2
    ⟨ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega)⟩
    ⟨allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega)⟩
    ⟨ctxFreeBelow_fresh hΓ hv.1, ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega), ctxFreeBelow_fresh hΓ (by omega)⟩
    ⟨allFreeBelow_not_mem hq hv.1, allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega), allFreeBelow_not_mem hq (by omega)⟩
    ⟨fun hm => Nat.not_lt_of_ge hv.1 (hp v1 (by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨⟨⟨⟨hm, by omega⟩, by omega⟩, by omega⟩, by omega⟩)),
     fun hm => Nat.not_lt_of_ge (show N ≤ v2 by omega) (hp v2 (by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨⟨⟨⟨hm, by omega⟩, by omega⟩, by omega⟩, by omega⟩)),
     fun hm => Nat.not_lt_of_ge (show N ≤ v3 by omega) (hp v3 (by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨⟨⟨⟨hm, by omega⟩, by omega⟩, by omega⟩, by omega⟩)),
     fun hm => Nat.not_lt_of_ge (show N ≤ v4 by omega) (hp v4 (by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨⟨⟨⟨hm, by omega⟩, by omega⟩, by omega⟩, by omega⟩))⟩
    hbody

/-- Introduce `PAt vUser P u` directly from `P.subst vUser u`. -/
theorem pAtI {Γ : List Form} (vUser : Nat) (P : Form) (u : Term)
    (hBP : AllBoundIn 800 906 P) (hu : TermBelow 800 u) (hvu : vUser ∉ u.vars)
    (hP : Prov Γ (P.subst vUser u)) : Prov Γ (PAt vUser P u) := by
  refine exI_b vUser u (.and (.eq (.var vUser) u) P) (allBoundIn_and (allBoundIn_eq _ _ _ _) hBP) hu ?_
  simp only [form_subst_and, Form.subst, Term.subst, ↓reduceIte, term_subst_of_not_free u vUser u hvu]
  exact andI (eqRefl u) hP

/-- Introduce `PAt vUser P u` from an arbitrary `w` satisfying `w = u` and `P.subst vUser w`. -/
theorem pAtI_eq {Γ : List Form} (vUser : Nat) (P : Form) (u w : Term)
    (hBP : AllBoundIn 800 906 P) (hw : TermBelow 800 w) (hvu : vUser ∉ u.vars)
    (heq : Prov Γ (.eq w u)) (hP : Prov Γ (P.subst vUser w)) : Prov Γ (PAt vUser P u) := by
  refine exI_b vUser w (.and (.eq (.var vUser) u) P) (allBoundIn_and (allBoundIn_eq _ _ _ _) hBP) hw ?_
  simp only [form_subst_and, Form.subst, Term.subst, ↓reduceIte, term_subst_of_not_free u vUser w hvu]
  exact andI heq hP

/-- Eliminate `PAt vUser P u` into `P.subst vUser t` when `u = t` and `t` is below 800. -/
theorem pAtE_eq {Γ : List Form} (vUser : Nat) (P : Form) (u t : Term)
    (hv800 : vUser < 800) (hBP : AllBoundIn 800 906 P) (ht : TermBelow 800 t)
    (hΓ : FreshInCtx vUser Γ) (htv : vUser ∉ t.vars)
    (heq : Prov Γ (.eq u t)) (hp : Prov Γ (PAt vUser P u)) : Prov Γ (P.subst vUser t) := by
  refine exE vUser hΓ (fun hm => by
    rcases form_freeVars_subst_sub P vUser t hm with h1 | h2
    · exact h1.2 rfl
    · exact htv h2) hp ?_
  have hvt : Prov (.and (.eq (.var vUser) u) P :: Γ) (.eq (.var vUser) t) :=
    eqTrans (andEL assumeHead) (weakHead heq)
  exact eqSubstCtx vUser (.var vUser) t P (safe_of_boundIn_below hBP (termBelow_var hv800))
    (safe_of_boundIn_below hBP ht) hvt (by rw [form_subst_self]; exact andER assumeHead)

/-- Eliminate `PAt vUser P u` directly when `vUser` is fresh in `Γ` and `q`. -/
theorem pAtE {Γ : List Form} (vUser : Nat) (P : Form) (u : Term) {q : Form}
    (hΓ : FreshInCtx vUser Γ) (hq : vUser ∉ q.freeVars)
    (hp : Prov Γ (PAt vUser P u))
    (hbody : Prov (.and (.eq (.var vUser) u) P :: Γ) q) : Prov Γ q :=
  exE vUser hΓ hq hp hbody

/-- Quick contradiction from `tagT k1 a = tagT k2 b` when `k1 ≠ k2`. -/
theorem tag_contra {Γ : List Form} {k1 k2 : Nat} (hne : k1 ≠ k2) {a b : Term} {q : Form}
    (h : Prov Γ (.eq (tagT k1 a) (tagT k2 b))) : Prov Γ q :=
  botE (negE (tag_disj hne a b) h)

theorem allFreeBelow_or_left {N : Nat} {a b : Form} (h : AllFreeBelow N (.or a b)) : AllFreeBelow N a :=
  fun z hz => h z (by simp only [Form.or, Form.freeVars, List.mem_append]; exact Or.inl hz)

theorem allFreeBelow_or_right {N : Nat} {a b : Form} (h : AllFreeBelow N (.or a b)) : AllFreeBelow N b :=
  fun z hz => h z (by simp only [Form.or, Form.freeVars, List.mem_append]; exact Or.inr hz)

theorem allFreeBelow_horn_eval {N : Nat} {body : HornBody} (hv : body.Valid []) {t : Term}
    (ht : TermBelow N t) : AllFreeBelow N ((body.eval (hornDerivable body)).subst hornV t) := by
  intro z hz
  rcases form_freeVars_subst_sub _ hornV t hz with ⟨hmem, hne⟩ | htv
  · have h := HornBody.valid_eval_freeVars (P := fun _ => False)
      (fun u w hw => Or.inl (hornDerivable_freeVars hv u w hw)) hv z hmem
    rcases h with rfl | hnil | hf
    · exact absurd rfl hne
    · exact nomatch hnil
    · exact False.elim hf
  · exact ht z htv

theorem orE3 {Γ : List Form} {a b c q : Form} (h : Prov Γ (.or a (.or b c)))
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) : Prov Γ q :=
  orE h ha (orE assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc))

theorem orE4 {Γ : List Form} {a b c d q : Form} (h : Prov Γ (.or a (.or b (.or c d))))
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) (hd : Prov (d :: Γ) q) : Prov Γ q :=
  orE h ha (orE3 assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hd))

theorem orE5 {Γ : List Form} {a b c d e q : Form} (h : Prov Γ (.or a (.or b (.or c (.or d e)))))
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q)
    (hd : Prov (d :: Γ) q) (he : Prov (e :: Γ) q) : Prov Γ q :=
  orE h ha (orE4 assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hd)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) he))

theorem orE6 {Γ : List Form} {a b c d e f q : Form} (h : Prov Γ (.or a (.or b (.or c (.or d (.or e f))))))
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q)
    (hd : Prov (d :: Γ) q) (he : Prov (e :: Γ) q) (hf : Prov (f :: Γ) q) : Prov Γ q :=
  orE h ha (orE5 assumeHead
    (weakSub (fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)
    (weakSub (fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc)
    (weakSub (fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hd)
    (weakSub (fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) he)
    (weakSub (fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hf))

theorem orE2_head {Γ : List Form} {a b q : Form} (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) : Prov (.or a b :: Γ) q :=
  orE assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) ha)
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb)

theorem orE3_head {Γ : List Form} {a b c q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) : Prov (.or a (.or b c) :: Γ) q :=
  orE2_head ha (orE2_head hb hc)

theorem orE4_head {Γ : List Form} {a b c d q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) (hd : Prov (d :: Γ) q) :
    Prov (.or a (.or b (.or c d)) :: Γ) q :=
  orE2_head ha (orE3_head hb hc hd)

theorem orE5_head {Γ : List Form} {a b c d e q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q)
    (hd : Prov (d :: Γ) q) (he : Prov (e :: Γ) q) : Prov (.or a (.or b (.or c (.or d e))) :: Γ) q :=
  orE2_head ha (orE4_head hb hc hd he)

theorem orE6_head {Γ : List Form} {a b c d e f q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q)
    (hd : Prov (d :: Γ) q) (he : Prov (e :: Γ) q) (hf : Prov (f :: Γ) q) :
    Prov (.or a (.or b (.or c (.or d (.or e f)))) :: Γ) q :=
  orE2_head ha (orE5_head hb hc hd he hf)

theorem exE1_high_head {Γ : List Form} (y : Nat) {p q : Form}
    (hy : 800 ≤ y) (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hbody : Prov (p :: Γ) q) : Prov (.ex y p :: Γ) q :=
  exE y (freshInCtx_cons (not_mem_freeVars_ex_self y p) (ctxFreeBelow_fresh hΓ hy))
    (allFreeBelow_not_mem hq hy) assumeHead
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

theorem exE2_high_head {Γ : List Form} (y1 y2 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hbody : Prov (p :: Γ) q) : Prov (.ex y1 (.ex y2 p) :: Γ) q :=
  exE1_high_head y1 hy1 hΓ hq (exE1_high_head y2 hy2 hΓ hq hbody)

theorem exE3_high_head {Γ : List Form} (y1 y2 y3 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hy3 : 800 ≤ y3)
    (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hbody : Prov (p :: Γ) q) : Prov (.ex y1 (.ex y2 (.ex y3 p)) :: Γ) q :=
  exE1_high_head y1 hy1 hΓ hq (exE2_high_head y2 y3 hy2 hy3 hΓ hq hbody)

theorem exE4_high_head {Γ : List Form} (y1 y2 y3 y4 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hy3 : 800 ≤ y3) (hy4 : 800 ≤ y4)
    (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hbody : Prov (p :: Γ) q) : Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 p))) :: Γ) q :=
  exE1_high_head y1 hy1 hΓ hq (exE3_high_head y2 y3 y4 hy2 hy3 hy4 hΓ hq hbody)

theorem exE5_high_head {Γ : List Form} (y1 y2 y3 y4 y5 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hy3 : 800 ≤ y3) (hy4 : 800 ≤ y4) (hy5 : 800 ≤ y5)
    (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hbody : Prov (p :: Γ) q) : Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 p)))) :: Γ) q :=
  exE1_high_head y1 hy1 hΓ hq (exE4_high_head y2 y3 y4 y5 hy2 hy3 hy4 hy5 hΓ hq hbody)

theorem exE1_low_head {Γ : List Form} {N : Nat} (y v : Nat) {p q : Form}
    (hy : 800 ≤ y) (hv : N ≤ v ∧ v < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y p))
    (hbody : Prov (p.subst y (.var v) :: Γ) q) : Prov (.ex y p :: Γ) q :=
  exE1_low y v assumeHead hy hv hBp (ctxFreeBelow_cons hp hΓ) hq hp fun _ =>
    weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody

theorem exE2_low_head {Γ : List Form} {N : Nat} (y1 y2 v1 v2 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hyne : y1 ≠ y2)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 p)))
    (hbody : Prov ((p.subst y1 (.var v1)).subst y2 (.var v2) :: Γ) q) : Prov (.ex y1 (.ex y2 p) :: Γ) q :=
  exE2_low y1 y2 v1 v2 assumeHead hy1 hy2 hyne hv hBp (ctxFreeBelow_cons hp hΓ) hq hp
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

theorem exE3_low_head {Γ : List Form} {N : Nat} (y1 y2 y3 v1 v2 v3 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hylt : y1 < y2 ∧ y2 < y3)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 p))))
    (hbody : Prov (((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 p)) :: Γ) q :=
  exE3_low y1 y2 y3 v1 v2 v3 assumeHead hy1 hy2 hy3 hylt hv hBp (ctxFreeBelow_cons hp hΓ) hq hp
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

theorem exE4_low_head {Γ : List Form} {N : Nat} (y1 y2 y3 y4 v1 v2 v3 v4 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hy4 : 800 ≤ y4 ∧ y4 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 p)))))
    (hbody : Prov ((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 p))) :: Γ) q :=
  exE4_low y1 y2 y3 y4 v1 v2 v3 v4 assumeHead hy1 hy2 hy3 hy4 hylt hv hBp (ctxFreeBelow_cons hp hΓ) hq hp
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

theorem exE5_low_head {Γ : List Form} {N : Nat} (y1 y2 y3 y4 y5 v1 v2 v3 v4 v5 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hy4 : 800 ≤ y4 ∧ y4 < 906) (hy5 : 800 ≤ y5 ∧ y5 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4 ∧ y4 < y5)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < v5 ∧ v5 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 p))))))
    (hbody : Prov (((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 p)))) :: Γ) q := by
  refine exE1_low_head y1 v1 hy1 ⟨hv.1, by omega⟩
    (allBoundIn_ex hy2.1 hy2.2 (allBoundIn_ex hy3.1 hy3.2 (allBoundIn_ex hy4.1 hy4.2 (allBoundIn_ex hy5.1 hy5.2 hBp)))) hΓ hq hp ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (.ex y3 (.ex y4 (.ex y5 (p.subst y1 (.var v1)))))) := by
    rw [← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE4_low_head y2 y3 y4 y5 v2 v3 v4 v5 hy2.1 hy3 hy4 hy5 ⟨hylt.2.1, hylt.2.2.1, hylt.2.2.2⟩ ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

/-- Unpack `∃ y, p` with `AllBoundIn 700 906 p` into fresh `v < 700` (works with `PAt 795` and `700..779` binders). -/
theorem exE_as_700 {Γ : List Form} (y v : Nat) {p q : Form}
    (hex : Prov Γ (.ex y p)) (hBp : AllBoundIn 700 906 p) (hv700 : v < 700)
    (hyΓ : FreshInCtx y Γ) (hyq : y ∉ q.freeVars)
    (hvΓ : FreshInCtx v Γ) (hvq : v ∉ q.freeVars) (hvp : v ∉ p.freeVars)
    (hbody : Prov (p.subst y (.var v) :: Γ) q) : Prov Γ q := by
  refine exE y hyΓ hyq hex ?_
  have hExV : Prov (p :: Γ) (.ex v (.eq (.var v) (.var y))) :=
    exI v (.var y) (.eq (.var v) (.var y)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
  refine exE v (freshInCtx_cons hvp hvΓ) hvq hExV ?_
  have hSub : Prov (.eq (.var v) (.var y) :: p :: Γ) (p.subst y (.var v)) :=
    eqSubstCtx y (.var y) (.var v) p
      (safe_self y p) (safe_of_boundIn_below hBp (termBelow_var hv700))
      (eqSymm assumeHead) (by rw [form_subst_self]; exact weakHead assumeHead)
  exact cut hSub (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hbody)

theorem exE1_700_head {Γ : List Form} {N : Nat} (y v : Nat) {p q : Form}
    (hy : 700 ≤ y) (hv : N ≤ v ∧ v < 700) (hBp : AllBoundIn 700 906 p)
    (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q) (hp : AllFreeBelow N (.ex y p))
    (hbody : CtxFreeBelow (v + 1) (p.subst y (.var v) :: Γ) → Prov (p.subst y (.var v) :: Γ) q) :
    Prov (.ex y p :: Γ) q :=
  exE_as_700 y v assumeHead hBp hv.2
    (freshInCtx_cons (not_mem_freeVars_ex_self y p) (ctxFreeBelow_fresh hΓ (by omega)))
    (allFreeBelow_not_mem hq (by omega))
    (freshInCtx_cons (allFreeBelow_not_mem hp hv.1) (ctxFreeBelow_fresh hΓ hv.1))
    (allFreeBelow_not_mem hq hv.1)
    (fun hm => Nat.not_lt_of_ge hv.1 (hp v (by change v ∈ (p.freeVars.filter (· != y)); simp [List.mem_filter, hm, show v ≠ y by omega])))
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      (hbody (ctxFreeBelow_cons (allFreeBelow_ex_subst hp hv.1) (ctxFreeBelow_mono (by omega) hΓ))))

theorem exE2_700_head {Γ : List Form} {N : Nat} (y1 y2 v1 v2 : Nat) {p q : Form}
    (hy1 : 700 ≤ y1) (hy2 : 700 ≤ y2 ∧ y2 < 906) (hyne : y1 ≠ y2)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < 700) (hBp : AllBoundIn 700 906 p)
    (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q) (hp : AllFreeBelow N (.ex y1 (.ex y2 p)))
    (hbody : CtxFreeBelow (v2 + 1) ((p.subst y1 (.var v1)).subst y2 (.var v2) :: Γ) →
      Prov ((p.subst y1 (.var v1)).subst y2 (.var v2) :: Γ) q) : Prov (.ex y1 (.ex y2 p) :: Γ) q := by
  refine exE1_700_head y1 v1 hy1 ⟨hv.1, by omega⟩ (allBoundIn_ex hy2.1 hy2.2 hBp) hΓ hq hp fun _ => ?_
  rw [form_subst_ex_ne (Ne.symm hyne)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (p.subst y1 (.var v1))) := by
    rw [← form_subst_ex_ne (Ne.symm hyne)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE1_700_head y2 v2 hy2.1 ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

theorem exE3_700_head {Γ : List Form} {N : Nat} (y1 y2 y3 v1 v2 v3 : Nat) {p q : Form}
    (hy1 : 700 ≤ y1) (hy2 : 700 ≤ y2 ∧ y2 < 906) (hy3 : 700 ≤ y3 ∧ y3 < 906) (hylt : y1 < y2 ∧ y2 < y3)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < 700) (hBp : AllBoundIn 700 906 p)
    (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q) (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 p))))
    (hbody : CtxFreeBelow (v3 + 1) (((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3) :: Γ) →
      Prov (((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 p)) :: Γ) q := by
  refine exE1_700_head y1 v1 hy1 ⟨hv.1, by omega⟩ (allBoundIn_ex hy2.1 hy2.2 (allBoundIn_ex hy3.1 hy3.2 hBp)) hΓ hq hp fun _ => ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (.ex y3 (p.subst y1 (.var v1)))) := by
    rw [← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE2_700_head y2 y3 v2 v3 hy2.1 hy3 (by omega) ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

theorem exE4_700_head {Γ : List Form} {N : Nat} (y1 y2 y3 y4 v1 v2 v3 v4 : Nat) {p q : Form}
    (hy1 : 700 ≤ y1) (hy2 : 700 ≤ y2 ∧ y2 < 906) (hy3 : 700 ≤ y3 ∧ y3 < 906) (hy4 : 700 ≤ y4 ∧ y4 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 700) (hBp : AllBoundIn 700 906 p)
    (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q) (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 p)))))
    (hbody : CtxFreeBelow (v4 + 1) ((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4) :: Γ) →
      Prov ((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 p))) :: Γ) q := by
  refine exE1_700_head y1 v1 hy1 ⟨hv.1, by omega⟩
    (allBoundIn_ex hy2.1 hy2.2 (allBoundIn_ex hy3.1 hy3.2 (allBoundIn_ex hy4.1 hy4.2 hBp))) hΓ hq hp fun _ => ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (.ex y3 (.ex y4 (p.subst y1 (.var v1))))) := by
    rw [← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE3_700_head y2 y3 y4 v2 v3 v4 hy2.1 hy3 hy4 ⟨hylt.2.1, hylt.2.2⟩ ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

theorem exE5_700_head {Γ : List Form} {N : Nat} (y1 y2 y3 y4 y5 v1 v2 v3 v4 v5 : Nat) {p q : Form}
    (hy1 : 700 ≤ y1) (hy2 : 700 ≤ y2 ∧ y2 < 906) (hy3 : 700 ≤ y3 ∧ y3 < 906) (hy4 : 700 ≤ y4 ∧ y4 < 906) (hy5 : 700 ≤ y5 ∧ y5 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4 ∧ y4 < y5)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < v5 ∧ v5 < 700) (hBp : AllBoundIn 700 906 p)
    (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q) (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 p))))))
    (hbody : CtxFreeBelow (v5 + 1) (((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5) :: Γ) →
      Prov (((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 p)))) :: Γ) q := by
  refine exE1_700_head y1 v1 hy1 ⟨hv.1, by omega⟩
    (allBoundIn_ex hy2.1 hy2.2 (allBoundIn_ex hy3.1 hy3.2 (allBoundIn_ex hy4.1 hy4.2 (allBoundIn_ex hy5.1 hy5.2 hBp)))) hΓ hq hp fun _ => ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (.ex y3 (.ex y4 (.ex y5 (p.subst y1 (.var v1)))))) := by
    rw [← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE4_700_head y2 y3 y4 y5 v2 v3 v4 v5 hy2.1 hy3 hy4 hy5 ⟨hylt.2.1, hylt.2.2.1, hylt.2.2.2⟩ ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

/-- Clean `PAt` elimination for `horn_ind_closed` (binder `795`). -/
theorem pAtE_795 {Γ : List Form} (P : Form) (u : Term)
    (hBP : AllBoundIn 700 906 P) (hP795 : 795 ∉ boundVars P) (hP1 : AllFreeBelow 1 P)
    (hu : TermBelow 700 u) (hΓ : CtxFreeBelow 700 Γ)
    (hp : Prov Γ (PAt 795 (P.subst 0 (.var 795)) u)) : Prov Γ (P.subst 0 u) := by
  have h795f : 795 ∉ P.freeVars := allFreeBelow_not_mem hP1 (by omega)
  have hQnf : 795 ∉ (P.subst 0 u).freeVars := fun hm => by
    rcases form_freeVars_subst_sub P 0 u hm with h1 | h2
    · exact h795f h1.1
    · exact termBelow_not_mem hu (by omega) h2
  refine exE 795 (ctxFreeBelow_fresh hΓ (by omega)) hQnf hp ?_
  have hBP' : AllBoundIn 700 906 (P.subst 0 (.var 795)) := fun z hz => by rw [boundVars_subst] at hz; exact hBP z hz
  have hSub : Prov (.and (.eq (.var 795) u) (P.subst 0 (.var 795)) :: Γ) ((P.subst 0 (.var 795)).subst 795 u) :=
    eqSubstCtx 795 (.var 795) u (P.subst 0 (.var 795))
      (safe_self 795 _) (safe_of_boundIn_below hBP' hu) (andEL assumeHead)
      (by rw [form_subst_self]; exact andER assumeHead)
  rw [form_subst_comp_not_mem P 0 795 u h795f hP795] at hSub
  exact hSub

theorem horn_subst {body : HornBody} (hv : body.Valid []) {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (t s : Term) :
    (hornDerivable body t).subst x s = hornDerivable body (t.subst x s) :=
  hornDerivable_subst hv t hx s

theorem horn_elim_head {Γ : List Form} {body : HornBody} (hv : body.Valid []) {t : Term} {q : Form}
    (ht : TermBelow 800 t)
    (h : Prov (((body.eval (hornDerivable body)).subst hornV t) :: Γ) q) :
    Prov (hornDerivable body t :: Γ) q :=
  cut (horn_elim hv ht assumeHead) (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) h)

/-- Ergonomic closed Horn induction: target is `.var 1` (`< 700`) and IH uses `PAt 795 (P.subst 0 (.var 795))`. -/
theorem horn_ind_closed {body : HornBody} (hv : body.Valid []) (P : Form)
    (hBP : AllBoundIn 700 906 P) (hP795 : 795 ∉ boundVars P) (hP1 : AllFreeBelow 1 P)
    (hStep : Prov [((body.eval (fun u => .and (hornDerivable body u) (PAt 795 (P.subst 0 (.var 795)) u))).subst hornV (.var 1))]
      (P.subst 0 (.var 1))) :
    Derives (.all 0 (.imp (hornDerivable body (.var 0)) P)) := by
  let P' := P.subst 0 (.var 795)
  have h795f : 795 ∉ P.freeVars := allFreeBelow_not_mem hP1 (by omega)
  have hBP' : AllBoundIn 700 906 P' := fun z hz => by rw [boundVars_subst] at hz; exact hBP z hz
  have hP'nb : 795 ∉ boundVars P' := by rw [boundVars_subst]; exact hP795
  have hP'free : ∀ z ∈ P'.freeVars, z < 800 := fun z hz => by
    rcases form_freeVars_subst_sub P 0 (.var 795) hz with h1 | h2
    · exact Nat.lt_trans (hP1 z h1.1) (by omega)
    · simp [Term.vars] at h2; omega
  have hPAtB : ∀ u, AllBoundIn 700 906 (.and (hornDerivable body u) (PAt 795 P' u)) := fun u =>
    allBoundIn_and (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn hv u))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) hBP'))
  have hPAtFree : ∀ u z, z ∈ (Form.and (hornDerivable body u) (PAt 795 P' u)).freeVars → z ∈ u.vars ∨ False := fun u z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Or.inl (hornDerivable_freeVars hv u z h1)
    · simp only [PAt, Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
        List.mem_append, Term.vars, List.mem_singleton] at h2
      rcases h2.1 with (rfl | hu) | hp
      · exact absurd rfl h2.2
      · exact Or.inl hu
      · rcases form_freeVars_subst_sub P 0 (.var 795) hp with ha | hb
        · have := hP1 z ha.1; exact absurd (by omega) ha.2
        · simp [Term.vars] at hb; exact absurd hb h2.2
  have hEvBound : AllBoundIn 700 906 (body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u))) := by
    have go : ∀ {bd : List Nat} {b : HornBody}, b.Valid bd → AllBoundIn 700 906 (b.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u))) := by
      intro bd b
      induction b generalizing bd with
      | pure f => intro h; exact allBoundIn_mono (by omega) (by omega) h.1
      | req t => intro _; exact hPAtB t
      | and a b iha ihb => intro h; exact allBoundIn_and (iha h.1) (ihb h.2)
      | or a b iha ihb => intro h; exact allBoundIn_or (iha h.1) (ihb h.2)
      | ex x a iha => intro h; exact allBoundIn_ex (by have := h.1; omega) (by have := h.2.1; omega) (iha h.2.2.2)
    exact go hv
  have hEv1nf : 1 ∉ (body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u))).freeVars := fun hm => by
    rcases HornBody.valid_eval_freeVars hPAtFree hv 1 hm with h1 | h2 | h3
    · omega
    · exact nomatch h2
    · exact False.elim h3
  have hPAt1nf : 1 ∉ (PAt 795 P' (.var hornV)).freeVars := fun hm => by
    have := hPAtFree (.var hornV) 1 (by simp only [Form.and, Form.freeVars, List.mem_append]; exact Or.inr hm)
    rcases this with h1 | h2
    · simp [Term.vars] at h1
    · exact False.elim h2
  have hMain : Derives (.all 795 (.imp (hornDerivable body (.var 795)) P')) := by
    refine horn_ind hv 795 (by omega) P' hP'nb hP'free (freshInCtx_nil _) (fun _ _ => freshInCtx_nil _) ?_
    refine allI hornV (freshInCtx_nil _) (impI ?_)
    have hEx1 : Prov [body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u))] (.ex 1 (.eq (.var 1) (.var hornV))) :=
      exI 1 (.var hornV) (.eq (.var 1) (.var hornV)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
    refine exE 1 (freshInCtx_cons hEv1nf (freshInCtx_nil _)) hPAt1nf hEx1 ?_
    have hSubEv : Prov (.eq (.var 1) (.var hornV) :: body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u)) :: [])
        ((body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u))).subst hornV (.var 1)) :=
      eqSubstCtx hornV (.var hornV) (.var 1)
        (body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u)))
        (safe_self hornV _) (safe_of_boundIn_below hEvBound (termBelow_var (by omega)))
        (eqSymm assumeHead) (by rw [form_subst_self]; exact weakHead assumeHead)
    have hP1v : Prov (.eq (.var 1) (.var hornV) :: body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u)) :: []) (P.subst 0 (.var 1)) :=
      cut hSubEv (weakSub (fun f hf => by have := List.mem_singleton.mp hf; subst this; exact List.mem_cons_self) hStep)
    have hP'1v : Prov (.eq (.var 1) (.var hornV) :: body.eval (fun u => .and (hornDerivable body u) (PAt 795 P' u)) :: []) (P'.subst 795 (.var 1)) := by
      rw [show P'.subst 795 (.var 1) = P.subst 0 (.var 1) from form_subst_comp_not_mem P 0 795 (.var 1) h795f hP795]
      exact hP1v
    refine exI 795 (.var 1) (.and (.eq (.var 795) (.var hornV)) P')
      (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) hBP') (termBelow_var (by omega))) ?_
    simp only [form_subst_and, Form.subst, Term.subst, ↓reduceIte, show hornV ≠ 795 by omega]
    exact andI assumeHead hP'1v
  refine allI 0 (freshInCtx_nil _) ?_
  have hInst := allE (Γ := []) 795 (.var 0) (.imp (hornDerivable body (.var 795)) P')
    (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn hv _)) hBP') (termBelow_var (by omega))) hMain
  simp only [Form.subst, horn_subst hv (x := 795) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hInst
  rw [form_subst_comp_not_mem P 0 795 (.var 0) h795f hP795, form_subst_self] at hInst
  exact hInst

theorem allFreeBelow_horn_ind_eval {body : HornBody} (hv : body.Valid []) (P : Form)
    (hP1 : AllFreeBelow 1 P) {N : Nat} (hN : 1 < N) :
    AllFreeBelow N ((body.eval (fun u => .and (hornDerivable body u) (PAt 795 (P.subst 0 (.var 795)) u))).subst hornV (.var 1)) := by
  intro z hz
  rcases form_freeVars_subst_sub _ hornV (.var 1) hz with ⟨hmem, hne⟩ | h1
  · have hPAtFree : ∀ u w, w ∈ (Form.and (hornDerivable body u) (PAt 795 (P.subst 0 (.var 795)) u)).freeVars → w ∈ u.vars ∨ False := fun u w hw => by
      simp only [Form.and, Form.freeVars, List.mem_append] at hw
      rcases hw with ha | hb
      · exact Or.inl (hornDerivable_freeVars hv u w ha)
      · simp only [PAt, Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
          List.mem_append, Term.vars, List.mem_singleton] at hb
        rcases hb.1 with (rfl | hu) | hp
        · exact absurd rfl hb.2
        · exact Or.inl hu
        · rcases form_freeVars_subst_sub P 0 (.var 795) hp with h1' | h2'
          · have := hP1 w h1'.1; exact absurd (by omega) h1'.2
          · simp [Term.vars] at h2'; exact absurd h2' hb.2
    rcases HornBody.valid_eval_freeVars hPAtFree hv z hmem with rfl | hnil | hf
    · exact absurd rfl hne
    · exact nomatch hnil
    · exact False.elim hf
  · simp [Term.vars] at h1; omega

/-- Binary-predicate wrapper for `horn_ind_closed` on `pairT a b` predicates. -/
def P2 (Q : Form) : Form :=
  .all 700 (.all 701 (.imp (.eq (.var 0) (pairT (.var 700) (.var 701))) ((Q.subst 0 (.var 700)).subst 1 (.var 701))))

abbrev Q2At (Q : Form) (a b : Term) : Form :=
  (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 700 a).subst 701 b

theorem p2_boundIn {Q : Form} (hBQ : AllBoundIn 702 906 Q) : AllBoundIn 700 906 (P2 Q) :=
  allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_eq _ _ _ _)
      (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hBQ z hz)))

theorem p2_not_795 {Q : Form} (hQ795 : 795 ∉ boundVars Q) : 795 ∉ boundVars (P2 Q) := by
  simp only [P2, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil, boundVars_subst, not_or]
  exact ⟨by omega, by omega, not_false, hQ795⟩

theorem p2_freeBelow1 {Q : Form} (hQ2 : AllFreeBelow 2 Q) : AllFreeBelow 1 (P2 Q) :=
  allFreeBelow_all fun w hw => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
      List.mem_append, pairT_vars, Term.vars, List.mem_singleton] at hw
    rcases hw.1 with (rfl | (rfl | rfl)) | hq
    · exact Or.inr (by omega)
    · exact Or.inl rfl
    · exact absurd rfl hw.2
    · rcases form_freeVars_subst_sub _ 1 (.var 701) hq with h1 | h2
      · rcases form_freeVars_subst_sub Q 0 (.var 700) h1.1 with ha | hb
        · have := hQ2 w ha.1; omega
        · simp [Term.vars] at hb; exact Or.inl hb
      · simp [Term.vars] at h2; exact absurd h2 hw.2

theorem p2_subst0 (Q : Form) (t : Term) :
    (P2 Q).subst 0 t =
    .all 700 (.all 701 (.imp (.eq t (pairT (.var 700) (.var 701))) ((Q.subst 0 (.var 700)).subst 1 (.var 701)))) := by
  have hQ0 : 0 ∉ ((Q.subst 0 (.var 700)).subst 1 (.var 701)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ 1 (.var 701) hm with h1 | h2
    · rcases form_freeVars_subst_sub Q 0 (.var 700) h1.1 with ha | hb
      · exact ha.2 rfl
      · simp [Term.vars] at hb
    · simp [Term.vars] at h2
  simp only [P2, Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega,
    Horn.form_subst_of_not_free _ 0 t hQ0]

theorem p2_mk {Γ : List Form} {Q : Form} {a b : Term}
    (hBQ : AllBoundIn 702 906 Q) (hΓ : CtxFreeBelow 700 Γ)
    (ha : TermBelow 700 a) (hb : TermBelow 700 b)
    (heq : Prov Γ (.eq (.var 1) (pairT a b))) (hq : Prov Γ (Q2At Q a b)) :
    Prov Γ ((P2 Q).subst 0 (.var 1)) := by
  rw [p2_subst0]
  refine allI 700 (ctxFreeBelow_fresh hΓ (by omega)) (allI 701 (ctxFreeBelow_fresh hΓ (by omega)) (impI ?_))
  have hpeq : Prov _ (.eq (pairT a b) (pairT (.var 700) (.var 701))) := eqTrans (eqSymm (weakHead heq)) assumeHead
  have h700 : Prov _ (.eq a (.var 700)) := pair_injL hpeq
  have h701 : Prov _ (.eq b (.var 701)) := pair_injR hpeq
  have hBQ' : AllBoundIn 702 906 ((Q.subst 0 (.var 700)).subst 1 (.var 701)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have hBQ'' : AllBoundIn 702 906 (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 700 a) :=
    fun z hz => by rw [boundVars_subst] at hz; exact hBQ' z hz
  have h1 : Prov _ ((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 700 a).subst 701 (.var 701)) :=
    eqSubstCtx 701 b (.var 701) (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 700 a)
      (safe_of_boundIn_below hBQ'' (termBelow_mono (by omega) hb))
      (safe_of_boundIn_below hBQ'' (termBelow_var (by omega))) h701 (weakHead hq)
  rw [form_subst_self] at h1
  have h2 : Prov _ (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 700 (.var 700)) :=
    eqSubstCtx 700 a (.var 700) ((Q.subst 0 (.var 700)).subst 1 (.var 701))
      (safe_of_boundIn_below hBQ' (termBelow_mono (by omega) ha))
      (safe_of_boundIn_below hBQ' (termBelow_var (by omega))) h700 h1
  rw [form_subst_self] at h2
  exact h2

theorem p2_use {Γ : List Form} {Q : Form} {a b : Term}
    (hBQ : AllBoundIn 702 906 Q) (ha : TermBelow 700 a) (hb : TermBelow 700 b)
    (hp : Prov Γ ((P2 Q).subst 0 (pairT a b))) : Prov Γ (Q2At Q a b) := by
  rw [p2_subst0] at hp
  have hBQ' : AllBoundIn 702 906 ((Q.subst 0 (.var 700)).subst 1 (.var 701)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have h1 := allE 700 a _ (safe_of_boundIn_below (allBoundIn_all (lo := 701) (hi := 906) (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hBQ'))) (termBelow_mono (by omega) ha)) hp
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega,
    term_subst_of_not_free a 700 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 700 a (termBelow_not_mem hb (by omega))] at h1
  have h2 := allE 701 b _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_eq _ _ _ _)
    (fun z hz => by rw [boundVars_subst] at hz; exact hBQ' z hz)) (termBelow_mono (by omega) hb)) h1
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 701 b (termBelow_not_mem hb (by omega))] at h2
  exact impE h2 (eqRefl _)

theorem pAt2_use {Γ : List Form} {Q : Form} {a b : Term}
    (hBQ : AllBoundIn 702 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ2 : AllFreeBelow 2 Q)
    (ha : TermBelow 700 a) (hb : TermBelow 700 b) (hΓ : CtxFreeBelow 700 Γ)
    (hp : Prov Γ (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT a b))) : Prov Γ (Q2At Q a b) :=
  p2_use hBQ ha hb (pAtE_795 (P2 Q) (pairT a b) (p2_boundIn hBQ) (p2_not_795 hQ795) (p2_freeBelow1 hQ2) (termBelow_pairT ha hb) hΓ hp)

theorem horn_ind2_closed {body : HornBody} (hv : body.Valid []) (Q : Form)
    (hBQ : AllBoundIn 702 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ2 : AllFreeBelow 2 Q)
    (hStep : Prov [((body.eval (fun u => .and (hornDerivable body u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1))]
      ((P2 Q).subst 0 (.var 1))) :
    Derives (.all 0 (.all 1 (.imp (hornDerivable body (pairT (.var 0) (.var 1))) Q))) := by
  have hInd := horn_ind_closed hv (P2 Q) (p2_boundIn hBQ) (p2_not_795 hQ795) (p2_freeBelow1 hQ2) hStep
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  have hInst := allE (Γ := [hornDerivable body (pairT (.var 0) (.var 1))]) 0 (pairT (.var 0) (.var 1)) (.imp (hornDerivable body (.var 0)) (P2 Q))
    (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn hv _)) (p2_boundIn hBQ))
      (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))) (ofDerives hInd)
  simp only [Form.subst, horn_subst hv (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hInst
  have hQ01 := p2_use hBQ (termBelow_var (by omega)) (termBelow_var (by omega)) (impE hInst assumeHead)
  have h700f : 700 ∉ Q.freeVars := allFreeBelow_not_mem hQ2 (by omega)
  have h701f : 701 ∉ Q.freeVars := allFreeBelow_not_mem hQ2 (by omega)
  have h700b : 700 ∉ boundVars Q := fun hm => by have := hBQ 700 hm; omega
  have h701b : 701 ∉ boundVars Q := fun hm => by have := hBQ 701 hm; omega
  have h701f' : 701 ∉ (Q.subst 0 (.var 700)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub Q 0 (.var 700) hm with h1 | h2
    · exact h701f h1.1
    · simp [Term.vars] at h2
  have h700f1 : 700 ∉ (Q.subst 1 (.var 1)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub Q 1 (.var 1) hm with h1 | h2
    · exact h700f h1.1
    · simp [Term.vars] at h2
  have hEqQ : Q2At Q (.var 0) (.var 1) = Q := by
    dsimp only [Q2At]
    have hcomm : (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 700 (.var 0)).subst 701 (.var 1) =
        ((Q.subst 0 (.var 700)).subst 1 (.var 1)).subst 700 (.var 0) := by
      -- Substitute 701 := 1 commutes past 700 := 0 because 701 ∉ {700, 0} and 0 ≠ 701
      have h701_sub : ∀ (f : Form), 700 ∉ boundVars f → 701 ∉ boundVars f →
          (f.subst 700 (.var 0)).subst 701 (.var 1) = (f.subst 701 (.var 1)).subst 700 (.var 0) := by
        intro f hb0 hb1
        induction f with
        | eq a b =>
          have ht : ∀ t : Term, (t.subst 700 (.var 0)).subst 701 (.var 1) = (t.subst 701 (.var 1)).subst 700 (.var 0) := fun t => by
            induction t with
            | zero => rfl
            | var z => by_cases h1 : z = 700 <;> by_cases h2 : z = 701 <;> simp [Term.subst, h1, h2]
            | succ a ih => simp [Term.subst, ih]
            | add a b iha ihb => simp [Term.subst, iha, ihb]
            | mul a b iha ihb => simp [Term.subst, iha, ihb]
          simp [Form.subst, ht]
        | lt a b =>
          have ht : ∀ t : Term, (t.subst 700 (.var 0)).subst 701 (.var 1) = (t.subst 701 (.var 1)).subst 700 (.var 0) := fun t => by
            induction t with
            | zero => rfl
            | var z => by_cases h1 : z = 700 <;> by_cases h2 : z = 701 <;> simp [Term.subst, h1, h2]
            | succ a ih => simp [Term.subst, ih]
            | add a b iha ihb => simp [Term.subst, iha, ihb]
            | mul a b iha ihb => simp [Term.subst, iha, ihb]
          simp [Form.subst, ht]
        | imp a b iha ihb =>
          simp only [boundVars, List.mem_append, not_or] at hb0 hb1
          simp [Form.subst, iha hb0.1 hb1.1, ihb hb0.2 hb1.2]
        | neg a ih => simp [Form.subst, ih hb0 hb1]
        | all z a ih =>
          simp only [boundVars, List.mem_cons, not_or] at hb0 hb1
          simp [Form.subst, Ne.symm hb0.1, Ne.symm hb1.1, ih hb0.2 hb1.2]
      rw [h701_sub _ (by rw [boundVars_subst, boundVars_subst]; exact h700b) (by rw [boundVars_subst, boundVars_subst]; exact h701b)]
      rw [form_subst_comp_not_mem (Q.subst 0 (.var 700)) 1 701 (.var 1) h701f' (by rw [boundVars_subst]; exact h701b)]
    rw [hcomm, form_subst_self, form_subst_comp_not_mem Q 0 700 (.var 0) h700f h700b, form_subst_self]
  rw [hEqQ] at hQ01
  exact hQ01

/-! ## 1. `ObjectCon` Syntax Predicates (`IsTermO`, `IsFormO`, `NotFreeTO`, `NotFreeFO`, `SafeSubstO`, `PaRankO`) -/

abbrev tvO (v : Term) : Term := tagT 0 v
abbrev tzO : Term := tagT 1 .zero
abbrev tsO (t : Term) : Term := tagT 2 t
abbrev taO (a b : Term) : Term := tagT 3 (pairT a b)
abbrev tmO (a b : Term) : Term := tagT 4 (pairT a b)

abbrev eqnO (a b : Term) : Term := tagT 0 (pairT a b)
abbrev ltnO (a b : Term) : Term := tagT 1 (pairT a b)
abbrev impO (a b : Term) : Term := tagT 2 (pairT a b)
abbrev negO (a : Term) : Term := tagT 3 a
abbrev allO (x a : Term) : Term := tagT 4 (pairT x a)
abbrev bottomO : Term := negO (eqnO tzO tzO)

theorem termBelow_tvO {N : Nat} {v : Term} (h : TermBelow N v) : TermBelow N (tvO v) := termBelow_tagT 0 h
theorem termBelow_tzO (N : Nat) : TermBelow N tzO := termBelow_tagT 1 (termBelow_zero N)
theorem termBelow_tsO {N : Nat} {t : Term} (h : TermBelow N t) : TermBelow N (tsO t) := termBelow_tagT 2 h
theorem termBelow_taO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (taO a b) :=
  termBelow_tagT 3 (termBelow_pairT ha hb)
theorem termBelow_tmO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (tmO a b) :=
  termBelow_tagT 4 (termBelow_pairT ha hb)
theorem termBelow_eqnO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (eqnO a b) :=
  termBelow_tagT 0 (termBelow_pairT ha hb)
theorem termBelow_ltnO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (ltnO a b) :=
  termBelow_tagT 1 (termBelow_pairT ha hb)
theorem termBelow_impO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (impO a b) :=
  termBelow_tagT 2 (termBelow_pairT ha hb)
theorem termBelow_negO {N : Nat} {a : Term} (ha : TermBelow N a) : TermBelow N (negO a) := termBelow_tagT 3 ha
theorem termBelow_allO {N : Nat} {x a : Term} (hx : TermBelow N x) (ha : TermBelow N a) : TermBelow N (allO x a) :=
  termBelow_tagT 4 (termBelow_pairT hx ha)

/-- `IsTermO t`: `t` is a valid `ObjectCon` term code (`gT`). -/
def isTermOBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (tvO (.var hv0)))))
  (.or (.pure (.eq (.var hornV) tzO))
  (.or (.ex hv0 (.and (.pure (.eq (.var hornV) (tsO (.var hv0)))) (.req (.var hv0))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (taO (.var hv0) (.var hv1)))) (.and (.req (.var hv0)) (.req (.var hv1))))))
       (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (tmO (.var hv0) (.var hv1)))) (.and (.req (.var hv0)) (.req (.var hv1)))))))))

theorem isTermOBody_valid : isTermOBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 0 (valid_term_var (Or.inr (by simp))))⟩,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 1 valid_term_zero),
    ⟨⟨by omega, by omega, by simp, ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 2 (valid_term_var (Or.inr (by simp)))), valid_term_var (Or.inr (by simp))⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 3 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))), ⟨valid_term_var (Or.inr (by simp)), valid_term_var (Or.inr (by simp))⟩⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))), ⟨valid_term_var (Or.inr (by simp)), valid_term_var (Or.inr (by simp))⟩⟩⟩⟩⟩⟩⟩⟩

def IsTermO (t : Term) : Form := hornDerivable isTermOBody t

theorem isTermO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (t s : Term) :
    (IsTermO t).subst x s = IsTermO (t.subst x s) := hornDerivable_subst isTermOBody_valid t hx s
theorem isTermO_boundIn (t : Term) : AllBoundIn 800 906 (IsTermO t) := hornDerivable_boundIn isTermOBody_valid t
theorem isTermO_congr {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (IsTermO a)) : Prov Γ (IsTermO b) :=
  hornDerivable_congr isTermOBody_valid ha hb heq h

theorem isTermO_eval_subst (t : Term) :
    (isTermOBody.eval (hornDerivable isTermOBody)).subst hornV t =
    .or (.ex hv0 (.eq t (tvO (.var hv0))))
    (.or (.eq t tzO)
    (.or (.ex hv0 (.and (.eq t (tsO (.var hv0))) (IsTermO (.var hv0))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq t (taO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
         (.ex hv0 (.ex hv1 (.and (.eq t (tmO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))))) := by
  conv => lhs; arg 1; arg 2; unfold isTermOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst, horn_subst isTermOBody_valid (x := hornV) (Or.inl (by omega)),
    IsTermO, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]

theorem isTermO_tv {Γ : List Form} {v : Term} (hv : TermBelow 800 v) : Prov Γ (IsTermO (tvO v)) := by
  refine horn_intro isTermOBody_valid (termBelow_tvO hv) ?_
  rw [isTermO_eval_subst]; refine orIL (exI_b hv0 v _ (allBoundIn_eq _ _ _ _) hv ?_)
  simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free v hv0 v (termBelow_not_mem hv (by omega))]
  exact eqRefl _

theorem isTermO_tz {Γ : List Form} : Prov Γ (IsTermO tzO) := by
  refine horn_intro isTermOBody_valid (termBelow_tzO 800) ?_
  rw [isTermO_eval_subst]; exact orIR (orIL (eqRefl _))

theorem isTermO_ts {Γ : List Form} {t : Term} (ht : TermBelow 800 t) (h : Prov Γ (IsTermO t)) : Prov Γ (IsTermO (tsO t)) := by
  refine horn_intro isTermOBody_valid (termBelow_tsO ht) ?_
  rw [isTermO_eval_subst]; refine orIR (orIR (orIL (exI hv0 t _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (isTermO_boundIn _)) ht) ?_)))
  simp only [Form.subst, form_subst_and, tagT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega))]
  exact andI (eqRefl _) h

theorem isTermO_ta {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsTermO a)) (h2 : Prov Γ (IsTermO b)) : Prov Γ (IsTermO (taO a b)) := by
  refine horn_intro isTermOBody_valid (termBelow_taO ha hb) ?_
  rw [isTermO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI hv0 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI hv1 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem isTermO_tm {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsTermO a)) (h2 : Prov Γ (IsTermO b)) : Prov Γ (IsTermO (tmO a b)) := by
  refine horn_intro isTermOBody_valid (termBelow_tmO ha hb) ?_
  rw [isTermO_eval_subst]; refine orIR (orIR (orIR (orIR ?_)))
  refine exI hv0 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI hv1 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

/-- `IsFormO f`: `f` is a valid `ObjectCon` formula code (`gF`). -/
def isFormOBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (eqnO (.var hv0) (.var hv1)))) (.and (.pure (IsTermO (.var hv0))) (.pure (IsTermO (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (ltnO (.var hv0) (.var hv1)))) (.and (.pure (IsTermO (.var hv0))) (.pure (IsTermO (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (impO (.var hv0) (.var hv1)))) (.and (.req (.var hv0)) (.req (.var hv1))))))
  (.or (.ex hv0 (.and (.pure (.eq (.var hornV) (negO (.var hv0)))) (.req (.var hv0))))
       (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (allO (.var hv0) (.var hv1)))) (.req (.var hv1))))))))

theorem isFormOBody_valid : isFormOBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 0 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
     ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))), valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
     ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))), valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
     ⟨valid_term_var (Or.inr (by simp)), valid_term_var (Or.inr (by simp))⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 3 (valid_term_var (Or.inr (by simp)))), valid_term_var (Or.inr (by simp))⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
     valid_term_var (Or.inr (by simp))⟩⟩⟩⟩⟩⟩⟩

def IsFormO (f : Term) : Form := hornDerivable isFormOBody f

theorem isFormO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (f s : Term) :
    (IsFormO f).subst x s = IsFormO (f.subst x s) := hornDerivable_subst isFormOBody_valid f hx s
theorem isFormO_boundIn (f : Term) : AllBoundIn 800 906 (IsFormO f) := hornDerivable_boundIn isFormOBody_valid f
theorem isFormO_congr {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (IsFormO a)) : Prov Γ (IsFormO b) :=
  hornDerivable_congr isFormOBody_valid ha hb heq h

theorem isFormO_eval_subst (f : Term) :
    (isFormOBody.eval (hornDerivable isFormOBody)).subst hornV f =
    .or (.ex hv0 (.ex hv1 (.and (.eq f (eqnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq f (ltnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq f (impO (.var hv0) (.var hv1))) (.and (IsFormO (.var hv0)) (IsFormO (.var hv1))))))
    (.or (.ex hv0 (.and (.eq f (negO (.var hv0))) (IsFormO (.var hv0))))
         (.ex hv0 (.ex hv1 (.and (.eq f (allO (.var hv0) (.var hv1))) (IsFormO (.var hv1)))))))) := by
  conv => lhs; arg 1; arg 2; unfold isFormOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hornV) (Or.inl (by omega)), horn_subst isFormOBody_valid (x := hornV) (Or.inl (by omega)),
    IsFormO, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]

theorem isFormO_eqn {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsTermO a)) (h2 : Prov Γ (IsTermO b)) : Prov Γ (IsFormO (eqnO a b)) := by
  refine horn_intro isFormOBody_valid (termBelow_eqnO ha hb) ?_
  rw [isFormO_eval_subst]; refine orIL ?_
  refine exI hv0 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI hv1 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem isFormO_ltn {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsTermO a)) (h2 : Prov Γ (IsTermO b)) : Prov Γ (IsFormO (ltnO a b)) := by
  refine horn_intro isFormOBody_valid (termBelow_ltnO ha hb) ?_
  rw [isFormO_eval_subst]; refine orIR (orIL ?_)
  refine exI hv0 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI hv1 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem isFormO_imp {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsFormO a)) (h2 : Prov Γ (IsFormO b)) : Prov Γ (IsFormO (impO a b)) := by
  refine horn_intro isFormOBody_valid (termBelow_impO ha hb) ?_
  rw [isFormO_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI hv0 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isFormO_boundIn _) (isFormO_boundIn _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isFormO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI hv1 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isFormO_boundIn _) (isFormO_boundIn _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem isFormO_neg {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (h : Prov Γ (IsFormO a)) : Prov Γ (IsFormO (negO a)) := by
  refine horn_intro isFormOBody_valid (termBelow_negO ha) ?_
  rw [isFormO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI hv0 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (isFormO_boundIn _)) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) h

theorem isFormO_all {Γ : List Form} {x a : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (h : Prov Γ (IsFormO a)) : Prov Γ (IsFormO (allO x a)) := by
  refine horn_intro isFormOBody_valid (termBelow_allO hx ha) ?_
  rw [isFormO_eval_subst]; refine orIR (orIR (orIR (orIR ?_)))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (isFormO_boundIn _))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isFormO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (isFormO_boundIn _)) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) h

/-- `NotFreeTO x t`: variable `x` does not occur in `ObjectCon` term `t` (`gNT`). -/
def notFreeTOBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (tvO (.var hv1))))) (.pure (.neg (.eq (.var hv1) (.var hv0)))))))
  (.or (.ex hv0 (.pure (.eq (.var hornV) (pairT (.var hv0) tzO))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (tsO (.var hv1))))) (.req (pairT (.var hv0) (.var hv1))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (taO (.var hv1) (.var hv2)))))
        (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (tmO (.var hv1) (.var hv2)))))
        (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2)))))))))))

theorem notFreeTOBody_valid : notFreeTOBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp))))),
     valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 valid_term_zero))⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 2 (valid_term_var (Or.inr (by simp))))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 3 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))), valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))), valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩

def NotFreeTO (x t : Term) : Form := hornDerivable notFreeTOBody (pairT x t)

theorem notFreeTO_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (x t s : Term) :
    (NotFreeTO x t).subst z s = NotFreeTO (x.subst z s) (t.subst z s) := by
  simp only [NotFreeTO, hornDerivable_subst notFreeTOBody_valid _ hz, Code.pairT_subst]
theorem notFreeTO_boundIn (x t : Term) : AllBoundIn 800 906 (NotFreeTO x t) :=
  hornDerivable_boundIn notFreeTOBody_valid _
theorem notFreeTO_congr {Γ : List Form} {x1 t1 x2 t2 : Term}
    (hx1 : TermBelow 800 x1) (ht1 : TermBelow 800 t1) (hx2 : TermBelow 800 x2) (ht2 : TermBelow 800 t2)
    (he1 : Prov Γ (.eq x1 x2)) (he2 : Prov Γ (.eq t1 t2)) (h : Prov Γ (NotFreeTO x1 t1)) : Prov Γ (NotFreeTO x2 t2) :=
  hornDerivable_congr notFreeTOBody_valid (termBelow_pairT hx1 ht1) (termBelow_pairT hx2 ht2) (pair_congr he1 he2) h

theorem notFreeTO_eval_subst (u : Term) :
    (notFreeTOBody.eval (hornDerivable notFreeTOBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.and (.eq u (pairT (.var hv0) (tvO (.var hv1)))) (.neg (.eq (.var hv1) (.var hv0))))))
    (.or (.ex hv0 (.eq u (pairT (.var hv0) tzO)))
    (.or (.ex hv0 (.ex hv1 (.and (.eq u (pairT (.var hv0) (tsO (.var hv1)))) (NotFreeTO (.var hv0) (.var hv1)))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (taO (.var hv1) (.var hv2))))
          (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (tmO (.var hv1) (.var hv2))))
          (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2)))))))))) := by
  conv => lhs; arg 1; arg 2; unfold notFreeTOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst, horn_subst notFreeTOBody_valid (x := hornV) (Or.inl (by omega)),
    NotFreeTO, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]

theorem notFreeTO_tv {Γ : List Form} {x v : Term} (hx : TermBelow 800 x) (hv : TermBelow 800 v)
    (hne : Prov Γ (.neg (.eq v x))) : Prov Γ (NotFreeTO x (tvO v)) := by
  refine horn_intro notFreeTOBody_valid (termBelow_pairT hx (termBelow_tvO hv)) ?_
  rw [notFreeTO_eval_subst]; refine orIL ?_
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))) hx ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free v hv0 x (termBelow_not_mem hv (by omega))]
  refine exI_b hv1 v _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))) hv ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv1 v (termBelow_not_mem hx (by omega)), term_subst_of_not_free v hv1 v (termBelow_not_mem hv (by omega))]
  exact andI (eqRefl _) hne

theorem notFreeTO_tz {Γ : List Form} {x : Term} (hx : TermBelow 800 x) : Prov Γ (NotFreeTO x tzO) := by
  refine horn_intro notFreeTOBody_valid (termBelow_pairT hx (termBelow_tzO 800)) ?_
  rw [notFreeTO_eval_subst]; refine orIR (orIL (exI_b hv0 x _ (allBoundIn_eq _ _ _ _) hx ?_))
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega))]
  exact eqRefl _

theorem notFreeTO_ts {Γ : List Form} {x t : Term} (hx : TermBelow 800 x) (ht : TermBelow 800 t)
    (h : Prov Γ (NotFreeTO x t)) : Prov Γ (NotFreeTO x (tsO t)) := by
  refine horn_intro notFreeTOBody_valid (termBelow_pairT hx (termBelow_tsO ht)) ?_
  rw [notFreeTO_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (notFreeTO_boundIn _ _))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free t hv0 x (termBelow_not_mem ht (by omega))]
  refine exI hv1 t _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (notFreeTO_boundIn _ _)) ht) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv1 t (termBelow_not_mem hx (by omega)), term_subst_of_not_free t hv1 t (termBelow_not_mem ht (by omega))]
  exact andI (eqRefl _) h

theorem notFreeTO_ta {Γ : List Form} {x a b : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (NotFreeTO x a)) (h2 : Prov Γ (NotFreeTO x b)) : Prov Γ (NotFreeTO x (taO a b)) := by
  refine horn_intro notFreeTOBody_valid (termBelow_pairT hx (termBelow_taO ha hb)) ?_
  rw [notFreeTO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI hv2 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem notFreeTO_tm {Γ : List Form} {x a b : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (NotFreeTO x a)) (h2 : Prov Γ (NotFreeTO x b)) : Prov Γ (NotFreeTO x (tmO a b)) := by
  refine horn_intro notFreeTOBody_valid (termBelow_pairT hx (termBelow_tmO ha hb)) ?_
  rw [notFreeTO_eval_subst]; refine orIR (orIR (orIR (orIR ?_)))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI hv2 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

/-- `NotFreeFO x f`: variable `x` is not free in `ObjectCon` formula `f` (`gNF`). -/
def notFreeFOBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (eqnO (.var hv1) (.var hv2)))))
        (.and (.pure (NotFreeTO (.var hv0) (.var hv1))) (.pure (NotFreeTO (.var hv0) (.var hv2))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (ltnO (.var hv1) (.var hv2)))))
        (.and (.pure (NotFreeTO (.var hv0) (.var hv1))) (.pure (NotFreeTO (.var hv0) (.var hv2))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (impO (.var hv1) (.var hv2)))))
        (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2))))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (negO (.var hv1)))))
        (.req (pairT (.var hv0) (.var hv1))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (allO (.var hv0) (.var hv1)))))
        (.pure (IsFormO (.var hv1))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (allO (.var hv1) (.var hv2)))))
        (.and (.pure (.neg (.eq (.var hv1) (.var hv0)))) (.req (pairT (.var hv0) (.var hv2))))))))))))

theorem notFreeFOBody_valid : notFreeFOBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_pure_horn notFreeTOBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
      valid_pure_horn notFreeTOBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_pure_horn notFreeTOBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
      valid_pure_horn notFreeTOBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
      valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 3 (valid_term_var (Or.inr (by simp))))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     valid_pure_horn isFormOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
      valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def NotFreeFO (x f : Term) : Form := hornDerivable notFreeFOBody (pairT x f)

theorem notFreeFO_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (x f s : Term) :
    (NotFreeFO x f).subst z s = NotFreeFO (x.subst z s) (f.subst z s) := by
  simp only [NotFreeFO, hornDerivable_subst notFreeFOBody_valid _ hz, Code.pairT_subst]
theorem notFreeFO_boundIn (x f : Term) : AllBoundIn 800 906 (NotFreeFO x f) :=
  hornDerivable_boundIn notFreeFOBody_valid _
theorem notFreeFO_congr {Γ : List Form} {x1 f1 x2 f2 : Term}
    (hx1 : TermBelow 800 x1) (hf1 : TermBelow 800 f1) (hx2 : TermBelow 800 x2) (hf2 : TermBelow 800 f2)
    (he1 : Prov Γ (.eq x1 x2)) (he2 : Prov Γ (.eq f1 f2)) (h : Prov Γ (NotFreeFO x1 f1)) : Prov Γ (NotFreeFO x2 f2) :=
  hornDerivable_congr notFreeFOBody_valid (termBelow_pairT hx1 hf1) (termBelow_pairT hx2 hf2) (pair_congr he1 he2) h

theorem notFreeFO_eval_subst (u : Term) :
    (notFreeFOBody.eval (hornDerivable notFreeFOBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (eqnO (.var hv1) (.var hv2))))
          (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (ltnO (.var hv1) (.var hv2))))
          (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (impO (.var hv1) (.var hv2))))
          (.and (NotFreeFO (.var hv0) (.var hv1)) (NotFreeFO (.var hv0) (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq u (pairT (.var hv0) (negO (.var hv1)))) (NotFreeFO (.var hv0) (.var hv1)))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq u (pairT (.var hv0) (allO (.var hv0) (.var hv1)))) (IsFormO (.var hv1)))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (allO (.var hv1) (.var hv2))))
          (.and (.neg (.eq (.var hv1) (.var hv0))) (NotFreeFO (.var hv0) (.var hv2))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold notFreeFOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hornV) (Or.inl (by omega)), isFormO_subst (x := hornV) (Or.inl (by omega)),
    horn_subst notFreeFOBody_valid (x := hornV) (Or.inl (by omega)),
    NotFreeFO, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]

theorem notFreeFO_eqn {Γ : List Form} {x a b : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (NotFreeTO x a)) (h2 : Prov Γ (NotFreeTO x b)) : Prov Γ (NotFreeFO x (eqnO a b)) := by
  refine horn_intro notFreeFOBody_valid (termBelow_pairT hx (termBelow_eqnO ha hb)) ?_
  rw [notFreeFO_eval_subst]; refine orIL ?_
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI hv2 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem notFreeFO_ltn {Γ : List Form} {x a b : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (NotFreeTO x a)) (h2 : Prov Γ (NotFreeTO x b)) : Prov Γ (NotFreeFO x (ltnO a b)) := by
  refine horn_intro notFreeFOBody_valid (termBelow_pairT hx (termBelow_ltnO ha hb)) ?_
  rw [notFreeFO_eval_subst]; refine orIR (orIL ?_)
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI hv2 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (notFreeTO_boundIn _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem notFreeFO_imp {Γ : List Form} {x a b : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (NotFreeFO x a)) (h2 : Prov Γ (NotFreeFO x b)) : Prov Γ (NotFreeFO x (impO a b)) := by
  refine horn_intro notFreeFOBody_valid (termBelow_pairT hx (termBelow_impO ha hb)) ?_
  rw [notFreeFO_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeFO_boundIn _ _) (notFreeFO_boundIn _ _))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, notFreeFO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeFO_boundIn _ _) (notFreeFO_boundIn _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    notFreeFO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI hv2 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (notFreeFO_boundIn _ _) (notFreeFO_boundIn _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeFO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem notFreeFO_neg {Γ : List Form} {x a : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (h : Prov Γ (NotFreeFO x a)) : Prov Γ (NotFreeFO x (negO a)) := by
  refine horn_intro notFreeFOBody_valid (termBelow_pairT hx (termBelow_negO ha)) ?_
  rw [notFreeFO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (notFreeFO_boundIn _ _))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    notFreeFO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (notFreeFO_boundIn _ _)) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeFO_subst (z := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) h

theorem notFreeFO_all_eq {Γ : List Form} {x a : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (h : Prov Γ (IsFormO a)) : Prov Γ (NotFreeFO x (allO x a)) := by
  refine horn_intro notFreeFOBody_valid (termBelow_pairT hx (termBelow_allO hx ha)) ?_
  rw [notFreeFO_eval_subst]; refine orIR (orIR (orIR (orIR (orIL ?_))))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (isFormO_boundIn _))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isFormO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI hv1 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (isFormO_boundIn _)) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) h

theorem notFreeFO_all_ne {Γ : List Form} {x y a : Term} (hx : TermBelow 800 x) (hy : TermBelow 800 y) (ha : TermBelow 800 a)
    (hne : Prov Γ (.neg (.eq y x))) (h : Prov Γ (NotFreeFO x a)) : Prov Γ (NotFreeFO x (allO y a)) := by
  refine horn_intro notFreeFOBody_valid (termBelow_pairT hx (termBelow_allO hy ha)) ?_
  rw [notFreeFO_eval_subst]; refine orIR (orIR (orIR (orIR (orIR ?_))))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (notFreeFO_boundIn _ _))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, notFreeFO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free y hv0 x (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI hv1 y _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (notFreeFO_boundIn _ _)))) hy) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    notFreeFO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 y (termBelow_not_mem hx (by omega)), term_subst_of_not_free y hv1 y (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free a hv1 y (termBelow_not_mem ha (by omega))]
  refine exI hv2 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (notFreeFO_boundIn _ _))) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, notFreeFO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv2 a (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) (andI hne h)

/-- `SafeSubstO x s f`: substituting `s` for `x` in `ObjectCon` formula `f` is capture-avoiding (`gS`). -/
def safeSubstOBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (.var hv1) (eqnO (.var hv2) (.var hv3)))))
        (.and (.pure (IsTermO (.var hv1))) (.and (.pure (IsTermO (.var hv2))) (.pure (IsTermO (.var hv3))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (.var hv1) (ltnO (.var hv2) (.var hv3)))))
        (.and (.pure (IsTermO (.var hv1))) (.and (.pure (IsTermO (.var hv2))) (.pure (IsTermO (.var hv3))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (.var hv1) (impO (.var hv2) (.var hv3)))))
        (.and (.req (pair3T (.var hv0) (.var hv1) (.var hv2))) (.req (pair3T (.var hv0) (.var hv1) (.var hv3)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (.var hv1) (negO (.var hv2)))))
        (.req (pair3T (.var hv0) (.var hv1) (.var hv2)))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (.var hv1) (allO (.var hv0) (.var hv2)))))
        (.and (.pure (IsTermO (.var hv1))) (.pure (IsFormO (.var hv2))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (.var hv1) (allO (.var hv2) (.var hv3)))))
        (.and (.pure (.neg (.eq (.var hv2) (.var hv0)))) (.and (.pure (NotFreeTO (.var hv2) (.var hv1))) (.req (pair3T (.var hv0) (.var hv1) (.var hv3))))))))))))))

theorem safeSubstOBody_valid : safeSubstOBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
      (valid_term_tag 0 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))),
      ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))), valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
      (valid_term_tag 1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))),
      ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))), valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
      (valid_term_tag 2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
      valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
      (valid_term_tag 3 (valid_term_var (Or.inr (by simp))))),
     valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
      (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))), valid_pure_horn isFormOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
      (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
     ⟨valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
      ⟨valid_pure_horn notFreeTOBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
       valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def SafeSubstO (x s f : Term) : Form := hornDerivable safeSubstOBody (pair3T x s f)

theorem safeSubstO_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (x s f u : Term) :
    (SafeSubstO x s f).subst z u = SafeSubstO (x.subst z u) (s.subst z u) (f.subst z u) := by
  simp only [SafeSubstO, hornDerivable_subst safeSubstOBody_valid _ hz, pair3T_subst]
theorem safeSubstO_boundIn (x s f : Term) : AllBoundIn 800 906 (SafeSubstO x s f) :=
  hornDerivable_boundIn safeSubstOBody_valid _
theorem safeSubstO_congr {Γ : List Form} {x1 s1 f1 x2 s2 f2 : Term}
    (hx1 : TermBelow 800 x1) (hs1 : TermBelow 800 s1) (hf1 : TermBelow 800 f1)
    (hx2 : TermBelow 800 x2) (hs2 : TermBelow 800 s2) (hf2 : TermBelow 800 f2)
    (he1 : Prov Γ (.eq x1 x2)) (he2 : Prov Γ (.eq s1 s2)) (he3 : Prov Γ (.eq f1 f2))
    (h : Prov Γ (SafeSubstO x1 s1 f1)) : Prov Γ (SafeSubstO x2 s2 f2) :=
  hornDerivable_congr safeSubstOBody_valid (termBelow_pair3T hx1 hs1 hf1) (termBelow_pair3T hx2 hs2 hf2) (pair3_congr he1 he2 he3) h

theorem safeSubstO_eval_subst (u : Term) :
    (safeSubstOBody.eval (hornDerivable safeSubstOBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair3T (.var hv0) (.var hv1) (eqnO (.var hv2) (.var hv3))))
          (.and (IsTermO (.var hv1)) (.and (IsTermO (.var hv2)) (IsTermO (.var hv3)))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair3T (.var hv0) (.var hv1) (ltnO (.var hv2) (.var hv3))))
          (.and (IsTermO (.var hv1)) (.and (IsTermO (.var hv2)) (IsTermO (.var hv3)))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair3T (.var hv0) (.var hv1) (impO (.var hv2) (.var hv3))))
          (.and (SafeSubstO (.var hv0) (.var hv1) (.var hv2)) (SafeSubstO (.var hv0) (.var hv1) (.var hv3))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair3T (.var hv0) (.var hv1) (negO (.var hv2))))
          (SafeSubstO (.var hv0) (.var hv1) (.var hv2))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair3T (.var hv0) (.var hv1) (allO (.var hv0) (.var hv2))))
          (.and (IsTermO (.var hv1)) (IsFormO (.var hv2)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair3T (.var hv0) (.var hv1) (allO (.var hv2) (.var hv3))))
          (.and (.neg (.eq (.var hv2) (.var hv0))) (.and (NotFreeTO (.var hv2) (.var hv1)) (SafeSubstO (.var hv0) (.var hv1) (.var hv3))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold safeSubstOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hornV) (Or.inl (by omega)), isFormO_subst (x := hornV) (Or.inl (by omega)),
    notFreeTO_subst (z := hornV) (Or.inl (by omega)),
    horn_subst safeSubstOBody_valid (x := hornV) (Or.inl (by omega)),
    SafeSubstO, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]

theorem safeSubstO_eqn {Γ : List Form} {x s a b : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsTermO s)) (h2 : Prov Γ (IsTermO a)) (h3 : Prov Γ (IsTermO b)) :
    Prov Γ (SafeSubstO x s (eqnO a b)) := by
  refine horn_intro safeSubstOBody_valid (termBelow_pair3T hx hs (termBelow_eqnO ha hb)) ?_
  rw [safeSubstO_eval_subst]; refine orIL ?_
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv0 x (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 s _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))))) hs) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 s (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv1 s (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv1 s (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 s (termBelow_not_mem hb (by omega))]
  refine exI hv2 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    tagT_subst, Code.pairT_subst, isTermO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv2 a (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega))]
  refine exI hv3 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv3 b (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 (andI h2 h3))

theorem safeSubstO_ltn {Γ : List Form} {x s a b : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsTermO s)) (h2 : Prov Γ (IsTermO a)) (h3 : Prov Γ (IsTermO b)) :
    Prov Γ (SafeSubstO x s (ltnO a b)) := by
  refine horn_intro safeSubstOBody_valid (termBelow_pair3T hx hs (termBelow_ltnO ha hb)) ?_
  rw [safeSubstO_eval_subst]; refine orIR (orIL ?_)
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv0 x (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 s _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))))) hs) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 s (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv1 s (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv1 s (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 s (termBelow_not_mem hb (by omega))]
  refine exI hv2 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    tagT_subst, Code.pairT_subst, isTermO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv2 a (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega))]
  refine exI hv3 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (isTermO_boundIn _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv3 b (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 (andI h2 h3))

theorem safeSubstO_imp {Γ : List Form} {x s a b : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (SafeSubstO x s a)) (h2 : Prov Γ (SafeSubstO x s b)) : Prov Γ (SafeSubstO x s (impO a b)) := by
  refine horn_intro safeSubstOBody_valid (termBelow_pair3T hx hs (termBelow_impO ha hb)) ?_
  rw [safeSubstO_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (safeSubstO_boundIn _ _ _) (safeSubstO_boundIn _ _ _)))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    safeSubstO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv0 x (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI hv1 s _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (safeSubstO_boundIn _ _ _) (safeSubstO_boundIn _ _ _))))) hs) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    tagT_subst, Code.pairT_subst, safeSubstO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 s (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv1 s (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv1 s (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 s (termBelow_not_mem hb (by omega))]
  refine exI hv2 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (safeSubstO_boundIn _ _ _) (safeSubstO_boundIn _ _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    tagT_subst, Code.pairT_subst, safeSubstO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv2 a (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega))]
  refine exI hv3 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (safeSubstO_boundIn _ _ _) (safeSubstO_boundIn _ _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    safeSubstO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv3 b (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem safeSubstO_neg {Γ : List Form} {x s a : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (ha : TermBelow 800 a)
    (h : Prov Γ (SafeSubstO x s a)) : Prov Γ (SafeSubstO x s (negO a)) := by
  refine horn_intro safeSubstOBody_valid (termBelow_pair3T hx hs (termBelow_negO ha)) ?_
  rw [safeSubstO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (safeSubstO_boundIn _ _ _)))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, safeSubstO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv0 x (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI hv1 s _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (safeSubstO_boundIn _ _ _))) hs) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    safeSubstO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 s (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv1 s (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv1 s (termBelow_not_mem ha (by omega))]
  refine exI hv2 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (safeSubstO_boundIn _ _ _)) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free s hv2 a (termBelow_not_mem hs (by omega)), term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) h

theorem safeSubstO_all_eq {Γ : List Form} {x s a : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (ha : TermBelow 800 a)
    (h1 : Prov Γ (IsTermO s)) (h2 : Prov Γ (IsFormO a)) : Prov Γ (SafeSubstO x s (allO x a)) := by
  refine horn_intro safeSubstOBody_valid (termBelow_pair3T hx hs (termBelow_allO hx ha)) ?_
  rw [safeSubstO_eval_subst]; refine orIR (orIR (orIR (orIR (orIL ?_))))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isFormO_boundIn _))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv0 x (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI hv1 s _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isFormO_boundIn _)))) hs) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv1) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 s (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv1 s (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a hv1 s (termBelow_not_mem ha (by omega))]
  refine exI hv2 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isFormO_boundIn _))) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv2) (Or.inl (by omega)), isFormO_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free s hv2 a (termBelow_not_mem hs (by omega)), term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem safeSubstO_all_ne {Γ : List Form} {x s y a : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (hy : TermBelow 800 y) (ha : TermBelow 800 a)
    (hne : Prov Γ (.neg (.eq y x))) (hnf : Prov Γ (NotFreeTO y s)) (h : Prov Γ (SafeSubstO x s a)) :
    Prov Γ (SafeSubstO x s (allO y a)) := by
  refine horn_intro safeSubstOBody_valid (termBelow_pair3T hx hs (termBelow_allO hy ha)) ?_
  rw [safeSubstO_eval_subst]; refine orIR (orIR (orIR (orIR (orIR ?_))))
  refine exI hv0 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (notFreeTO_boundIn _ _) (safeSubstO_boundIn _ _ _))))))) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hv0) (Or.inl (by omega)), safeSubstO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv0 x (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free y hv0 x (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI hv1 s _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (notFreeTO_boundIn _ _) (safeSubstO_boundIn _ _ _)))))) hs) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv1) (Or.inl (by omega)),
    safeSubstO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 s (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv1 s (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free y hv1 s (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv1 s (termBelow_not_mem ha (by omega))]
  refine exI hv2 y _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (notFreeTO_boundIn _ _) (safeSubstO_boundIn _ _ _))))) hy) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv2) (Or.inl (by omega)),
    safeSubstO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 y (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv2 y (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free y hv2 y (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv2 y (termBelow_not_mem ha (by omega))]
  refine exI hv3 a _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (notFreeTO_boundIn _ _) (safeSubstO_boundIn _ _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    notFreeTO_subst (z := hv3) (Or.inl (by omega)), safeSubstO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv3 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free s hv3 a (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free y hv3 a (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv3 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) (andI hne (andI hnf h))

/-- `SafeSubstO` inversion on `allO y a` with `y ≠ x`: extracts `NotFreeTO y s ∧ SafeSubstO x s a`. -/
theorem safeSubstO_all_ne_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (.neg (.eq (.var 2) (.var 0)))
        (.imp (SafeSubstO (.var 0) (.var 1) (allO (.var 2) (.var 3)))
          (.and (NotFreeTO (.var 2) (.var 1)) (SafeSubstO (.var 0) (.var 1) (.var 3))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  let Γ0 := [SafeSubstO (.var 0) (.var 1) (allO (.var 2) (.var 3)), Form.neg (.eq (.var 2) (.var 0))]
  let Q := Form.and (NotFreeTO (.var 2) (.var 1)) (SafeSubstO (.var 0) (.var 1) (.var 3))
  have hΓ4 : CtxFreeBelow 4 Γ0 :=
    ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega)))))
      (ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))) (ctxFreeBelow_nil 4))
  have hΓ800 : CtxFreeBelow 800 Γ0 := ctxFreeBelow_mono (by omega) hΓ4
  have hQ4 : AllFreeBelow 4 Q :=
    allFreeBelow_and (allFreeBelow_horn notFreeTOBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
      (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
  have hQ800 : AllFreeBelow 800 Q := allFreeBelow_mono (by omega) hQ4
  have hEv4 : AllFreeBelow 4 ((safeSubstOBody.eval (hornDerivable safeSubstOBody)).subst hornV (pair3T (.var 0) (.var 1) (allO (.var 2) (.var 3)))) :=
    allFreeBelow_horn_eval safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega))))
  have he : Prov Γ0 ((safeSubstOBody.eval (hornDerivable safeSubstOBody)).subst hornV (pair3T (.var 0) (.var 1) (allO (.var 2) (.var 3)))) :=
    horn_elim safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega)))) assumeHead
  rw [safeSubstO_eval_subst] at he hEv4
  refine orE6 he ?_ ?_ ?_ ?_ ?_ ?_
  · refine exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 ?_
    exact tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead)))
  · refine exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 ?_
    exact tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead)))
  · refine exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 ?_
    exact tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead)))
  · refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ800 hQ800 ?_
    exact tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead)))
  · refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ800 hQ800 ?_
    exact botE (negE (weakHead (weakHead assumeHead))
      (eqTrans (pair_injL (tag_inj (andER (pair3_inj (andEL assumeHead)))))
        (eqSymm (andEL (andEL (pair3_inj (andEL assumeHead)))))))
  · have hB6 : AllBoundIn 800 906 (.and (.eq (pair3T (.var 0) (.var 1) (allO (.var 2) (.var 3)))
        (pair3T (.var hv0) (.var hv1) (allO (.var hv2) (.var hv3))))
        (.and (.neg (.eq (.var hv2) (.var hv0))) (.and (NotFreeTO (.var hv2) (.var hv1)) (SafeSubstO (.var hv0) (.var hv1) (.var hv3))))) :=
      allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (notFreeTO_boundIn _ _) (safeSubstO_boundIn _ _ _)))
    have hF6 := allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv4))))
    refine exE4_low_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩ hB6 hΓ4 hQ4 hF6 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      notFreeTO_subst (z := hv0) (Or.inl (by omega)), notFreeTO_subst (z := hv1) (Or.inl (by omega)),
      notFreeTO_subst (z := hv2) (Or.inl (by omega)), notFreeTO_subst (z := hv3) (Or.inl (by omega)),
      safeSubstO_subst (z := hv0) (Or.inl (by omega)), safeSubstO_subst (z := hv1) (Or.inl (by omega)),
      safeSubstO_subst (z := hv2) (Or.inl (by omega)), safeSubstO_subst (z := hv3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega,
      show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega]
    exact andI
      (notFreeTO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (pair_injL (tag_inj (andER (pair3_inj (andEL assumeHead))))))
        (eqSymm (andER (andEL (pair3_inj (andEL assumeHead))))) (andEL (andER (andER assumeHead))))
      (safeSubstO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (andEL (andEL (pair3_inj (andEL assumeHead)))))
        (eqSymm (andER (andEL (pair3_inj (andEL assumeHead)))))
        (eqSymm (pair_injR (tag_inj (andER (pair3_inj (andEL assumeHead)))))) (andER (andER (andER assumeHead))))

theorem safeSubstO_all_ne_inv {Γ : List Form} {x s y a : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (hy : TermBelow 800 y) (ha : TermBelow 800 a)
    (hne : Prov Γ (.neg (.eq y x))) (h : Prov Γ (SafeSubstO x s (allO y a))) :
    Prov Γ (.and (NotFreeTO y s) (SafeSubstO x s a)) := by
  have hi := inst0123 (Γ := Γ) safeSubstO_all_ne_inv_closed
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (safeSubstO_boundIn _ _ _) (allBoundIn_and (notFreeTO_boundIn _ _) (safeSubstO_boundIn _ _ _))))
    hx hs hy ha
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    safeSubstO_subst (z := 0) (Or.inl (by omega)), safeSubstO_subst (z := 1) (Or.inl (by omega)),
    safeSubstO_subst (z := 2) (Or.inl (by omega)), safeSubstO_subst (z := 3) (Or.inl (by omega)),
    safeSubstO_subst (z := 906) (Or.inr (by omega)), safeSubstO_subst (z := 907) (Or.inr (by omega)),
    safeSubstO_subst (z := 908) (Or.inr (by omega)), safeSubstO_subst (z := 909) (Or.inr (by omega)),
    notFreeTO_subst (z := 0) (Or.inl (by omega)), notFreeTO_subst (z := 1) (Or.inl (by omega)),
    notFreeTO_subst (z := 2) (Or.inl (by omega)), notFreeTO_subst (z := 3) (Or.inl (by omega)),
    notFreeTO_subst (z := 906) (Or.inr (by omega)), notFreeTO_subst (z := 907) (Or.inr (by omega)),
    notFreeTO_subst (z := 908) (Or.inr (by omega)), notFreeTO_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 s (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 y (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free s 908 y (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free s 909 a (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free y 909 a (termBelow_not_mem hy (by omega))] at hi
  exact impE (impE hi hne) h

theorem safeSubstO_imp_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (SafeSubstO (.var 0) (.var 1) (impO (.var 2) (.var 3)))
        (.and (SafeSubstO (.var 0) (.var 1) (.var 2)) (SafeSubstO (.var 0) (.var 1) (.var 3)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  let Γ0 := [SafeSubstO (.var 0) (.var 1) (impO (.var 2) (.var 3))]
  let Q := Form.and (SafeSubstO (.var 0) (.var 1) (.var 2)) (SafeSubstO (.var 0) (.var 1) (.var 3))
  have hΓ4 : CtxFreeBelow 4 Γ0 :=
    ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega))))) (ctxFreeBelow_nil 4)
  have hΓ800 : CtxFreeBelow 800 Γ0 := ctxFreeBelow_mono (by omega) hΓ4
  have hQ4 : AllFreeBelow 4 Q :=
    allFreeBelow_and (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
      (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
  have hQ800 : AllFreeBelow 800 Q := allFreeBelow_mono (by omega) hQ4
  have hEv4 : AllFreeBelow 4 ((safeSubstOBody.eval (hornDerivable safeSubstOBody)).subst hornV (pair3T (.var 0) (.var 1) (impO (.var 2) (.var 3)))) :=
    allFreeBelow_horn_eval safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega))))
  have he : Prov Γ0 _ := horn_elim safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega)))) assumeHead
  rw [safeSubstO_eval_subst] at he hEv4
  refine orE6 he ?_ ?_ ?_ ?_ ?_ ?_
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · have hB3 : AllBoundIn 800 906 (.and (.eq (pair3T (.var 0) (.var 1) (impO (.var 2) (.var 3))) (pair3T (.var hv0) (.var hv1) (impO (.var hv2) (.var hv3))))
        (.and (SafeSubstO (.var hv0) (.var hv1) (.var hv2)) (SafeSubstO (.var hv0) (.var hv1) (.var hv3)))) :=
      allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (safeSubstO_boundIn _ _ _) (safeSubstO_boundIn _ _ _))
    refine exE4_low_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩ hB3 hΓ4 hQ4
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv4))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := hv0) (Or.inl (by omega)), safeSubstO_subst (z := hv1) (Or.inl (by omega)),
      safeSubstO_subst (z := hv2) (Or.inl (by omega)), safeSubstO_subst (z := hv3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega,
      show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega]
    exact andI
      (safeSubstO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (andEL (andEL (pair3_inj (andEL assumeHead)))))
        (eqSymm (andER (andEL (pair3_inj (andEL assumeHead)))))
        (eqSymm (pair_injL (tag_inj (andER (pair3_inj (andEL assumeHead)))))) (andEL (andER assumeHead)))
      (safeSubstO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (andEL (andEL (pair3_inj (andEL assumeHead)))))
        (eqSymm (andER (andEL (pair3_inj (andEL assumeHead)))))
        (eqSymm (pair_injR (tag_inj (andER (pair3_inj (andEL assumeHead)))))) (andER (andER assumeHead)))
  · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))

theorem safeSubstO_imp_inv {Γ : List Form} {x s a b : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (SafeSubstO x s (impO a b))) : Prov Γ (.and (SafeSubstO x s a) (SafeSubstO x s b)) := by
  have hi := inst0123 (Γ := Γ) safeSubstO_imp_inv_closed
    (allBoundIn_imp (safeSubstO_boundIn _ _ _) (allBoundIn_and (safeSubstO_boundIn _ _ _) (safeSubstO_boundIn _ _ _)))
    hx hs ha hb
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    safeSubstO_subst (z := 0) (Or.inl (by omega)), safeSubstO_subst (z := 1) (Or.inl (by omega)),
    safeSubstO_subst (z := 2) (Or.inl (by omega)), safeSubstO_subst (z := 3) (Or.inl (by omega)),
    safeSubstO_subst (z := 906) (Or.inr (by omega)), safeSubstO_subst (z := 907) (Or.inr (by omega)),
    safeSubstO_subst (z := 908) (Or.inr (by omega)), safeSubstO_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 s (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free s 908 a (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free s 909 b (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem safeSubstO_neg_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (SafeSubstO (.var 0) (.var 1) (negO (.var 2))) (SafeSubstO (.var 0) (.var 1) (.var 2)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  let Γ0 := [SafeSubstO (.var 0) (.var 1) (negO (.var 2))]
  let Q := SafeSubstO (.var 0) (.var 1) (.var 2)
  have hΓ3 : CtxFreeBelow 3 Γ0 :=
    ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_negO (termBelow_var (by omega))))) (ctxFreeBelow_nil 3)
  have hΓ800 : CtxFreeBelow 800 Γ0 := ctxFreeBelow_mono (by omega) hΓ3
  have hQ3 : AllFreeBelow 3 Q :=
    allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
  have hQ800 : AllFreeBelow 800 Q := allFreeBelow_mono (by omega) hQ3
  have hEv3 : AllFreeBelow 3 ((safeSubstOBody.eval (hornDerivable safeSubstOBody)).subst hornV (pair3T (.var 0) (.var 1) (negO (.var 2)))) :=
    allFreeBelow_horn_eval safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_negO (termBelow_var (by omega))))
  have he : Prov Γ0 _ := horn_elim safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_negO (termBelow_var (by omega)))) assumeHead
  rw [safeSubstO_eval_subst] at he hEv3
  refine orE6 he ?_ ?_ ?_ ?_ ?_ ?_
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · have hB4 : AllBoundIn 800 906 (.and (.eq (pair3T (.var 0) (.var 1) (negO (.var 2))) (pair3T (.var hv0) (.var hv1) (negO (.var hv2)))) (SafeSubstO (.var hv0) (.var hv1) (.var hv2))) :=
      allBoundIn_and (allBoundIn_eq _ _ _ _) (safeSubstO_boundIn _ _ _)
    refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩ hB4 hΓ3 hQ3
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv3)))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := hv0) (Or.inl (by omega)), safeSubstO_subst (z := hv1) (Or.inl (by omega)),
      safeSubstO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    exact safeSubstO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm (andEL (andEL (pair3_inj (andEL assumeHead)))))
      (eqSymm (andER (andEL (pair3_inj (andEL assumeHead)))))
      (eqSymm (tag_inj (andER (pair3_inj (andEL assumeHead))))) (andER assumeHead)
  · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (eqSymm (pair_injR (andEL assumeHead))))

theorem safeSubstO_neg_inv {Γ : List Form} {x s a : Term}
    (hx : TermBelow 800 x) (hs : TermBelow 800 s) (ha : TermBelow 800 a)
    (h : Prov Γ (SafeSubstO x s (negO a))) : Prov Γ (SafeSubstO x s a) := by
  have hi := inst012 (Γ := Γ) safeSubstO_neg_inv_closed
    (allBoundIn_imp (safeSubstO_boundIn _ _ _) (safeSubstO_boundIn _ _ _)) hx hs ha
  simp only [Form.subst, tagT_subst, safeSubstO_subst (z := 0) (Or.inl (by omega)),
    safeSubstO_subst (z := 1) (Or.inl (by omega)), safeSubstO_subst (z := 2) (Or.inl (by omega)),
    safeSubstO_subst (z := 906) (Or.inr (by omega)), safeSubstO_subst (z := 907) (Or.inr (by omega)),
    safeSubstO_subst (z := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 s (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free s 908 a (termBelow_not_mem hs (by omega))] at hi
  exact impE hi h

/-- `PaRankO f r`: NNF-aligned logical rank of an `ObjectCon` formula (`negO` preserves rank, matching `RankF (CloseF pol env f)`). -/
def paRankOBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (eqnO (.var hv0) (.var hv1)) .zero)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (ltnO (.var hv0) (.var hv1)) .zero)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pairT (impO (.var hv0) (.var hv1)) (.succ (.var hv4)))))
        (.and (.req (pairT (.var hv0) (.var hv2))) (.and (.req (pairT (.var hv1) (.var hv3))) (.pure (MaxN (.var hv2) (.var hv3) (.var hv4)))))))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pairT (negO (.var hv0)) (.var hv1)))) (.req (pairT (.var hv0) (.var hv1))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (allO (.var hv0) (.var hv1)) (.succ (.var hv2))))) (.req (pairT (.var hv1) (.var hv2))))))))))

theorem paRankOBody_valid : paRankOBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 0 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) valid_term_zero)⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) valid_term_zero)⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_succ (valid_term_var (Or.inr (by simp))))),
     ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
      ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
       maxN_valid (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 3 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_succ (valid_term_var (Or.inr (by simp))))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩

def PaRankO (f r : Term) : Form := hornDerivable paRankOBody (pairT f r)

theorem paRankO_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (f r s : Term) :
    (PaRankO f r).subst z s = PaRankO (f.subst z s) (r.subst z s) := by
  simp only [PaRankO, hornDerivable_subst paRankOBody_valid _ hz, Code.pairT_subst]
theorem paRankO_boundIn (f r : Term) : AllBoundIn 800 906 (PaRankO f r) := hornDerivable_boundIn paRankOBody_valid _
theorem paRankO_congr {Γ : List Form} {f1 r1 f2 r2 : Term}
    (hf1 : TermBelow 800 f1) (hr1 : TermBelow 800 r1) (hf2 : TermBelow 800 f2) (hr2 : TermBelow 800 r2)
    (he1 : Prov Γ (.eq f1 f2)) (he2 : Prov Γ (.eq r1 r2)) (h : Prov Γ (PaRankO f1 r1)) : Prov Γ (PaRankO f2 r2) :=
  hornDerivable_congr paRankOBody_valid (termBelow_pairT hf1 hr1) (termBelow_pairT hf2 hr2) (pair_congr he1 he2) h

theorem paRankO_eval_subst (u : Term) :
    (paRankOBody.eval (hornDerivable paRankOBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.eq u (pairT (eqnO (.var hv0) (.var hv1)) .zero))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (ltnO (.var hv0) (.var hv1)) .zero))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pairT (impO (.var hv0) (.var hv1)) (.succ (.var hv4))))
          (.and (PaRankO (.var hv0) (.var hv2)) (.and (PaRankO (.var hv1) (.var hv3)) (MaxN (.var hv2) (.var hv3) (.var hv4))))))))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq u (pairT (negO (.var hv0)) (.var hv1))) (PaRankO (.var hv0) (.var hv1)))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (allO (.var hv0) (.var hv1)) (.succ (.var hv2)))) (PaRankO (.var hv1) (.var hv2))))))))) := by
  conv => lhs; arg 1; arg 2; unfold paRankOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
    horn_subst paRankOBody_valid (x := hornV) (Or.inl (by omega)),
    PaRankO, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]

theorem paRankO_eqn {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (PaRankO (eqnO a b) .zero) := by
  refine horn_intro paRankOBody_valid (termBelow_pairT (termBelow_eqnO ha hb) (termBelow_zero 800)) ?_
  rw [paRankO_eval_subst]; refine orIL ?_
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) ha ?_
  simp only [Form.subst, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 b _ (allBoundIn_eq _ _ _ _) hb ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem paRankO_ltn {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (PaRankO (ltnO a b) .zero) := by
  refine horn_intro paRankOBody_valid (termBelow_pairT (termBelow_ltnO ha hb) (termBelow_zero 800)) ?_
  rw [paRankO_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) ha ?_
  simp only [Form.subst, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 b _ (allBoundIn_eq _ _ _ _) hb ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem paRankO_imp {Γ : List Form} {a b ra rb m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hra : TermBelow 800 ra) (hrb : TermBelow 800 rb) (hm : TermBelow 800 m)
    (h1 : Prov Γ (PaRankO a ra)) (h2 : Prov Γ (PaRankO b rb)) (h3 : Prov Γ (MaxN ra rb m)) :
    Prov Γ (PaRankO (impO a b) (.succ m)) := by
  refine horn_intro paRankOBody_valid (termBelow_pairT (termBelow_impO ha hb) (termBelow_succ hm)) ?_
  rw [paRankO_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (paRankO_boundIn _ _) (allBoundIn_and (paRankO_boundIn _ _) (maxN_boundIn _ _ _)))))))) ha ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    paRankO_subst (z := hv0) (Or.inl (by omega)), maxN_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv0 a (termBelow_not_mem hm (by omega))]
  refine exI_b hv1 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (paRankO_boundIn _ _) (allBoundIn_and (paRankO_boundIn _ _) (maxN_boundIn _ _ _))))))) hb ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    paRankO_subst (z := hv1) (Or.inl (by omega)), maxN_subst, Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv1 b (termBelow_not_mem hm (by omega))]
  refine exI_b hv2 ra _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (paRankO_boundIn _ _) (allBoundIn_and (paRankO_boundIn _ _) (maxN_boundIn _ _ _)))))) hra ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    tagT_subst, Code.pairT_subst, paRankO_subst (z := hv2) (Or.inl (by omega)), maxN_subst, Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free a hv2 ra (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 ra (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv2 ra (termBelow_not_mem hm (by omega))]
  refine exI_b hv3 rb _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (paRankO_boundIn _ _) (allBoundIn_and (paRankO_boundIn _ _) (maxN_boundIn _ _ _))))) hrb ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv4 ≠ hv3 by omega),
    tagT_subst, Code.pairT_subst, paRankO_subst (z := hv3) (Or.inl (by omega)), maxN_subst, Term.subst, ↓reduceIte,
    show hv4 ≠ hv3 by omega,
    term_subst_of_not_free a hv3 rb (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 rb (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free ra hv3 rb (termBelow_not_mem hra (by omega)), term_subst_of_not_free m hv3 rb (termBelow_not_mem hm (by omega))]
  refine exI_b hv4 m _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (paRankO_boundIn _ _) (allBoundIn_and (paRankO_boundIn _ _) (maxN_boundIn _ _ _)))) hm ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, paRankO_subst (z := hv4) (Or.inl (by omega)), maxN_subst,
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv4 m (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv4 m (termBelow_not_mem hb (by omega)), term_subst_of_not_free ra hv4 m (termBelow_not_mem hra (by omega)),
    term_subst_of_not_free rb hv4 m (termBelow_not_mem hrb (by omega)), term_subst_of_not_free m hv4 m (termBelow_not_mem hm (by omega))]
  exact andI (eqRefl _) (andI h1 (andI h2 h3))

theorem paRankO_neg {Γ : List Form} {a r : Term} (ha : TermBelow 800 a) (hr : TermBelow 800 r)
    (h : Prov Γ (PaRankO a r)) : Prov Γ (PaRankO (negO a) r) := by
  refine horn_intro paRankOBody_valid (termBelow_pairT (termBelow_negO ha) hr) ?_
  rw [paRankO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (paRankO_boundIn _ _))) ha ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst,
    paRankO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free r hv0 a (termBelow_not_mem hr (by omega))]
  refine exI_b hv1 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (paRankO_boundIn _ _)) hr ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, paRankO_subst (z := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv1 r (termBelow_not_mem ha (by omega)), term_subst_of_not_free r hv1 r (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h

theorem paRankO_all {Γ : List Form} {x a r : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hr : TermBelow 800 r)
    (h : Prov Γ (PaRankO a r)) : Prov Γ (PaRankO (allO x a) (.succ r)) := by
  refine horn_intro paRankOBody_valid (termBelow_pairT (termBelow_allO hx ha) (termBelow_succ hr)) ?_
  rw [paRankO_eval_subst]; refine orIR (orIR (orIR (orIR ?_)))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (paRankO_boundIn _ _)))) hx ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, paRankO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r hv0 x (termBelow_not_mem hr (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (paRankO_boundIn _ _))) ha ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst,
    paRankO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r hv1 a (termBelow_not_mem hr (by omega))]
  refine exI_b hv2 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (paRankO_boundIn _ _)) hr ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, paRankO_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 r (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv2 r (termBelow_not_mem ha (by omega)), term_subst_of_not_free r hv2 r (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h

/-- Every valid `ObjectCon` formula has a `PaRankO` value. -/
theorem paRankO_total_closed :
    Derives (.all 0 (.imp (IsFormO (.var 0)) (.ex fb0 (PaRankO (.var 0) (.var fb0))))) := by
  let P : Form := .ex fb0 (PaRankO (.var 0) (.var fb0))
  have hBP : AllBoundIn 700 906 P := allBoundIn_mono (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (paRankO_boundIn _ _))
  have hP795 : 795 ∉ boundVars P := fun hm => by
    have := allBoundIn_ex (lo := 800) (hi := 906) (by omega) (by omega) (paRankO_boundIn (.var 0) (.var fb0)) 795 hm; omega
  have hP1 : AllFreeBelow 1 P := allFreeBelow_ex fun w hw => by
    have hm := hornDerivable_freeVars paRankOBody_valid _ w hw
    simp only [pairT_vars, Term.vars, List.mem_singleton] at hm
    rcases hm with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
  refine horn_ind_closed isFormOBody_valid P hBP hP795 hP1 ?_
  have hEv2 := allFreeBelow_horn_ind_eval isFormOBody_valid P hP1 (N := 2) (by omega)
  have hEvEq : ((isFormOBody.eval (fun u => .and (hornDerivable isFormOBody u) (PAt 795 (P.subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (eqnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
      (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (ltnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
      (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (impO (.var hv0) (.var hv1)))
            (.and (.and (IsFormO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
                  (.and (IsFormO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1)))))))
      (.or (.ex hv0 (.and (.eq (.var 1) (negO (.var hv0))) (.and (IsFormO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))))
           (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (allO (.var hv0) (.var hv1)))
            (.and (IsFormO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1))))))))) := by
    have hP795sub : ∀ t, (PAt 795 (P.subst 0 (.var 795)) t).subst hornV (.var 1) = PAt 795 (P.subst 0 (.var 795)) (t.subst hornV (.var 1)) := fun t => by
      simp only [PAt, form_subst_ex_ne (show (795 : Nat) ≠ hornV by omega), form_subst_and, Form.subst, Term.subst,
        show (795 : Nat) ≠ hornV by omega, ↓reduceIte,
        Horn.form_subst_of_not_free (P.subst 0 (.var 795)) hornV (.var 1) (fun hm => by
          rcases form_freeVars_subst_sub P 0 (.var 795) hm with h1 | h2
          · have := hP1 hornV h1.1; omega
          · simp [Term.vars] at h2)]
    conv => lhs; arg 1; arg 2; unfold isFormOBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
      Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := hornV) (Or.inl (by omega)), horn_subst isFormOBody_valid (x := hornV) (Or.inl (by omega)),
      IsFormO, hP795sub, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
  have hGoalEq : P.subst 0 (.var 1) = .ex fb0 (PaRankO (.var 1) (.var fb0)) := by
    simp only [P, form_subst_ex_ne (show fb0 ≠ 0 by omega), paRankO_subst (z := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show fb0 ≠ 0 by omega]
  rw [hGoalEq]
  have hQ2 : AllFreeBelow 2 (.ex fb0 (PaRankO (.var 1) (.var fb0))) := allFreeBelow_ex fun w hw => by
    have hm := hornDerivable_freeVars paRankOBody_valid _ w hw
    simp only [pairT_vars, Term.vars, List.mem_singleton] at hm
    rcases hm with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 (P.subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact hBP z hz))
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → z ≠ 0 → 1 ≤ z →
      (PAt 795 (P.subst 0 (.var 795)) t).subst z s = PAt 795 (P.subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 h3 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free (P.subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub P 0 (.var 795) hm with ha | hb
        · have := hP1 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  rw [hEvEq] at hEv2 ⊢
  refine orE5_head ?_ ?_ ?_ ?_ ?_
  · -- eqnO
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_mono (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))))
      (ctxFreeBelow_nil 2) hQ2 (allFreeBelow_or_left hEv2) fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)),
      isTermO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega]
    refine exI_b fb0 .zero (PaRankO (.var 1) (.var fb0)) (paRankO_boundIn _ _) (termBelow_zero 800) ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
    exact paRankO_congr (termBelow_eqnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
      (termBelow_var (by omega)) (termBelow_zero 800) (eqSymm (andEL assumeHead)) (eqRefl .zero)
      (paRankO_eqn (termBelow_var (by omega)) (termBelow_var (by omega)))
  · -- ltnO
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_mono (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _))))
      (ctxFreeBelow_nil 2) hQ2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)),
      isTermO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega]
    refine exI_b fb0 .zero (PaRankO (.var 1) (.var fb0)) (paRankO_boundIn _ _) (termBelow_zero 800) ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
    exact paRankO_congr (termBelow_ltnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
      (termBelow_var (by omega)) (termBelow_zero 800) (eqSymm (andEL assumeHead)) (eqRefl .zero)
      (paRankO_ltn (termBelow_var (by omega)) (termBelow_var (by omega)))
  · -- impO
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQ2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx12 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    have hIH0 := pAtE_795 P (.var 10) hBP hP795 hP1 (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andEL (andER assumeHead)))
    have hIH1 := pAtE_795 P (.var 11) hBP hP795 hP1 (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER (andER assumeHead)))
    simp only [P, form_subst_ex_ne (show fb0 ≠ 0 by omega), paRankO_subst (z := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb0 ≠ 0 by omega] at hIH0 hIH1
    refine exE1_low fb0 12 hIH0 (by omega) ⟨by omega, by omega⟩ (paRankO_boundIn _ _) hCtx12 (allFreeBelow_mono (by omega) hQ2)
      (allFreeBelow_ex fun w hw => by have hm := hornDerivable_freeVars paRankOBody_valid _ w hw; simp only [pairT_vars, Term.vars, List.mem_singleton] at hm; rcases hm with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx13 => ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ fb0 by omega] at hCtx13 ⊢
    refine exE1_low fb0 13 (weakHead hIH1) (by omega) ⟨by omega, by omega⟩ (paRankO_boundIn _ _) hCtx13 (allFreeBelow_mono (by omega) hQ2)
      (allFreeBelow_ex fun w hw => by have hm := hornDerivable_freeVars paRankOBody_valid _ w hw; simp only [pairT_vars, Term.vars, List.mem_singleton] at hm; rcases hm with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx14 => ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb0 by omega] at hCtx14 ⊢
    refine exE1_low hv0 14 (maxN_total (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (by omega) ⟨by omega, by omega⟩
      (maxN_boundIn _ _ _) hCtx14 (allFreeBelow_mono (by omega) hQ2)
      (allFreeBelow_ex fun w hw => by
        simp only [MaxN, Form.or, Form.and, Form.le, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hw
        rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> first | exact Or.inl rfl | exact Or.inr (by omega)) fun _ => ?_
    simp only [maxN_subst, Term.subst, ↓reduceIte, show (12 : Nat) ≠ hv0 by omega, show (13 : Nat) ≠ hv0 by omega]
    refine exI_b fb0 (.succ (.var 14)) (PaRankO (.var 1) (.var fb0)) (paRankO_boundIn _ _) (termBelow_succ (termBelow_var (by omega))) ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
    exact paRankO_congr (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqRefl _)
      (paRankO_imp (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)
  · -- negO
    refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQ2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx11 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega) (by omega), Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    have hIH0 := pAtE_795 P (.var 10) hBP hP795 hP1 (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx11) (andER (andER assumeHead))
    simp only [P, form_subst_ex_ne (show fb0 ≠ 0 by omega), paRankO_subst (z := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb0 ≠ 0 by omega] at hIH0
    refine exE1_low fb0 11 hIH0 (by omega) ⟨by omega, by omega⟩ (paRankO_boundIn _ _) hCtx11 (allFreeBelow_mono (by omega) hQ2)
      (allFreeBelow_ex fun w hw => by have hm := hornDerivable_freeVars paRankOBody_valid _ w hw; simp only [pairT_vars, Term.vars, List.mem_singleton] at hm; rcases hm with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ fb0 by omega]
    refine exI_b fb0 (.var 11) (PaRankO (.var 1) (.var fb0)) (paRankO_boundIn _ _) (termBelow_var (by omega)) ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
    exact paRankO_congr (termBelow_negO (termBelow_var (by omega))) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
      (paRankO_neg (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
  · -- allO
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQ2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx12 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    have hIH1 := pAtE_795 P (.var 11) hBP hP795 hP1 (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER assumeHead))
    simp only [P, form_subst_ex_ne (show fb0 ≠ 0 by omega), paRankO_subst (z := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb0 ≠ 0 by omega] at hIH1
    refine exE1_low fb0 12 hIH1 (by omega) ⟨by omega, by omega⟩ (paRankO_boundIn _ _) hCtx12 (allFreeBelow_mono (by omega) hQ2)
      (allFreeBelow_ex fun w hw => by have hm := hornDerivable_freeVars paRankOBody_valid _ w hw; simp only [pairT_vars, Term.vars, List.mem_singleton] at hm; rcases hm with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb0 by omega]
    refine exI_b fb0 (.succ (.var 12)) (PaRankO (.var 1) (.var fb0)) (paRankO_boundIn _ _) (termBelow_succ (termBelow_var (by omega))) ?_
    simp only [paRankO_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
    exact paRankO_congr (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
      (paRankO_all (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)

theorem paRankO_total {Γ : List Form} {f : Term} (hf : TermBelow 800 f) (h : Prov Γ (IsFormO f)) :
    Prov Γ (.ex fb0 (PaRankO f (.var fb0))) := by
  have hi := inst0 (Γ := Γ) paRankO_total_closed
    (allBoundIn_imp (isFormO_boundIn _) (allBoundIn_ex (by omega) (by omega) (paRankO_boundIn _ _))) hf
  simp only [Form.subst, form_subst_ex_ne (show fb0 ≠ 0 by omega),
    isFormO_subst (x := 0) (Or.inl (by omega)), paRankO_subst (z := 0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show fb0 ≠ 0 by omega] at hi
  exact impE hi h

/-- Every `PaRankO f r` satisfies `r ≤ f` (no `IsFormO` premise needed!). -/
theorem paRankO_le_code_closed :
    Derives (.all 0 (.all 1 (.imp (PaRankO (.var 0) (.var 1)) (.le (.var 1) (.var 0))))) := by
  let Q : Form := .le (.var 1) (.var 0)
  have hBQ : AllBoundIn 702 906 Q := allBoundIn_lt _ _ _ _
  have hQ795 : 795 ∉ boundVars Q := by simp [Q, Form.le, boundVars]
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega))
  refine horn_ind2_closed paRankOBody_valid Q hBQ hQ795 hQ2 ?_
  have hEv2 := allFreeBelow_horn_ind_eval paRankOBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
      (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
        · have := p2_freeBelow1 hQ2 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  have hEvEq : ((paRankOBody.eval (fun u => .and (hornDerivable paRankOBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (eqnO (.var hv0) (.var hv1)) .zero))))
      (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (ltnO (.var hv0) (.var hv1)) .zero))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (impO (.var hv0) (.var hv1)) (.succ (.var hv4))))
            (.and (.and (PaRankO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
            (.and (.and (PaRankO (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))
                  (MaxN (.var hv2) (.var hv3) (.var hv4))))))))))
      (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (negO (.var hv0)) (.var hv1)))
            (.and (PaRankO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1)))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (allO (.var hv0) (.var hv1)) (.succ (.var hv2))))
            (.and (PaRankO (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold paRankOBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
      form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
      form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
      horn_subst paRankOBody_valid (x := hornV) (Or.inl (by omega)),
      PaRankO, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
      show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
  have hQ2AtEq : ∀ a b, TermBelow 700 a → TermBelow 700 b → Q2At Q a b = .le b a := fun a b ha hb => by
    simp only [Q2At, Q, Form.le, Form.subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
      show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega))]
  rw [hEvEq] at hEv2 ⊢
  refine orE5_head ?_ ?_ ?_ ?_ ?_
  · -- eqnO
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
      (termBelow_eqnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700) assumeHead ?_
    rw [hQ2AtEq _ _ (termBelow_eqnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700)]
    exact zeroLe _
  · -- ltnO
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
      (termBelow_ltnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700) assumeHead ?_
    rw [hQ2AtEq _ _ (termBelow_ltnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700)]
    exact zeroLe _
  · -- impO
    refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _))
        (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _))
          (allBoundIn_mono (by omega) (by omega) (maxN_boundIn _ _ _)))))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx15 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
      paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)),
      paRankO_subst (z := hv2) (Or.inl (by omega)), paRankO_subst (z := hv3) (Or.inl (by omega)),
      paRankO_subst (z := hv4) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
      hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
      hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
      show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
      show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
    have hCtx700 := ctxFreeBelow_mono (N := 700) (by omega) hCtx15
    have h1 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx700 (andER (andEL (andER assumeHead)))
    have h2 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx700 (andER (andEL (andER (andER assumeHead))))
    rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at h1 h2
    have h12 := leLtTransCtx h1 (ltTransCtx (pair_fst_lt (.var 10) (.var 11)) (tag_arg_lt 2 _))
    have h13 := leLtTransCtx h2 (ltTransCtx (pair_snd_lt (.var 10) (.var 11)) (tag_arg_lt 2 _))
    refine p2_mk hBQ hCtx700 (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_succ (termBelow_var (by omega))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))]
    exact orE (andER (andER (andER assumeHead)))
      (succLeOfLt (ltRwL _ (eqSymm (andER assumeHead)) (weakHead h13)))
      (succLeOfLt (ltRwL _ (eqSymm (andER assumeHead)) (weakHead h12)))
  · -- negO
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx12 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    have hCtx700 := ctxFreeBelow_mono (N := 700) (by omega) hCtx12
    have h1 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx700 (andER (andER assumeHead))
    rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at h1
    refine p2_mk hBQ hCtx700 (termBelow_negO (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (termBelow_negO (termBelow_var (by omega))) (termBelow_var (by omega))]
    exact leOfLt (leLtTransCtx h1 (tag_arg_lt 3 _))
  · -- allO
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)), paRankO_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have hCtx700 := ctxFreeBelow_mono (N := 700) (by omega) hCtx13
    have h1 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx700 (andER (andER assumeHead))
    rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at h1
    refine p2_mk hBQ hCtx700 (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))]
    exact succLeOfLt (leLtTransCtx h1 (ltTransCtx (pair_snd_lt (.var 10) (.var 11)) (tag_arg_lt 4 _)))

theorem paRankO_le_code {Γ : List Form} {f r : Term} (hf : TermBelow 800 f) (hr : TermBelow 800 r)
    (h : Prov Γ (PaRankO f r)) : Prov Γ (.le r f) := by
  have hi := inst01 (Γ := Γ) paRankO_le_code_closed (allBoundIn_imp (paRankO_boundIn _ _) (allBoundIn_lt _ _ _ _)) hf hr
  simp only [Form.subst, Form.le, paRankO_subst (z := 0) (Or.inl (by omega)), paRankO_subst (z := 1) (Or.inl (by omega)),
    paRankO_subst (z := 906) (Or.inr (by omega)), paRankO_subst (z := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free f 907 r (termBelow_not_mem hf (by omega))] at hi
  exact impE hi h

/-- `PaRankO` is functional (`PaRankO f r1 → PaRankO f r2 → r1 = r2`). -/
theorem paRankO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (PaRankO (.var 0) (.var 1)) (.imp (PaRankO (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
  let Q : Form := .all 705 (.imp (PaRankO (.var 0) (.var 705)) (.eq (.var 1) (.var 705)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := by
    intro hm; simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | (h | h)
    · omega
    · have := paRankO_boundIn (.var 0) (.var 705) 795 h; omega
    · exact nomatch h
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with h1 | (rfl | rfl)
    · have hm := hornDerivable_freeVars paRankOBody_valid _ z h1
      simp only [pairT_vars, Term.vars, List.mem_singleton] at hm
      rcases hm with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ2AtEq : ∀ a b, TermBelow 700 a → TermBelow 700 b →
      Q2At Q a b = .all 705 (.imp (PaRankO a (.var 705)) (.eq b (.var 705))) := fun a b ha hb => by
    simp only [Q2At, Q, Form.subst, paRankO_subst (z := 0) (Or.inl (by omega)), paRankO_subst (z := 1) (Or.inl (by omega)),
      paRankO_subst (z := 700) (Or.inl (by omega)), paRankO_subst (z := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.imp (PaRankO (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed paRankOBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval paRankOBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((paRankOBody.eval (fun u => .and (hornDerivable paRankOBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (eqnO (.var hv0) (.var hv1)) .zero))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (ltnO (.var hv0) (.var hv1)) .zero))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (impO (.var hv0) (.var hv1)) (.succ (.var hv4))))
              (.and (.and (PaRankO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
              (.and (.and (PaRankO (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))
                    (MaxN (.var hv2) (.var hv3) (.var hv4))))))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (negO (.var hv0)) (.var hv1)))
              (.and (PaRankO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1)))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (allO (.var hv0) (.var hv1)) (.succ (.var hv2))))
              (.and (PaRankO (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold paRankOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
        horn_subst paRankOBody_valid (x := hornV) (Or.inl (by omega)),
        PaRankO, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hUse705 : ∀ {Δ : List Form} {a r1 r2 : Term}, TermBelow 700 a → TermBelow 700 r1 → TermBelow 800 r2 →
        Prov Δ (.all 705 (.imp (PaRankO a (.var 705)) (.eq r1 (.var 705)))) → Prov Δ (PaRankO a r2) → Prov Δ (.eq r1 r2) := by
      intro Δ a r1 r2 ha hr1 hr2 hall hp
      have hi := allE 705 r2 _ (safe_of_boundIn_below (allBoundIn_imp (paRankO_boundIn _ _) (allBoundIn_eq _ _ _ _)) hr2) hall
      simp only [Form.subst, paRankO_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        term_subst_of_not_free a 705 r2 (termBelow_not_mem ha (by omega)),
        term_subst_of_not_free r1 705 r2 (termBelow_not_mem hr1 (by omega))] at hi
      exact impE hi hp
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_ ?_ ?_
    · -- eqnO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hCtx700 := ctxFreeBelow_mono (N := 700) (by omega) hCtx12
      refine p2_mk hBQ hCtx700 (termBelow_eqnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_eqnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx700 (by omega)) (impI ?_)
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx700
      have hQ800 : AllFreeBelow 800 (.eq .zero (.var 705)) := allFreeBelow_eq (termBelow_zero 800) (termBelow_var (by omega))
      refine horn_elim_head paRankOBody_valid (termBelow_pairT (termBelow_eqnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) ?_
      rw [paRankO_eval_subst]
      refine orE5_head ?_ ?_ ?_ ?_ ?_
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (eqSymm (pair_injR assumeHead))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
    · -- ltnO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hCtx700 := ctxFreeBelow_mono (N := 700) (by omega) hCtx12
      refine p2_mk hBQ hCtx700 (termBelow_ltnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_ltnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx700 (by omega)) (impI ?_)
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx700
      have hQ800 : AllFreeBelow 800 (.eq .zero (.var 705)) := allFreeBelow_eq (termBelow_zero 800) (termBelow_var (by omega))
      refine horn_elim_head paRankOBody_valid (termBelow_pairT (termBelow_ltnO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) ?_
      rw [paRankO_eval_subst]
      refine orE5_head ?_ ?_ ?_ ?_ ?_
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (eqSymm (pair_injR assumeHead))
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
    · -- impO
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _))
            (allBoundIn_mono (by omega) (by omega) (maxN_boundIn _ _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
        paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)),
        paRankO_subst (z := hv2) (Or.inl (by omega)), paRankO_subst (z := hv3) (Or.inl (by omega)),
        paRankO_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER (andER assumeHead))))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH1 hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_succ (termBelow_var (by omega))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx15
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hQ706 : AllFreeBelow 706 (.eq (.succ (.var 14)) (.var 705)) := allFreeBelow_eq (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
      have hQ800 : AllFreeBelow 800 (.eq (.succ (.var 14)) (.var 705)) := allFreeBelow_mono (by omega) hQ706
      have hEv' : AllFreeBelow 706 ((paRankOBody.eval (hornDerivable paRankOBody)).subst hornV (pairT (impO (.var 10) (.var 11)) (.var 705))) :=
        allFreeBelow_horn_eval paRankOBody_valid (termBelow_pairT (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      refine horn_elim_head paRankOBody_valid (termBelow_pairT (termBelow_impO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) ?_
      rw [paRankO_eval_subst] at hEv' ⊢
      refine orE5_head ?_ ?_ ?_ ?_ ?_
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · refine exE5_low_head hv0 hv1 hv2 hv3 hv4 710 711 712 713 714 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (paRankO_boundIn _ _) (allBoundIn_and (paRankO_boundIn _ _) (maxN_boundIn _ _ _))))
          hCtx706 hQ706 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv'))) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
          paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)),
          paRankO_subst (z := hv2) (Or.inl (by omega)), paRankO_subst (z := hv3) (Or.inl (by omega)),
          paRankO_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega, show (705 : Nat) ≠ hv3 by omega, show (705 : Nat) ≠ hv4 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
          show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
          show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (710 : Nat) ≠ hv3 by omega, show (710 : Nat) ≠ hv4 by omega,
          show (711 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv3 by omega, show (711 : Nat) ≠ hv4 by omega,
          show (712 : Nat) ≠ hv3 by omega, show (712 : Nat) ≠ hv4 by omega, show (713 : Nat) ≠ hv4 by omega]
        exact eqTrans (congrSucc (maxN_unique (maxN_congr
          (hUse705 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hIH1)
            (paRankO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (eqSymm (pair_injL (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andEL (andER assumeHead))))
          (hUse705 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hIH2)
            (paRankO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andEL (andER (andER assumeHead)))))
          (eqRefl _) (andER (andER (andER (weakHead assumeHead))))) (andER (andER (andER assumeHead)))))
          (eqSymm (pair_injR (andEL assumeHead)))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
    · -- negO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH1
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (termBelow_negO (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_negO (termBelow_var (by omega))) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx12
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hQ706 : AllFreeBelow 706 (.eq (.var 11) (.var 705)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
      have hQ800 : AllFreeBelow 800 (.eq (.var 11) (.var 705)) := allFreeBelow_mono (by omega) hQ706
      have hEv' : AllFreeBelow 706 ((paRankOBody.eval (hornDerivable paRankOBody)).subst hornV (pairT (negO (.var 10)) (.var 705))) :=
        allFreeBelow_horn_eval paRankOBody_valid (termBelow_pairT (termBelow_negO (termBelow_var (by omega))) (termBelow_var (by omega)))
      refine horn_elim_head paRankOBody_valid (termBelow_pairT (termBelow_negO (termBelow_var (by omega))) (termBelow_var (by omega))) ?_
      rw [paRankO_eval_subst] at hEv' ⊢
      refine orE5_head ?_ ?_ ?_ ?_ ?_
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · refine exE2_low_head hv0 hv1 710 711 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (paRankO_boundIn _ _)) hCtx706 hQ706
          (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv')))) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
          paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega,
          show hv1 ≠ hv0 by omega, show (710 : Nat) ≠ hv1 by omega]
        exact eqTrans (hUse705 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hIH1)
          (paRankO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (eqSymm (tag_inj (pair_injL (andEL assumeHead)))) (eqRefl _) (andER assumeHead))) (eqSymm (pair_injR (andEL assumeHead)))
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
    · -- allO
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (paRankO_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)), paRankO_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH1
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_succ (termBelow_var (by omega))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx13
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hQ706 : AllFreeBelow 706 (.eq (.succ (.var 12)) (.var 705)) := allFreeBelow_eq (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
      have hQ800 : AllFreeBelow 800 (.eq (.succ (.var 12)) (.var 705)) := allFreeBelow_mono (by omega) hQ706
      have hEv' : AllFreeBelow 706 ((paRankOBody.eval (hornDerivable paRankOBody)).subst hornV (pairT (allO (.var 10) (.var 11)) (.var 705))) :=
        allFreeBelow_horn_eval paRankOBody_valid (termBelow_pairT (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      refine horn_elim_head paRankOBody_valid (termBelow_pairT (termBelow_allO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) ?_
      rw [paRankO_eval_subst] at hEv' ⊢
      refine orE5_head ?_ ?_ ?_ ?_ ?_
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL assumeHead))
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hQ800 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · refine exE3_low_head hv0 hv1 hv2 710 711 712 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (paRankO_boundIn _ _)) hCtx706 hQ706
          (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv')))) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
          paRankO_subst (z := hv0) (Or.inl (by omega)), paRankO_subst (z := hv1) (Or.inl (by omega)), paRankO_subst (z := hv2) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv2 by omega]
        exact eqTrans (congrSucc (hUse705 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead hIH1)
          (paRankO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER assumeHead)))) (eqSymm (pair_injR (andEL assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [PaRankO (.var 0) (.var 2), PaRankO (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0
  rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (paRankO_boundIn _ _) (allBoundIn_eq _ _ _ _)) (termBelow_var (by omega))) hQ
  simp only [Form.subst, paRankO_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  exact impE h2 assumeHead

theorem paRankO_unique {Γ : List Form} {f r1 r2 : Term}
    (hf : TermBelow 800 f) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (h1 : Prov Γ (PaRankO f r1)) (h2 : Prov Γ (PaRankO f r2)) : Prov Γ (.eq r1 r2) := by
  have hi := inst012 (Γ := Γ) paRankO_unique_closed
    (allBoundIn_imp (paRankO_boundIn _ _) (allBoundIn_imp (paRankO_boundIn _ _) (allBoundIn_eq _ _ _ _))) hf hr1 hr2
  simp only [Form.subst, paRankO_subst (z := 0) (Or.inl (by omega)), paRankO_subst (z := 1) (Or.inl (by omega)),
    paRankO_subst (z := 2) (Or.inl (by omega)), paRankO_subst (z := 906) (Or.inr (by omega)),
    paRankO_subst (z := 907) (Or.inr (by omega)), paRankO_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free f 907 r1 (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 908 r2 (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free r1 908 r2 (termBelow_not_mem hr1 (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ## 2. Pair-Coded Lists & Single-Environment Lookup (`MemL`, `SubL`, `LookupEnv`, `EnvBound`) -/

abbrev nilL : Term := .zero
abbrev consL (h t : Term) : Term := consT h t

theorem termBelow_nilL (N : Nat) : TermBelow N nilL := termBelow_zero N
theorem termBelow_consL {N : Nat} {h t : Term} (hh : TermBelow N h) (ht : TermBelow N t) :
    TermBelow N (consL h t) := termBelow_consT hh ht

/-- `MemL a xs`: `a` occurs in pair-coded list `xs`. -/
def memLBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (.var hv0) (consL (.var hv0) (.var hv1)))))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (consL (.var hv1) (.var hv2)))))
        (.req (pairT (.var hv0) (.var hv2)))))))

theorem memLBody_valid : memLBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))⟩⟩,
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩

def MemL (a xs : Term) : Form := hornDerivable memLBody (pairT a xs)

theorem memL_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (a xs s : Term) :
    (MemL a xs).subst z s = MemL (a.subst z s) (xs.subst z s) := by
  simp only [MemL, hornDerivable_subst memLBody_valid _ hz, Code.pairT_subst]
theorem memL_boundIn (a xs : Term) : AllBoundIn 800 906 (MemL a xs) := hornDerivable_boundIn memLBody_valid _
theorem memL_congr {Γ : List Form} {a1 xs1 a2 xs2 : Term}
    (ha1 : TermBelow 800 a1) (hxs1 : TermBelow 800 xs1) (ha2 : TermBelow 800 a2) (hxs2 : TermBelow 800 xs2)
    (he1 : Prov Γ (.eq a1 a2)) (he2 : Prov Γ (.eq xs1 xs2)) (h : Prov Γ (MemL a1 xs1)) : Prov Γ (MemL a2 xs2) :=
  hornDerivable_congr memLBody_valid (termBelow_pairT ha1 hxs1) (termBelow_pairT ha2 hxs2) (pair_congr he1 he2) h

theorem memL_eval_subst (u : Term) :
    (memLBody.eval (hornDerivable memLBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.eq u (pairT (.var hv0) (consL (.var hv0) (.var hv1))))))
        (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (consL (.var hv1) (.var hv2)))) (MemL (.var hv0) (.var hv2)))))) := by
  conv => lhs; arg 1; arg 2; unfold memLBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
    Form.subst, Code.pairT_subst, consT_subst, horn_subst memLBody_valid (x := hornV) (Or.inl (by omega)),
    MemL, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]

theorem memL_head {Γ : List Form} {a xs : Term} (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) :
    Prov Γ (MemL a (consL a xs)) := by
  refine horn_intro memLBody_valid (termBelow_pairT ha (termBelow_consL ha hxs)) ?_
  rw [memL_eval_subst]; refine orIL ?_
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) ha ?_
  simp only [Form.subst, form_subst_ex_ne (show hv1 ≠ hv0 by omega), Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs hv0 a (termBelow_not_mem hxs (by omega))]
  refine exI_b hv1 xs _ (allBoundIn_eq _ _ _ _) hxs ?_
  simp only [Form.subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv1 xs (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs hv1 xs (termBelow_not_mem hxs (by omega))]
  exact eqRefl _

theorem memL_tail {Γ : List Form} {a b xs : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hxs : TermBelow 800 xs)
    (h : Prov Γ (MemL a xs)) : Prov Γ (MemL a (consL b xs)) := by
  refine horn_intro memLBody_valid (termBelow_pairT ha (termBelow_consL hb hxs)) ?_
  rw [memL_eval_subst]; refine orIR ?_
  refine exI hv0 a _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (memL_boundIn _ _)))) ha) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    Code.pairT_subst, consT_subst, memL_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free xs hv0 a (termBelow_not_mem hxs (by omega))]
  refine exI hv1 b _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (memL_boundIn _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), Code.pairT_subst, consT_subst,
    memL_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free xs hv1 b (termBelow_not_mem hxs (by omega))]
  refine exI hv2 xs _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (memL_boundIn _ _)) hxs) ?_
  simp only [Form.subst, form_subst_and, Code.pairT_subst, consT_subst, memL_subst (z := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a hv2 xs (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 xs (termBelow_not_mem hb (by omega)), term_subst_of_not_free xs hv2 xs (termBelow_not_mem hxs (by omega))]
  exact andI (eqRefl _) h

end PAKit.Buchholz
