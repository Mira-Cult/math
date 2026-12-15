import PAKit.ND

/-!
# Pair Coding, Lists, Tags, and Unconditional Gödel-β Sequences in `BeeperPA.Spec.PA`

Provides machine-independent arithmetic data structures and recursion inside `PAKit.ND.Prov`:
1. `pairT a b = S((a + b)^2 + a)` (identical to `StairCore.ObjectCon.pair`): positivity,
   strict component bounds, injectivity, monotonicity, tagged constructors, and pair-lists
   (`nilT = 0`, `consT h t = pairT (S h) (S t)`).
2. Unconditional Gödel-β sequence API (`betaAt`, `beta_unique`, `beta_congr`, `beta_val_le_b`,
   `beta_total`, `beta_init`, `beta_append_any`, `beta_slice_exists`, `beta_rec_exists`,
   `beta_cov_exists`) parameterized by caller-chosen fresh variable IDs.
-/
namespace PAKit.Code

open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.CertifiedArithmetic TMLibPA.QuantifierBounds TMLibPA.RelationalLet
open TMLibPA.Euclidean TMLibPA.BetaSpecifier TMLibPA.BetaGrowing TMLibPA.BetaGrowingProjection
open TMLibPA.PAPairArithmetic
open PAKit.ND

set_option autoImplicit false

/-! ## 0. Small Context & Freshness Utilities -/

/-- Eliminate a double existential `∃ x, ∃ y, p` cleanly without keeping `∃ y, p` in context. -/
theorem exE2 {Γ : List Form} (x y : Nat) {p q : Form}
    (hxΓ : FreshInCtx x Γ) (hyΓ : FreshInCtx y Γ)
    (hxq : x ∉ q.freeVars) (hyq : y ∉ q.freeVars)
    (hex : Prov Γ (.ex x (.ex y p)))
    (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE x hxΓ hxq hex
    (exE y (freshInCtx_cons (not_mem_freeVars_ex_self y _) hyΓ) hyq assumeHead
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

/-- Upper bound witness: every variable in `vs` is strictly below `N`. -/
def Below (N : Nat) (vs : List Nat) : Prop := ∀ z ∈ vs, z < N

theorem below_freshVar (vs : List Nat) : Below (freshVar vs) vs :=
  fun _ hz => Nat.lt_succ_of_le (le_maxVar hz)

theorem below_mono {M N : Nat} {vs : List Nat} (h : M ≤ N) (hb : Below M vs) : Below N vs :=
  fun z hz => Nat.lt_of_lt_of_le (hb z hz) h

theorem below_appendL {N : Nat} {a b : List Nat} (h : Below N (a ++ b)) : Below N a :=
  fun z hz => h z (List.mem_append_left b hz)

theorem below_appendR {N : Nat} {a b : List Nat} (h : Below N (a ++ b)) : Below N b :=
  fun z hz => h z (List.mem_append_right a hz)

theorem below_not_mem {N k : Nat} {vs : List Nat} (h : Below N vs) (hk : N ≤ k) : k ∉ vs :=
  fun hm => Nat.not_lt_of_ge hk (h k hm)

theorem below_freshInCtx {N k : Nat} {Γ : List Form}
    (h : Below N (Γ.flatMap Form.freeVars)) (hk : N ≤ k) : FreshInCtx k Γ :=
  fun f hf hm => below_not_mem h hk (List.mem_flatMap.mpr ⟨f, hf, hm⟩)

/-! ## 1. Pairing (`ObjectCon.pair`), Tags, and Pair-Coded Lists -/

abbrev pairT (a b : Term) : Term := positivePair a b

def pairN (a b : Nat) : Nat := (a + b) * (a + b) + a + 1

theorem eval_pairT (env : Env) (a b : Term) :
    (pairT a b).eval env = pairN (a.eval env) (b.eval env) := rfl

theorem pairT_vars (a b : Term) :
    ∀ x, x ∈ (pairT a b).vars ↔ x ∈ a.vars ∨ x ∈ b.vars := by
  intro x
  simp only [pairT, positivePair, Term.vars, List.mem_append]
  constructor
  · intro h
    rcases h with ((h1 | h2) | (h3 | h4)) | h5
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inl h3
    · exact Or.inr h4
    · exact Or.inl h5
  · intro h
    rcases h with ha | hb
    · exact Or.inr ha
    · exact Or.inl (Or.inl (Or.inr hb))

theorem not_mem_pairT_vars {x : Nat} {a b : Term} (ha : x ∉ a.vars) (hb : x ∉ b.vars) :
    x ∉ (pairT a b).vars := fun h => by
  rcases (pairT_vars a b x).mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem pairT_subst (a b : Term) (x : Nat) (s : Term) :
    (pairT a b).subst x s = pairT (a.subst x s) (b.subst x s) := rfl

theorem pair_pos {Γ : List Form} (a b : Term) : Prov Γ (.lt .zero (pairT a b)) :=
  zeroLtSucc _

theorem pair_ne_zero {Γ : List Form} (a b : Term) : Prov Γ (.neg (.eq (pairT a b) .zero)) :=
  succNeZero _

theorem pair_fst_lt {Γ : List Form} (a b : Term) : Prov Γ (.lt a (pairT a b)) :=
  ofDerives (first_pair_strict a b)

theorem pair_snd_lt {Γ : List Form} (a b : Term) : Prov Γ (.lt b (pairT a b)) :=
  ofDerives (second_pair_strict a b)

theorem pair_inj {Γ : List Form} {a b c d : Term}
    (h : Prov Γ (.eq (pairT a b) (pairT c d))) : Prov Γ (.and (.eq a c) (.eq b d)) :=
  lift1 (pair_injective a b c d) h

theorem pair_injL {Γ : List Form} {a b c d : Term}
    (h : Prov Γ (.eq (pairT a b) (pairT c d))) : Prov Γ (.eq a c) :=
  andEL (pair_inj h)

theorem pair_injR {Γ : List Form} {a b c d : Term}
    (h : Prov Γ (.eq (pairT a b) (pairT c d))) : Prov Γ (.eq b d) :=
  andER (pair_inj h)

theorem pair_congr {Γ : List Form} {a a' b b' : Term}
    (ha : Prov Γ (.eq a a')) (hb : Prov Γ (.eq b b')) :
    Prov Γ (.eq (pairT a b) (pairT a' b')) := by
  have hs := congrAdd ha hb
  exact congrSucc (congrAdd (congrMul hs hs) ha)

theorem pair_mono {Γ : List Form} {a a' b b' : Term}
    (ha : Prov Γ (.le a a')) (hb : Prov Γ (.le b b')) :
    Prov Γ (.le (pairT a b) (pairT a' b')) := by
  have hs : Prov Γ (.le (.add a b) (.add a' b')) :=
    leTransCtx (addLeAddR b ha) (addLeAddL a' hb)
  have hsq : Prov Γ (.le (.mul (.add a b) (.add a b)) (.mul (.add a' b') (.add a' b'))) :=
    lift1 (square_le (.add a b) (.add a' b')) hs
  have hsum : Prov Γ (.le (.add (.mul (.add a b) (.add a b)) a)
                          (.add (.mul (.add a' b') (.add a' b')) a')) :=
    leTransCtx (addLeAddR a hsq) (addLeAddL (.mul (.add a' b') (.add a' b')) ha)
  exact succLtSucc hsum

/-- Tagged payload term `pairT (num k) a` (matches `StairCore.ObjectCon.tagged`). -/
def tagT (k : Nat) (a : Term) : Term := pairT (.num k) a

theorem tag_inj {Γ : List Form} {k : Nat} {a b : Term}
    (h : Prov Γ (.eq (tagT k a) (tagT k b))) : Prov Γ (.eq a b) :=
  pair_injR h

theorem tag_disj {Γ : List Form} {k k' : Nat} (hne : k ≠ k') (a b : Term) :
    Prov Γ (.neg (.eq (tagT k a) (tagT k' b))) :=
  negI (negE (numNeq hne) (pair_injL assumeHead))

theorem tag_arg_lt {Γ : List Form} (k : Nat) (a : Term) : Prov Γ (.lt a (tagT k a)) :=
  pair_snd_lt (.num k) a

/-- Pair-coded list constructors (`nil = 0`, `cons h t = pair (h+1) (t+1)`). -/
def nilT : Term := .zero
def consT (h t : Term) : Term := pairT (.succ h) (.succ t)

def nilN : Nat := 0
def consN (h t : Nat) : Nat := pairN (h + 1) (t + 1)

theorem not_mem_consT_vars {x : Nat} {h t : Term} (hh : x ∉ h.vars) (ht : x ∉ t.vars) :
    x ∉ (consT h t).vars :=
  not_mem_pairT_vars hh ht

theorem consT_subst (h t : Term) (x : Nat) (s : Term) :
    (consT h t).subst x s = consT (h.subst x s) (t.subst x s) := rfl

theorem cons_pos {Γ : List Form} (h t : Term) : Prov Γ (.lt .zero (consT h t)) :=
  pair_pos (.succ h) (.succ t)

theorem cons_ne_zero {Γ : List Form} (h t : Term) : Prov Γ (.neg (.eq (consT h t) .zero)) :=
  pair_ne_zero (.succ h) (.succ t)

theorem cons_inj {Γ : List Form} {h₁ t₁ h₂ t₂ : Term}
    (heq : Prov Γ (.eq (consT h₁ t₁) (consT h₂ t₂))) :
    Prov Γ (.and (.eq h₁ h₂) (.eq t₁ t₂)) :=
  andI (succInj (pair_injL heq)) (succInj (pair_injR heq))

theorem cons_injL {Γ : List Form} {h₁ t₁ h₂ t₂ : Term}
    (heq : Prov Γ (.eq (consT h₁ t₁) (consT h₂ t₂))) : Prov Γ (.eq h₁ h₂) :=
  andEL (cons_inj heq)

theorem cons_injR {Γ : List Form} {h₁ t₁ h₂ t₂ : Term}
    (heq : Prov Γ (.eq (consT h₁ t₁) (consT h₂ t₂))) : Prov Γ (.eq t₁ t₂) :=
  andER (cons_inj heq)

theorem cons_congr {Γ : List Form} {h₁ h₂ t₁ t₂ : Term}
    (hh : Prov Γ (.eq h₁ h₂)) (ht : Prov Γ (.eq t₁ t₂)) :
    Prov Γ (.eq (consT h₁ t₁) (consT h₂ t₂)) :=
  pair_congr (congrSucc hh) (congrSucc ht)

theorem cons_head_lt {Γ : List Form} (h t : Term) : Prov Γ (.lt h (consT h t)) :=
  ltTransCtx (ltSuccSelf h) (pair_fst_lt (.succ h) (.succ t))

theorem cons_tail_lt {Γ : List Form} (h t : Term) : Prov Γ (.lt t (consT h t)) :=
  ltTransCtx (ltSuccSelf t) (pair_snd_lt (.succ h) (.succ t))

theorem cons_mono {Γ : List Form} {h₁ h₂ t₁ t₂ : Term}
    (hh : Prov Γ (.le h₁ h₂)) (ht : Prov Γ (.le t₁ t₂)) :
    Prov Γ (.le (consT h₁ t₁) (consT h₂ t₂)) :=
  pair_mono (succLtSucc hh) (succLtSucc ht)

/-! ## 2. Gödel-β Sequence Reading, Uniqueness, and Congruence -/

/-- `val` is entry `i` of Gödel-β sequence `(b, c)`, i.e. `val = b mod (1 + (i + 1) * c)`
    using quotient binder `qVar`. Matches `StairCore.ObjectCon.slot` verbatim when `qVar = 21`. -/
def betaAt (qVar : Nat) (b c i val : Term) : Form :=
  boundedSlot qVar b (.succ (.mul (.succ i) c)) val

theorem betaAt_not_free {x qVar : Nat} {b c i val : Term}
    (hb : x ∉ b.vars) (hc : x ∉ c.vars) (hi : x ∉ i.vars) (hv : x ∉ val.vars) :
    x ∉ (betaAt qVar b c i val).freeVars := by
  unfold betaAt boundedSlot
  apply not_mem_freeVars_and
  · simp [Form.freeVars, Term.vars, hv, hi, hc]
  · apply not_mem_freeVars_bEx
    by_cases hxq : x = qVar
    · exact Or.inl hxq
    · exact Or.inr ⟨hb, by simp [Form.freeVars, Term.vars, hxq, hb, hi, hc, hv]⟩

theorem betaAt_safe {x qVar : Nat} {s b c i val : Term}
    (h : qVar = x ∨ qVar ∉ s.vars) : SafeSubst x s (betaAt qVar b c i val) := by
  unfold betaAt boundedSlot
  refine ⟨trivial, safe_bEx ?_⟩
  rcases h with rfl | hns
  · exact Or.inl rfl
  · exact Or.inr ⟨hns, trivial⟩

theorem betaAt_subst {x qVar : Nat} {s b c i val : Term}
    (hne : qVar ≠ x) :
    (betaAt qVar b c i val).subst x s =
      betaAt qVar (b.subst x s) (c.subst x s) (i.subst x s) (val.subst x s) := by
  simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst, hne]

theorem beta_val_le_b {Γ : List Form} (qVar : Nat) {b c i val : Term}
    (qb : qVar ∉ b.vars) (qv : qVar ∉ val.vars)
    (h : Prov Γ (betaAt qVar b c i val)) : Prov Γ (.le val b) :=
  lift1 (boundedSlot_numerator qVar b (.succ (.mul (.succ i) c)) val qb qv) h

theorem beta_rename_q {Γ : List Form} (q1 q2 : Nat) {b c i val : Term}
    (h1b : q1 ∉ b.vars) (h1c : q1 ∉ c.vars) (h1i : q1 ∉ i.vars) (h1v : q1 ∉ val.vars)
    (h2b : q2 ∉ b.vars) (h2c : q2 ∉ c.vars) (h2i : q2 ∉ i.vars) (h2v : q2 ∉ val.vars)
    (h : Prov Γ (betaAt q1 b c i val)) : Prov Γ (betaAt q2 b c i val) := by
  let m := Term.succ (.mul (.succ i) c)
  have h1m : q1 ∉ m.vars := by simp [m, Term.vars, h1i, h1c]
  have h2m : q2 ∉ m.vars := by simp [m, Term.vars, h2i, h2c]
  have hlt : Prov Γ (.lt val m) := andEL h
  let body2 := Form.eq b (.add (.mul (.var q2) m) val)
  have htarget_free : q1 ∉ (Form.bEx q2 (.succ b) body2).freeVars := by
    apply not_mem_freeVars_bEx
    by_cases h12 : q1 = q2
    · exact Or.inl h12
    · exact Or.inr ⟨h1b, by simp [body2, Form.freeVars, Term.vars, h12, h1b, h1m, h1v]⟩
  have hcore : Prov [betaAt q1 b c i val] (.bEx q2 (.succ b) body2) := by
    have hq1_ctx : FreshInCtx q1 [betaAt q1 b c i val] :=
      freshInCtx_cons (betaAt_not_free h1b h1c h1i h1v) (freshInCtx_nil q1)
    refine bExE q1 (.succ b) hq1_ctx htarget_free (andER assumeHead) ?_
    have hsub : body2.subst q2 (.var q1) = .eq b (.add (.mul (.var q1) m) val) := by
      simp [body2, Form.subst, Term.subst,
            term_subst_of_not_free b q2 (.var q1) h2b,
            term_subst_of_not_free m q2 (.var q1) h2m,
            term_subst_of_not_free val q2 (.var q1) h2v]
    refine bExI q2 (.succ b) (.var q1) body2 h2b trivial assumeHead ?_
    rw [hsub]
    exact weakHead assumeHead
  exact andI hlt (cut h (weakSub (fun f hf => by
    have heq := List.mem_singleton.mp hf; subst heq; exact List.mem_cons_self) hcore))

theorem div_rem_unique {Γ : List Form} {b m q1 q2 v1 v2 : Term}
    (hv1 : Prov Γ (.lt v1 m)) (hv2 : Prov Γ (.lt v2 m))
    (he1 : Prov Γ (.eq b (.add (.mul q1 m) v1)))
    (he2 : Prov Γ (.eq b (.add (.mul q2 m) v2))) :
    Prov Γ (.eq v1 v2) := by
  have h12 : Prov Γ (.eq (.add (.mul q1 m) v1) (.add (.mul q2 m) v2)) :=
    eqTrans (eqSymm he1) he2
  have hstep : ∀ (Δ : List Form) (a c u w : Term),
      Prov Δ (.lt a c) → Prov Δ (.lt u m) →
      Prov Δ (.lt (.add (.mul a m) u) (.add (.mul c m) w)) := by
    intro Δ a c u w hac hum
    have h1 : Prov Δ (.lt (.add (.mul a m) u) (.add (.mul a m) m)) := by
      have hle : Prov Δ (.le (.add (.mul a m) (.succ u)) (.add (.mul a m) m)) :=
        addLeAddL (.mul a m) (succLeOfLt hum)
      exact ltOfSuccLe (leRwL (.add (.mul a m) m) (addSucc (.mul a m) u) hle)
    have h2 : Prov Δ (.eq (.add (.mul a m) m) (.mul (.succ a) m)) := eqSymm (succMul a m)
    have h3 : Prov Δ (.le (.mul (.succ a) m) (.mul c m)) := mulLeMulR m (succLeOfLt hac)
    have h4 : Prov Δ (.le (.mul c m) (.add (.mul c m) w)) := leftLeAdd (.mul c m) w
    exact ltLeTransCtx (ltRwR (.add (.mul a m) u) h2 h1) (leTransCtx h3 h4)
  refine triCases q1 q2 ?_ ?_ ?_
  · have hlt := hstep (.lt q1 q2 :: Γ) q1 q2 v1 v2 assumeHead (weakHead hv1)
    exact botE (negE (ltIrrefl (.add (.mul q2 m) v2)) (ltRwL _ (weakHead h12) hlt))
  · have hmul : Prov (.eq q1 q2 :: Γ) (.eq (.mul q1 m) (.mul q2 m)) := congrMulL m assumeHead
    have hadd : Prov (.eq q1 q2 :: Γ) (.eq (.add (.mul q1 m) v1) (.add (.mul q1 m) v2)) :=
      eqTrans (weakHead h12) (congrAddL v2 (eqSymm hmul))
    exact addCancelL hadd
  · have hlt := hstep (.lt q2 q1 :: Γ) q2 q1 v2 v1 assumeHead (weakHead hv2)
    exact botE (negE (ltIrrefl (.add (.mul q1 m) v1)) (ltRwL _ (eqSymm (weakHead h12)) hlt))

theorem beta_unique {Γ : List Form} (q1 q2 : Nat) {b c i v1 v2 : Term}
    (h1b : q1 ∉ b.vars) (h1c : q1 ∉ c.vars) (h1i : q1 ∉ i.vars) (h1v : q1 ∉ v1.vars)
    (h2b : q2 ∉ b.vars) (h2c : q2 ∉ c.vars) (h2i : q2 ∉ i.vars) (h2v : q2 ∉ v2.vars)
    (hb1 : Prov Γ (betaAt q1 b c i v1)) (hb2 : Prov Γ (betaAt q2 b c i v2)) :
    Prov Γ (.eq v1 v2) := by
  let all := b.vars ++ c.vars ++ i.vars ++ v1.vars ++ v2.vars
  let w1 := freshVar all
  let w2 := w1 + 1
  have hbelow : Below w1 all := below_freshVar all
  have hbelow2 : Below w2 all := below_mono (by omega) hbelow
  have hw12 : w1 ≠ w2 := by omega
  have hnf1 : ∀ (t : Term), Below w1 t.vars → w1 ∉ t.vars := fun _ ht => below_not_mem ht (Nat.le_refl _)
  have hnf2 : ∀ (t : Term), Below w2 t.vars → w2 ∉ t.vars := fun _ ht => below_not_mem ht (Nat.le_refl _)
  have b1 : Below w1 b.vars := below_appendL (below_appendL (below_appendL (below_appendL hbelow)))
  have c1 : Below w1 c.vars := below_appendR (below_appendL (below_appendL (below_appendL hbelow)))
  have i1 : Below w1 i.vars := below_appendR (below_appendL (below_appendL hbelow))
  have u1 : Below w1 v1.vars := below_appendR (below_appendL hbelow)
  have u2 : Below w1 v2.vars := below_appendR hbelow
  have w1b := hnf1 b b1; have w1c := hnf1 c c1; have w1i := hnf1 i i1
  have w1v1 := hnf1 v1 u1; have w1v2 := hnf1 v2 u2
  have w2b := hnf2 b (below_mono (by omega) b1)
  have w2c := hnf2 c (below_mono (by omega) c1)
  have w2i := hnf2 i (below_mono (by omega) i1)
  have w2v1 := hnf2 v1 (below_mono (by omega) u1)
  have w2v2 := hnf2 v2 (below_mono (by omega) u2)
  have hr1 : Prov Γ (betaAt w1 b c i v1) := beta_rename_q q1 w1 h1b h1c h1i h1v w1b w1c w1i w1v1 hb1
  have hr2 : Prov Γ (betaAt w2 b c i v2) := beta_rename_q q2 w2 h2b h2c h2i h2v w2b w2c w2i w2v2 hb2
  have hcore : Prov [betaAt w1 b c i v1, betaAt w2 b c i v2] (.eq v1 v2) := by
    have fw1 : FreshInCtx w1 [betaAt w1 b c i v1, betaAt w2 b c i v2] :=
      freshInCtx_cons (betaAt_not_free w1b w1c w1i w1v1)
        (freshInCtx_cons (betaAt_not_free w1b w1c w1i w1v2) (freshInCtx_nil w1))
    refine bExE w1 (.succ b) fw1 (by simp [Form.freeVars, w1v1, w1v2]) (andER assumeHead) ?_
    let m := Term.succ (.mul (.succ i) c)
    have fw2 : FreshInCtx w2
        [.lt (.var w1) (.succ b), .eq b (.add (.mul (.var w1) m) v1),
         betaAt w1 b c i v1, betaAt w2 b c i v2] := by
      refine freshInCtx_cons (by simp [Form.freeVars, Term.vars, Ne.symm hw12, w2b]) ?_
      refine freshInCtx_cons (by simp [m, Form.freeVars, Term.vars, Ne.symm hw12, w2b, w2i, w2c, w2v1]) ?_
      exact freshInCtx_cons (betaAt_not_free w2b w2c w2i w2v1)
        (freshInCtx_cons (betaAt_not_free w2b w2c w2i w2v2) (freshInCtx_nil w2))
    refine bExE w2 (.succ b) fw2 (by simp [Form.freeVars, w2v1, w2v2])
      (andER (weakHead (weakHead (weakHead assumeHead)))) ?_
    exact div_rem_unique
      (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead assumeHead)))
      (weakHead assumeHead)
  exact cut hr2 (cut (weakHead hr1) (weakSub (by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hf1
    · exact List.mem_cons_self
    · have heq := List.mem_singleton.mp hf1; subst heq; exact List.mem_cons_of_mem _ List.mem_cons_self) hcore))

theorem beta_congr {Γ : List Form} (qVar : Nat) {b b' c c' i i' v v' : Term}
    (hbq : qVar ∉ b.vars) (hcq : qVar ∉ c.vars) (hiq : qVar ∉ i.vars) (hvq : qVar ∉ v.vars)
    (hbq' : qVar ∉ b'.vars) (hcq' : qVar ∉ c'.vars) (hiq' : qVar ∉ i'.vars) (hvq' : qVar ∉ v'.vars)
    (hb : Prov Γ (.eq b b')) (hc : Prov Γ (.eq c c'))
    (hi : Prov Γ (.eq i i')) (hv : Prov Γ (.eq v v'))
    (h : Prov Γ (betaAt qVar b c i v)) : Prov Γ (betaAt qVar b' c' i' v') := by
  let all := [qVar] ++ b.vars ++ b'.vars ++ c.vars ++ c'.vars ++ i.vars ++ i'.vars ++ v.vars ++ v'.vars
  let w := freshVar all
  have hbw : Below w all := below_freshVar all
  have hwq : w ≠ qVar := fun heq => by have := hbw qVar (by simp [all]); omega
  have hwb' : w ∉ b'.vars := below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL (below_appendL (below_appendL (below_appendL hbw))))))) (Nat.le_refl _)
  have hwc  : w ∉ c.vars  := below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL (below_appendL (below_appendL hbw)))))) (Nat.le_refl _)
  have hwc' : w ∉ c'.vars := below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL (below_appendL hbw))))) (Nat.le_refl _)
  have hwi  : w ∉ i.vars  := below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL hbw)))) (Nat.le_refl _)
  have hwi' : w ∉ i'.vars := below_not_mem (below_appendR (below_appendL (below_appendL hbw))) (Nat.le_refl _)
  have hwv  : w ∉ v.vars  := below_not_mem (below_appendR (below_appendL hbw)) (Nat.le_refl _)
  have h1 : Prov Γ (betaAt qVar b' c i v) := by
    have hs := eqSubstCtx w b b' (betaAt qVar (.var w) c i v)
      (betaAt_safe (Or.inr hbq)) (betaAt_safe (Or.inr hbq')) hb
      (by simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwc,
                 term_subst_of_not_free _ _ _ hwi, term_subst_of_not_free _ _ _ hwv] using h)
    simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwc,
           term_subst_of_not_free _ _ _ hwi, term_subst_of_not_free _ _ _ hwv] using hs
  have h2 : Prov Γ (betaAt qVar b' c' i v) := by
    have hs := eqSubstCtx w c c' (betaAt qVar b' (.var w) i v)
      (betaAt_safe (Or.inr hcq)) (betaAt_safe (Or.inr hcq')) hc
      (by simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwb',
                 term_subst_of_not_free _ _ _ hwi, term_subst_of_not_free _ _ _ hwv] using h1)
    simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwb',
           term_subst_of_not_free _ _ _ hwi, term_subst_of_not_free _ _ _ hwv] using hs
  have h3 : Prov Γ (betaAt qVar b' c' i' v) := by
    have hs := eqSubstCtx w i i' (betaAt qVar b' c' (.var w) v)
      (betaAt_safe (Or.inr hiq)) (betaAt_safe (Or.inr hiq')) hi
      (by simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwb',
                 term_subst_of_not_free _ _ _ hwc', term_subst_of_not_free _ _ _ hwv] using h2)
    simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwb',
           term_subst_of_not_free _ _ _ hwc', term_subst_of_not_free _ _ _ hwv] using hs
  have hs := eqSubstCtx w v v' (betaAt qVar b' c' i' (.var w))
    (betaAt_safe (Or.inr hvq)) (betaAt_safe (Or.inr hvq')) hv
    (by simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwb',
               term_subst_of_not_free _ _ _ hwc', term_subst_of_not_free _ _ _ hwi'] using h3)
  simpa [betaAt_subst (Ne.symm hwq), Term.subst, term_subst_of_not_free _ _ _ hwb',
         term_subst_of_not_free _ _ _ hwc', term_subst_of_not_free _ _ _ hwi'] using hs

theorem beta_total {Γ : List Form} (qVar vVar : Nat) (b c i : Term)
    (hqv : qVar ≠ vVar)
    (hqb : qVar ∉ b.vars) (hqc : qVar ∉ c.vars) (hqi : qVar ∉ i.vars)
    (hvb : vVar ∉ b.vars) (hvc : vVar ∉ c.vars) (hvi : vVar ∉ i.vars) :
    Prov Γ (.ex vVar (betaAt qVar b c i (.var vVar))) := by
  let m := Term.succ (.mul (.succ i) c)
  have hqm : qVar ∉ m.vars := by simp [m, Term.vars, hqi, hqc]
  have hvm : vVar ∉ m.vars := by simp [m, Term.vars, hvi, hvc]
  exact ofDerives (beta_exists qVar vVar b (.mul (.succ i) c) hqv hqb hqm hvb hvm)

theorem beta_init {Γ : List Form} (qVar : Nat) (v0 : Term) (hqv : qVar ∉ v0.vars) :
    Prov Γ (betaAt qVar v0 (.succ v0) .zero v0) := by
  let m := Term.succ (.mul (.succ .zero) (.succ v0))
  have hm_eq : Prov Γ (.eq m (.succ (.succ v0))) :=
    congrSucc (eqTrans (succMul .zero (.succ v0))
      (eqTrans (congrAddL (.succ v0) (zeroMul (.succ v0))) (zeroAdd (.succ v0))))
  have hlt : Prov Γ (.lt v0 m) :=
    ltRwR v0 (eqSymm hm_eq) (ltTransCtx (ltSuccSelf v0) (ltSuccSelf (.succ v0)))
  have hq_lt : Prov Γ (.lt .zero (.succ v0)) := zeroLtSucc v0
  have heq : Prov Γ (.eq v0 (.add (.mul .zero m) v0)) :=
    eqSymm (eqTrans (congrAddL v0 (zeroMul m)) (zeroAdd v0))
  have hsub : (Form.eq v0 (.add (.mul (.var qVar) m) v0)).subst qVar .zero =
      .eq v0 (.add (.mul .zero m) v0) := by
    have hqm : qVar ∉ m.vars := by simp [m, Term.vars, hqv]
    simp [Form.subst, Term.subst, term_subst_of_not_free v0 qVar .zero hqv,
          term_subst_of_not_free m qVar .zero hqm]
  exact andI hlt (bExI qVar (.succ v0) .zero _ hqv trivial hq_lt (hsub.symm ▸ heq))

/-! ## 3. Unconditional Gödel-β Array Append (`beta_append_any`) -/

private def closedBetaAppendForm : Form :=
  .all 25 (.all 26 (.all 7 (.all 27
    (.ex 3 (.ex 2
      (.and
        (.bAll 11 (.var 7) (.all 18
          (.imp (betaAt 21 (.var 25) (.var 26) (.var 11) (.var 18))
                (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)))))
        (betaAt 21 (.var 2) (.var 3) (.var 7) (.var 27))))))))

private theorem closedBetaAppend_derives : Derives closedBetaAppendForm := by
  let b := Term.var 25
  let c := Term.var 26
  let len := Term.var 7
  let nv := Term.var 27
  let tL := Term.succ len
  let tOldCap := Term.succ b
  let tA := Term.succ (.add b nv)
  let raw : Form := .imp input report
  have hraw : Derives raw := growingAppend_reports
  let plan : TMLibPA.PAFreeInstantiate.Plan := [(0, tL), (24, tOldCap), (5, tA)]
  have hadm : TMLibPA.PAFreeInstantiate.admits raw plan = true := by decide
  have hinst : Derives (TMLibPA.PAFreeInstantiate.apply raw plan) :=
    TMLibPA.PAFreeInstantiate.instantiate raw plan hadm hraw
  let oldChartS : Form := .bAll 11 len (.bEx 18 tOldCap (betaAt 21 b c (.var 11) (.var 18)))
  let inputS : Form := .and (.and (.and (.eq tL tL) (.le tOldCap tA)) oldChartS) (.lt nv tA)
  let jointlyS : Form :=
    .bAll 11 len (.bEx 18 tA (.and (betaAt 21 b c (.var 11) (.var 18))
                                   (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18))))
  let reportS : Form := .ex 3 (.ex 2 (.and jointlyS (betaAt 21 (.var 2) (.var 3) len nv)))
  have heq_apply : TMLibPA.PAFreeInstantiate.apply raw plan = .imp inputS reportS := by decide
  rw [heq_apply] at hinst
  have hcap : Prov [] (.le tOldCap tA) := succLtSucc (leftLeAdd b nv)
  have hnv : Prov [] (.lt nv tA) := rightLeAdd b nv
  have holdChart : Prov [] oldChartS := by
    refine bAllI 11 len (freshInCtx_nil 11) ?_
    have htot := beta_total (Γ := [.lt (.var 11) len]) 21 18 b c (.var 11) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine exE 18 (freshInCtx_cons (by decide) (freshInCtx_nil 18))
      (not_mem_freeVars_bEx (Or.inl rfl)) htot ?_
    have hle : Prov [betaAt 21 b c (.var 11) (.var 18), .lt (.var 11) len] (.lt (.var 18) tOldCap) :=
      beta_val_le_b 21 (by decide) (by decide) assumeHead
    exact bExI 18 tOldCap (.var 18) (betaAt 21 b c (.var 11) (.var 18)) (by decide)
      (safe_self 18 _) hle (by simpa [form_subst_var_self] using assumeHead)
  have hrep : Prov [] reportS :=
    impE (ofDerives hinst) (andI (andI (andI (eqRefl tL) hcap) holdChart) hnv)
  let target : Form :=
    .ex 3 (.ex 2
      (.and
        (.bAll 11 len (.all 18
          (.imp (betaAt 21 b c (.var 11) (.var 18))
                (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)))))
        (betaAt 21 (.var 2) (.var 3) len nv)))
  have hproj : Prov [] target := by
    refine exE2 3 2 (freshInCtx_nil 3) (freshInCtx_nil 2)
      (not_mem_freeVars_ex_self 3 _)
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 2 _))) hrep ?_
    refine exI_self 3 _ (exI_self 2 _ (andI ?_ (andER assumeHead)))
    refine bAllI 11 len (freshInCtx_cons (by decide) (freshInCtx_nil 11)) ?_
    have h28 : Prov [.lt (.var 11) len, .and jointlyS (betaAt 21 (.var 2) (.var 3) len nv)]
        (.all 28 (.imp (betaAt 21 b c (.var 11) (.var 28))
                       (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 28)))) := by
      refine allI 28 (freshInCtx_cons (by decide) (freshInCtx_cons (by decide) (freshInCtx_nil 28))) ?_
      refine impI ?_
      have hread : Prov [betaAt 21 b c (.var 11) (.var 28), .lt (.var 11) len,
                         .and jointlyS (betaAt 21 (.var 2) (.var 3) len nv)]
          (.bEx 18 tA (.and (betaAt 21 b c (.var 11) (.var 18))
                            (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)))) :=
        bAllE_self 11 len _ (andEL (weakHead (weakHead assumeHead))) (weakHead assumeHead)
      refine bExE 18 tA
        (freshInCtx_cons (by decide) (freshInCtx_cons (by decide) (freshInCtx_cons (by decide) (freshInCtx_nil 18))))
        (by decide) hread ?_
      have heqv : Prov [.lt (.var 18) tA,
          .and (betaAt 21 b c (.var 11) (.var 18)) (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)),
          betaAt 21 b c (.var 11) (.var 28), .lt (.var 11) len,
          .and jointlyS (betaAt 21 (.var 2) (.var 3) len nv)] (.eq (.var 18) (.var 28)) :=
        beta_unique 21 21 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (andEL (weakHead assumeHead)) (weakHead (weakHead assumeHead))
      have hsub : (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)).subst 18 (.var 28) =
          betaAt 21 (.var 2) (.var 3) (.var 11) (.var 28) := by decide
      have hres := eqSubstCtx 18 (.var 18) (.var 28) (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18))
        (safe_self 18 _) (safe_of_check (by decide)) heqv
        (by simpa [form_subst_var_self] using andER (weakHead assumeHead))
      rwa [hsub] at hres
    refine allI 18 (freshInCtx_cons (by decide) (freshInCtx_cons (by decide) (freshInCtx_nil 18))) ?_
    have hinst18 := allE 28 (.var 18)
      (.imp (betaAt 21 b c (.var 11) (.var 28)) (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 28)))
      (safe_of_check (by decide)) h28
    have hsub18 : (Form.imp (betaAt 21 b c (.var 11) (.var 28))
          (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 28))).subst 28 (.var 18) =
        .imp (betaAt 21 b c (.var 11) (.var 18))
          (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)) := by decide
    rwa [hsub18] at hinst18
  exact Derives.gen 25 (Derives.gen 26 (Derives.gen 7 (Derives.gen 27 hproj)))

private theorem inst4 {Γ : List Form} (v1 v2 v3 v4 : Nat) (t1 t2 t3 t4 : Term) (p : Form)
    (hs1 : SafeSubst v1 t1 (.all v2 (.all v3 (.all v4 p))))
    (hs2 : SafeSubst v2 t2 ((Form.all v3 (.all v4 p)).subst v1 t1))
    (hs3 : SafeSubst v3 t3 (((Form.all v4 p).subst v1 t1).subst v2 t2))
    (hs4 : SafeSubst v4 t4 (((p.subst v1 t1).subst v2 t2).subst v3 t3))
    (h12 : v2 ≠ v1) (h13 : v3 ≠ v1) (h14 : v4 ≠ v1)
    (h23 : v3 ≠ v2) (h24 : v4 ≠ v2) (h34 : v4 ≠ v3)
    (h : Prov Γ (.all v1 (.all v2 (.all v3 (.all v4 p))))) :
    Prov Γ ((((p.subst v1 t1).subst v2 t2).subst v3 t3).subst v4 t4) := by
  have a1 := allE v1 t1 _ hs1 h
  simp only [Form.subst, if_neg h12] at a1
  have a2 := allE v2 t2 _ hs2 a1
  simp only [Form.subst, if_neg h13, if_neg h23] at a2
  have a3 := allE v3 t3 _ hs3 a2
  simp only [Form.subst, if_neg h14, if_neg h24, if_neg h34] at a3
  exact allE v4 t4 _ hs4 a3

/-- Unconditional Gödel-β sequence append in any context `Γ`, with arbitrary caller-chosen
    fresh output/loop/quotient binders `(bOut, cOut, iVar, vVar, qVar)`. -/
theorem beta_append_any {Γ : List Form}
    (bOut cOut iVar vVar qVar : Nat) (b c len nextVal : Term)
    (hdist : [bOut, cOut, iVar, vVar, qVar].Nodup)
    (hOutF : ∀ u ∈ [bOut, cOut, iVar, vVar, qVar],
      u ∉ b.vars ∧ u ∉ c.vars ∧ u ∉ len.vars ∧ u ∉ nextVal.vars) :
    Prov Γ (.ex bOut (.ex cOut
      (.and
        (.bAll iVar len (.all vVar
          (.imp (betaAt qVar b c (.var iVar) (.var vVar))
                (betaAt qVar (.var bOut) (.var cOut) (.var iVar) (.var vVar)))))
        (betaAt qVar (.var bOut) (.var cOut) len nextVal)))) := by
  let allV := [bOut, cOut, iVar, vVar, qVar, 30] ++ b.vars ++ c.vars ++ len.vars ++ nextVal.vars
  let w0 := freshVar allV
  let wB := w0; let wC := w0 + 1; let wL := w0 + 2; let wV := w0 + 3
  let wOB := w0 + 4; let wOC := w0 + 5
  have hbw : Below w0 allV := below_freshVar allV
  have h30 : 30 < w0 := hbw 30 (by simp [allV])
  have hlt_b : bOut < w0 := hbw bOut (by simp [allV])
  have hlt_c : cOut < w0 := hbw cOut (by simp [allV])
  have hlt_i : iVar < w0 := hbw iVar (by simp [allV])
  have hlt_v : vVar < w0 := hbw vVar (by simp [allV])
  have hlt_q : qVar < w0 := hbw qVar (by simp [allV])
  have hnot_in_b : ∀ k, w0 + k ∉ b.vars := fun k =>
    below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL hbw)))) (by omega)
  have hnot_in_c : ∀ k, w0 + k ∉ c.vars := fun k =>
    below_not_mem (below_appendR (below_appendL (below_appendL hbw))) (by omega)
  have hnot_in_l : ∀ k, w0 + k ∉ len.vars := fun k =>
    below_not_mem (below_appendR (below_appendL hbw)) (by omega)
  have hnot_in_v : ∀ k, w0 + k ∉ nextVal.vars := fun k =>
    below_not_mem (below_appendR hbw) (by omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨hbc, hbi, hbv, hbq⟩, ⟨hci, hcv, hcq⟩, ⟨hiv, hiq⟩, hvq, _⟩ := hdist
  -- Step 1: instantiate `closedBetaAppend_derives` at `wB, wC, wL, wV` (> 30)
  have hstep1 : Prov [] (.ex 3 (.ex 2
      (.and
        (.bAll 11 (.var wL) (.all 18
          (.imp (betaAt 21 (.var wB) (.var wC) (.var 11) (.var 18))
                (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)))))
        (betaAt 21 (.var 2) (.var 3) (.var wL) (.var wV))))) := by
    let body0 := Form.ex 3 (.ex 2 (.and
      (.bAll 11 (.var 7) (.all 18
        (.imp (betaAt 21 (.var 25) (.var 26) (.var 11) (.var 18))
              (betaAt 21 (.var 2) (.var 3) (.var 11) (.var 18)))))
      (betaAt 21 (.var 2) (.var 3) (.var 7) (.var 27))))
    have hs1 : SafeSubst 25 (.var wB) (.all 26 (.all 7 (.all 27 body0))) :=
      Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        Or.inr ⟨by simp [Term.vars]; omega, ⟨safe_bAll (Or.inr ⟨by simp [Term.vars]; omega,
          Or.inr ⟨by simp [Term.vars]; omega, ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
            betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩),
          betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩⟩⟩⟩
    have hs2 : SafeSubst 26 (.var wC) ((Form.all 7 (.all 27 body0)).subst 25 (.var wB)) := by
      simp only [body0, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst]
      exact Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨Or.inr ⟨by simp [Term.vars]; omega, trivial, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩,
           ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩⟩⟩⟩,
         ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩⟩⟩⟩⟩⟩
    have hs3 : SafeSubst 7 (.var wL) (((Form.all 27 body0).subst 25 (.var wB)).subst 26 (.var wC)) := by
      simp only [body0, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst]
      exact Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        Or.inr ⟨by simp [Term.vars]; omega,
        ⟨Or.inr ⟨by simp [Term.vars]; omega, trivial, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩,
           ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩⟩⟩⟩,
         ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩⟩⟩⟩⟩
    have hs4 : SafeSubst 27 (.var wV) (((body0.subst 25 (.var wB)).subst 26 (.var wC)).subst 7 (.var wL)) := by
      simp only [body0, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst]
      exact Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨Or.inr ⟨by simp [Term.vars]; omega, trivial, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩,
           ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩⟩⟩⟩,
         ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega, trivial, trivial⟩⟩⟩⟩⟩
    have hca : Prov [] (.all 25 (.all 26 (.all 7 (.all 27 body0)))) := closedBetaAppend_derives
    have hi := inst4 25 26 7 27 (.var wB) (.var wC) (.var wL) (.var wV) body0
      hs1 hs2 hs3 hs4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hca
    simpa [body0, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
           show wB ≠ 26 by omega, show wB ≠ 7 by omega, show wC ≠ 7 by omega,
           show wB ≠ 27 by omega, show wC ≠ 27 by omega, show wL ≠ 27 by omega] using hi
  -- Step 2: rename outer existentials `3, 2 → wOB, wOC` (keeping `11, 18, 21` untouched)
  let midBody (tb tc : Term) : Form :=
    .and
      (.bAll 11 (.var wL) (.all 18
        (.imp (betaAt 21 (.var wB) (.var wC) (.var 11) (.var 18))
              (betaAt 21 tb tc (.var 11) (.var 18)))))
      (betaAt 21 tb tc (.var wL) (.var wV))
  have hmid : Derives (.ex wOB (.ex wOC (midBody (.var wOB) (.var wOC)))) := by
    have hfreeM : ∀ z, z ≤ 30 → z ∉ (Form.ex wOB (.ex wOC (midBody (.var wOB) (.var wOC)))).freeVars := by
      intro z hz
      apply not_mem_freeVars_ex (Or.inr ?_)
      apply not_mem_freeVars_ex (Or.inr ?_)
      apply not_mem_freeVars_and
      · apply not_mem_freeVars_bAll
        by_cases h11 : z = 11; · exact Or.inl h11
        refine Or.inr ⟨by simp [Term.vars]; omega, ?_⟩
        apply not_mem_freeVars_all
        by_cases h18 : z = 18; · exact Or.inl h18
        exact Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                           (by simp [Term.vars, h11]) (by simp [Term.vars, h18]))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                           (by simp [Term.vars, h11]) (by simp [Term.vars, h18])))
      · exact betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                              (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE2 3 2 (freshInCtx_nil 3) (freshInCtx_nil 2) (hfreeM 3 (by decide)) (hfreeM 2 (by decide)) hstep1 ?_
    have hsOB : SafeSubst wOB (.var 2) (.ex wOC (midBody (.var wOB) (.var wOC))) :=
      Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_bAll (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
          ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩⟩),
         betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩
    have hsOC : SafeSubst wOC (.var 3) (midBody (.var 2) (.var wOC)) :=
      ⟨safe_bAll (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩⟩),
       betaAt_safe (Or.inr (by simp [Term.vars]))⟩
    refine exI_eq wOB (.var 2) _ (.ex wOC (midBody (.var 2) (.var wOC))) hsOB (by
      simp [midBody, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
            show wOC ≠ wOB by omega, show 11 ≠ wOB by omega, show 18 ≠ wOB by omega,
            show 21 ≠ wOB by omega, show wB ≠ wOB by omega, show wC ≠ wOB by omega,
            show wL ≠ wOB by omega, show wV ≠ wOB by omega]) ?_
    refine exI_eq wOC (.var 3) _ (midBody (.var 2) (.var 3)) hsOC (by
      simp [midBody, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
            show 2 ≠ wOC by omega, show 11 ≠ wOC by omega, show 18 ≠ wOC by omega, show 21 ≠ wOC by omega,
            show wB ≠ wOC by omega, show wC ≠ wOC by omega, show wL ≠ wOC by omega, show wV ≠ wOC by omega])
      assumeHead
  -- Step 3: open `wOB, wOC`, rename binders to caller's `bOut, cOut, iVar, vVar, qVar`
  let targetW : Form :=
    .ex bOut (.ex cOut
      (.and
        (.bAll iVar (.var wL) (.all vVar
          (.imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var vVar))
                (betaAt qVar (.var bOut) (.var cOut) (.var iVar) (.var vVar)))))
        (betaAt qVar (.var bOut) (.var cOut) (.var wL) (.var wV))))
  have hfreeTW : ∀ z, z ∉ [wB, wC, wL, wV] → z ∉ targetW.freeVars := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    have ⟨zB, zC, zL, zV⟩ := hz
    apply not_mem_freeVars_ex; by_cases h1 : z = bOut; · exact Or.inl h1
    apply Or.inr; apply not_mem_freeVars_ex; by_cases h2 : z = cOut; · exact Or.inl h2
    apply Or.inr; apply not_mem_freeVars_and
    · apply not_mem_freeVars_bAll; by_cases h3 : z = iVar; · exact Or.inl h3
      refine Or.inr ⟨by simp [Term.vars, zL], ?_⟩
      apply not_mem_freeVars_all; by_cases h4 : z = vVar; · exact Or.inl h4
      exact Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars, zB]) (by simp [Term.vars, zC])
                         (by simp [Term.vars, h3]) (by simp [Term.vars, h4]))
        (betaAt_not_free (by simp [Term.vars, h1]) (by simp [Term.vars, h2])
                         (by simp [Term.vars, h3]) (by simp [Term.vars, h4])))
    · exact betaAt_not_free (by simp [Term.vars, h1]) (by simp [Term.vars, h2])
                            (by simp [Term.vars, zL]) (by simp [Term.vars, zV])
  have htargetW : Derives targetW := by
    refine exE2 wOB wOC (freshInCtx_nil wOB) (freshInCtx_nil wOC)
      (hfreeTW wOB (by simp; omega)) (hfreeTW wOC (by simp; omega)) hmid ?_
    have hsBO : SafeSubst bOut (.var wOB) (.ex cOut
        (.and (.bAll iVar (.var wL) (.all vVar
          (.imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var vVar))
                (betaAt qVar (.var bOut) (.var cOut) (.var iVar) (.var vVar)))))
          (betaAt qVar (.var bOut) (.var cOut) (.var wL) (.var wV)))) :=
      Or.inr ⟨by simp [Term.vars]; omega,
        ⟨safe_bAll (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
           betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩),
         betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩
    have hsCO : SafeSubst cOut (.var wOC)
        (.and (.bAll iVar (.var wL) (.all vVar
          (.imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var vVar))
                (betaAt qVar (.var wOB) (.var cOut) (.var iVar) (.var vVar)))))
          (betaAt qVar (.var wOB) (.var cOut) (.var wL) (.var wV))) :=
      ⟨safe_bAll (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
         betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩),
       betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩
    let targetBody (tb tc : Term) : Form :=
      .and
        (.bAll iVar (.var wL) (.all vVar
          (.imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var vVar))
                (betaAt qVar tb tc (.var iVar) (.var vVar)))))
        (betaAt qVar tb tc (.var wL) (.var wV))
    refine exI_eq bOut (.var wOB) _ (.ex cOut (targetBody (.var wOB) (.var cOut))) hsBO (by
      simp [targetBody, betaAt_subst (Ne.symm hbq), Form.bAll, Form.ex, Form.and, Form.subst, Term.subst,
            Ne.symm hbc, Ne.symm hbi, Ne.symm hbv,
            show wB ≠ bOut by omega, show wC ≠ bOut by omega, show wL ≠ bOut by omega, show wV ≠ bOut by omega]) ?_
    refine exI_eq cOut (.var wOC) _ (targetBody (.var wOB) (.var wOC)) hsCO (by
      simp [targetBody, betaAt_subst (Ne.symm hcq), Form.bAll, Form.and, Form.subst, Term.subst,
            Ne.symm hci, Ne.symm hcv,
            show wB ≠ cOut by omega, show wC ≠ cOut by omega, show wL ≠ cOut by omega,
            show wV ≠ cOut by omega, show wOB ≠ cOut by omega]) ?_
    have hctxNotLT : ∀ u, u < w0 → u ∉ (midBody (.var wOB) (.var wOC)).freeVars := by
      intro u hu
      apply not_mem_freeVars_and
      · apply not_mem_freeVars_bAll
        by_cases h11 : u = 11; · exact Or.inl h11
        refine Or.inr ⟨by simp [Term.vars]; omega, ?_⟩
        apply not_mem_freeVars_all
        by_cases h18 : u = 18; · exact Or.inl h18
        exact Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                           (by simp [Term.vars, h11]) (by simp [Term.vars, h18]))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                           (by simp [Term.vars, h11]) (by simp [Term.vars, h18])))
      · exact betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                              (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine andI ?_ ?_
    · refine bAllI iVar (.var wL) (freshInCtx_cons (hctxNotLT iVar hlt_i) (freshInCtx_nil iVar)) ?_
      refine allI vVar (freshInCtx_cons (by simp [Form.freeVars, Term.vars, Ne.symm hiv]; omega)
        (freshInCtx_cons (hctxNotLT vVar hlt_v) (freshInCtx_nil vVar))) ?_
      refine impI ?_
      let wI := w0 + 6; let wU := w0 + 7
      have hWU : Prov [midBody (.var wOB) (.var wOC)]
          (.all wI (.imp (.lt (.var wI) (.var wL)) (.all wU
            (.imp (betaAt qVar (.var wB) (.var wC) (.var wI) (.var wU))
                  (betaAt qVar (.var wOB) (.var wOC) (.var wI) (.var wU)))))) := by
        refine allI wI (freshInCtx_cons (by
          apply not_mem_freeVars_and
          · apply not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, ?_⟩)
            apply not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                               (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                               (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          · exact betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                                  (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_nil wI)) ?_
        refine impI ?_
        refine allI wU (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
          (freshInCtx_cons (by
            apply not_mem_freeVars_and
            · apply not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, ?_⟩)
              apply not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
                (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                                 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                                 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            · exact betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                                    (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_nil wU))) ?_
        refine impI ?_
        have h21_in : Prov [betaAt qVar (.var wB) (.var wC) (.var wI) (.var wU),
            .lt (.var wI) (.var wL), midBody (.var wOB) (.var wOC)]
            (betaAt 21 (.var wB) (.var wC) (.var wI) (.var wU)) :=
          beta_rename_q qVar 21
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) assumeHead
        have ha11 := bAllE (Γ := [betaAt qVar (.var wB) (.var wC) (.var wI) (.var wU),
            .lt (.var wI) (.var wL), midBody (.var wOB) (.var wOC)]) 11 (.var wL) (.var wI)
          (.all 18 (.imp (betaAt 21 (.var wB) (.var wC) (.var 11) (.var 18))
                         (betaAt 21 (.var wOB) (.var wOC) (.var 11) (.var 18))))
          (by simp [Term.vars]; omega)
          (Or.inr ⟨by simp [Term.vars]; omega,
            ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
             betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩)
          (andEL (weakHead (weakHead assumeHead))) (weakHead assumeHead)
        have hs11 : (Form.all 18 (.imp (betaAt 21 (.var wB) (.var wC) (.var 11) (.var 18))
              (betaAt 21 (.var wOB) (.var wOC) (.var 11) (.var 18)))).subst 11 (.var wI) =
            .all 18 (.imp (betaAt 21 (.var wB) (.var wC) (.var wI) (.var 18))
                          (betaAt 21 (.var wOB) (.var wOC) (.var wI) (.var 18))) := by
          simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
                show wB ≠ 11 by omega, show wC ≠ 11 by omega, show wOB ≠ 11 by omega, show wOC ≠ 11 by omega]
        rw [hs11] at ha11
        have ha18 := allE 18 (.var wU)
          (.imp (betaAt 21 (.var wB) (.var wC) (.var wI) (.var 18))
                (betaAt 21 (.var wOB) (.var wOC) (.var wI) (.var 18)))
          ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
           betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩ ha11
        have hs18 : (Form.imp (betaAt 21 (.var wB) (.var wC) (.var wI) (.var 18))
              (betaAt 21 (.var wOB) (.var wOC) (.var wI) (.var 18))).subst 18 (.var wU) =
            .imp (betaAt 21 (.var wB) (.var wC) (.var wI) (.var wU))
                 (betaAt 21 (.var wOB) (.var wOC) (.var wI) (.var wU)) := by
          simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
                show wB ≠ 18 by omega, show wC ≠ 18 by omega, show wOB ≠ 18 by omega,
                show wOC ≠ 18 by omega, show wI ≠ 18 by omega]
        rw [hs18] at ha18
        exact beta_rename_q 21 qVar
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (impE ha18 h21_in)
      have hI := allE (Γ := [betaAt qVar (.var wB) (.var wC) (.var iVar) (.var vVar),
          .lt (.var iVar) (.var wL), midBody (.var wOB) (.var wOC)]) wI (.var iVar)
        (.imp (.lt (.var wI) (.var wL)) (.all wU
          (.imp (betaAt qVar (.var wB) (.var wC) (.var wI) (.var wU))
                (betaAt qVar (.var wOB) (.var wOC) (.var wI) (.var wU)))))
        ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨betaAt_safe (Or.inr (by simp [Term.vars, Ne.symm hiq])),
           betaAt_safe (Or.inr (by simp [Term.vars, Ne.symm hiq]))⟩⟩⟩
        (weakHead (weakHead hWU))
      have hsubI : (Form.imp (.lt (.var wI) (.var wL)) (.all wU
          (.imp (betaAt qVar (.var wB) (.var wC) (.var wI) (.var wU))
                (betaAt qVar (.var wOB) (.var wOC) (.var wI) (.var wU))))).subst wI (.var iVar) =
        .imp (.lt (.var iVar) (.var wL)) (.all wU
          (.imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var wU))
                (betaAt qVar (.var wOB) (.var wOC) (.var iVar) (.var wU)))) := by
        simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
              show wL ≠ wI by omega, show wU ≠ wI by omega, show qVar ≠ wI by omega,
              show wB ≠ wI by omega, show wC ≠ wI by omega, show wOB ≠ wI by omega, show wOC ≠ wI by omega]
      rw [hsubI] at hI
      have hU := allE wU (.var vVar)
        (.imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var wU))
              (betaAt qVar (.var wOB) (.var wOC) (.var iVar) (.var wU)))
        ⟨betaAt_safe (Or.inr (by simp [Term.vars, Ne.symm hvq])),
         betaAt_safe (Or.inr (by simp [Term.vars, Ne.symm hvq]))⟩
        (impE hI (weakHead assumeHead))
      have hsubU : (Form.imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var wU))
            (betaAt qVar (.var wOB) (.var wOC) (.var iVar) (.var wU))).subst wU (.var vVar) =
          .imp (betaAt qVar (.var wB) (.var wC) (.var iVar) (.var vVar))
               (betaAt qVar (.var wOB) (.var wOC) (.var iVar) (.var vVar)) := by
        simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
              show qVar ≠ wU by omega, show wB ≠ wU by omega, show wC ≠ wU by omega,
              show wOB ≠ wU by omega, show wOC ≠ wU by omega, show iVar ≠ wU by omega]
      rw [hsubU] at hU
      exact impE hU assumeHead
    · exact beta_rename_q 21 qVar
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (andER assumeHead)
  -- Step 4: instantiate `wB, wC, wL, wV` with `b, c, len, nextVal`
  have hgen : Prov Γ (.all wB (.all wC (.all wL (.all wV targetW)))) :=
    ofDerives (Derives.gen wB (Derives.gen wC (Derives.gen wL (Derives.gen wV htargetW))))
  have ⟨hbOutB, hbOutC, hbOutL, hbOutV⟩ := hOutF bOut (by simp)
  have ⟨hcOutB, hcOutC, hcOutL, hcOutV⟩ := hOutF cOut (by simp)
  have ⟨hiVarB, hiVarC, hiVarL, hiVarV⟩ := hOutF iVar (by simp)
  have ⟨hvVarB, hvVarC, hvVarL, hvVarV⟩ := hOutF vVar (by simp)
  have ⟨hqVarB, hqVarC, hqVarL, hqVarV⟩ := hOutF qVar (by simp)
  have hsB : SafeSubst wB b (.all wC (.all wL (.all wV targetW))) :=
    Or.inr ⟨hnot_in_b 1, Or.inr ⟨hnot_in_b 2, Or.inr ⟨hnot_in_b 3,
      Or.inr ⟨hbOutB, Or.inr ⟨hcOutB, ⟨safe_bAll (Or.inr ⟨hiVarB, Or.inr ⟨hvVarB,
        ⟨betaAt_safe (Or.inr hqVarB), betaAt_safe (Or.inr hqVarB)⟩⟩⟩),
        betaAt_safe (Or.inr hqVarB)⟩⟩⟩⟩⟩⟩
  have hsubB : targetW.subst wB b =
    .ex bOut (.ex cOut (.and
      (.bAll iVar (.var wL) (.all vVar
        (.imp (betaAt qVar b (.var wC) (.var iVar) (.var vVar))
              (betaAt qVar (.var bOut) (.var cOut) (.var iVar) (.var vVar)))))
      (betaAt qVar (.var bOut) (.var cOut) (.var wL) (.var wV)))) := by
    simp [targetW, betaAt_subst (show qVar ≠ wB by omega), Form.bAll, Form.ex, Form.and,
          Form.subst, Term.subst, show bOut ≠ wB by omega, show cOut ≠ wB by omega,
          show iVar ≠ wB by omega, show vVar ≠ wB by omega, show wC ≠ wB by omega,
          show wL ≠ wB by omega, show wV ≠ wB by omega]
  have hsC : SafeSubst wC c ((Form.all wL (.all wV targetW)).subst wB b) := by
    simp only [Form.subst, if_neg (show wL ≠ wB by omega), if_neg (show wV ≠ wB by omega), hsubB]
    exact Or.inr ⟨hnot_in_c 2, Or.inr ⟨hnot_in_c 3,
      Or.inr ⟨hbOutC, Or.inr ⟨hcOutC, ⟨safe_bAll (Or.inr ⟨hiVarC, Or.inr ⟨hvVarC,
        ⟨betaAt_safe (Or.inr hqVarC), betaAt_safe (Or.inr hqVarC)⟩⟩⟩),
        betaAt_safe (Or.inr hqVarC)⟩⟩⟩⟩⟩
  have hsubC : (targetW.subst wB b).subst wC c =
    .ex bOut (.ex cOut (.and
      (.bAll iVar (.var wL) (.all vVar
        (.imp (betaAt qVar b c (.var iVar) (.var vVar))
              (betaAt qVar (.var bOut) (.var cOut) (.var iVar) (.var vVar)))))
      (betaAt qVar (.var bOut) (.var cOut) (.var wL) (.var wV)))) := by
    rw [hsubB]
    simp [betaAt_subst (show qVar ≠ wC by omega), Form.bAll, Form.ex, Form.and,
          Form.subst, Term.subst, show bOut ≠ wC by omega, show cOut ≠ wC by omega,
          show iVar ≠ wC by omega, show vVar ≠ wC by omega, show wL ≠ wC by omega,
          show wV ≠ wC by omega, term_subst_of_not_free b wC c (hnot_in_b 1)]
  have hsL : SafeSubst wL len (((Form.all wV targetW).subst wB b).subst wC c) := by
    simp only [Form.subst, if_neg (show wV ≠ wB by omega), if_neg (show wV ≠ wC by omega), hsubC]
    exact Or.inr ⟨hnot_in_l 3,
      Or.inr ⟨hbOutL, Or.inr ⟨hcOutL, ⟨safe_bAll (Or.inr ⟨hiVarL, Or.inr ⟨hvVarL,
        ⟨betaAt_safe (Or.inr hqVarL), betaAt_safe (Or.inr hqVarL)⟩⟩⟩),
        betaAt_safe (Or.inr hqVarL)⟩⟩⟩⟩
  have hsubL : ((targetW.subst wB b).subst wC c).subst wL len =
    .ex bOut (.ex cOut (.and
      (.bAll iVar len (.all vVar
        (.imp (betaAt qVar b c (.var iVar) (.var vVar))
              (betaAt qVar (.var bOut) (.var cOut) (.var iVar) (.var vVar)))))
      (betaAt qVar (.var bOut) (.var cOut) len (.var wV)))) := by
    rw [hsubC]
    simp [betaAt_subst (show qVar ≠ wL by omega), Form.bAll, Form.ex, Form.and,
          Form.subst, Term.subst, show bOut ≠ wL by omega, show cOut ≠ wL by omega,
          show iVar ≠ wL by omega, show vVar ≠ wL by omega, show wV ≠ wL by omega,
          term_subst_of_not_free b wL len (hnot_in_b 2),
          term_subst_of_not_free c wL len (hnot_in_c 2)]
  have hsV : SafeSubst wV nextVal (((targetW.subst wB b).subst wC c).subst wL len) := by
    rw [hsubL]
    exact Or.inr ⟨hbOutV, Or.inr ⟨hcOutV, ⟨safe_bAll (Or.inr ⟨hiVarV, Or.inr ⟨hvVarV,
      ⟨betaAt_safe (Or.inr hqVarV), betaAt_safe (Or.inr hqVarV)⟩⟩⟩),
      betaAt_safe (Or.inr hqVarV)⟩⟩⟩
  have hfinal := inst4 wB wC wL wV b c len nextVal targetW hsB hsC hsL hsV
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hgen
  rw [hsubL] at hfinal
  simpa [betaAt_subst (show qVar ≠ wV by omega), Form.bAll, Form.ex, Form.and,
         Form.subst, Term.subst, show bOut ≠ wV by omega, show cOut ≠ wV by omega,
         show iVar ≠ wV by omega, show vVar ≠ wV by omega,
         term_subst_of_not_free b wV nextVal (hnot_in_b 3),
         term_subst_of_not_free c wV nextVal (hnot_in_c 3),
         term_subst_of_not_free len wV nextVal (hnot_in_l 3)] using hfinal

/-! ## 4. Shifted Sequence Slicing (`beta_slice_exists`) -/

/-- Extract a shifted sub-sequence `j ↦ seq[offset + j]` of length `len` from `(b, c)` inside PA. -/
theorem beta_slice_exists {Γ : List Form}
    (bOut cOut jVar vVar qVar : Nat) (b c offset len : Term)
    (hdist : [bOut, cOut, jVar, vVar, qVar].Nodup)
    (hOutF : ∀ u ∈ [bOut, cOut, jVar, vVar, qVar],
      u ∉ b.vars ∧ u ∉ c.vars ∧ u ∉ offset.vars ∧ u ∉ len.vars)
    (hCtxF : ∀ u ∈ [bOut, cOut, jVar, vVar, qVar], FreshInCtx u Γ) :
    Prov Γ (.ex bOut (.ex cOut
      (.bAll jVar len (.all vVar
        (.imp (betaAt qVar b c (.add offset (.var jVar)) (.var vVar))
              (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))))))) := by
  let all := [bOut, cOut, jVar, vVar, qVar] ++ b.vars ++ c.vars ++ offset.vars ++ len.vars ++ Γ.flatMap Form.freeVars
  let kVar := freshVar all
  have hbk : Below kVar all := below_freshVar all
  have hkbOut : bOut < kVar := hbk bOut (by simp [all])
  have hkcOut : cOut < kVar := hbk cOut (by simp [all])
  have hkjVar : jVar < kVar := hbk jVar (by simp [all])
  have hkvVar : vVar < kVar := hbk vVar (by simp [all])
  have hkqVar : qVar < kVar := hbk qVar (by simp [all])
  have hbb : Below kVar b.vars := below_appendR (below_appendL (below_appendL (below_appendL (below_appendL hbk))))
  have hbc_v : Below kVar c.vars := below_appendR (below_appendL (below_appendL (below_appendL hbk)))
  have hbo : Below kVar offset.vars := below_appendR (below_appendL (below_appendL hbk))
  have hbl : Below kVar len.vars := below_appendR (below_appendL hbk)
  have hbΓ : Below kVar (Γ.flatMap Form.freeVars) := below_appendR hbk
  have hk_Γ : FreshInCtx kVar Γ := below_freshInCtx hbΓ (Nat.le_refl _)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨hbc, hbi, hbv, hbq⟩, ⟨hci, hcv, hcq⟩, ⟨hiv, hiq⟩, hvq, _⟩ := hdist
  have ⟨hbB, hbC, hbO, hbL⟩ := hOutF bOut (by simp)
  have ⟨hcB, hcC, hcO, hcL⟩ := hOutF cOut (by simp)
  have ⟨hjB, hjC, hjO, hjL⟩ := hOutF jVar (by simp)
  have ⟨hvB, hvC, hvO, hvL⟩ := hOutF vVar (by simp)
  have ⟨hqB, hqC, hqO, hqL⟩ := hOutF qVar (by simp)
  let body (tb tc t : Term) : Form :=
    .bAll jVar t (.all vVar
      (.imp (betaAt qVar b c (.add offset (.var jVar)) (.var vVar))
            (betaAt qVar tb tc (.var jVar) (.var vVar))))
  let P (t : Term) : Form := .ex bOut (.ex cOut (body (.var bOut) (.var cOut) t))
  have hPsub : ∀ t : Term, (P (.var kVar)).subst kVar t = P t := by
    intro t
    simp [P, body, betaAt_subst (show qVar ≠ kVar by omega), Form.bAll, Form.ex, Form.subst, Term.subst,
          show bOut ≠ kVar by omega, show cOut ≠ kVar by omega,
          show jVar ≠ kVar by omega, show vVar ≠ kVar by omega,
          term_subst_of_not_free b kVar t (below_not_mem hbb (Nat.le_refl _)),
          term_subst_of_not_free c kVar t (below_not_mem hbc_v (Nat.le_refl _)),
          term_subst_of_not_free offset kVar t (below_not_mem hbo (Nat.le_refl _))]
  have hsLen : SafeSubst kVar len (P (.var kVar)) :=
    Or.inr ⟨hbL, Or.inr ⟨hcL, safe_bAll (Or.inr ⟨hjL, Or.inr ⟨hvL,
      ⟨betaAt_safe (Or.inr hqL), betaAt_safe (Or.inr hqL)⟩⟩⟩)⟩⟩
  have hres := indOnTerm kVar len (P (.var kVar)) hk_Γ hsLen ?_ ?_
  · rwa [hPsub len] at hres
  · -- Base `k = 0`: `(0, 0)` vacuously satisfies `∀ j < 0, ...`
    rw [hPsub .zero]
    refine exI_eq bOut .zero _ (.ex cOut (body .zero (.var cOut) .zero))
      (Or.inr ⟨by simp [Term.vars], safe_bAll (Or.inr ⟨by simp [Term.vars],
        Or.inr ⟨by simp [Term.vars], ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩⟩)⟩)
      (by simp [body, betaAt_subst (Ne.symm hbq), Form.bAll, Form.ex, Form.subst, Term.subst,
                Ne.symm hbc, Ne.symm hbi, Ne.symm hbv,
                term_subst_of_not_free b bOut .zero hbB, term_subst_of_not_free c bOut .zero hbC,
                term_subst_of_not_free offset bOut .zero hbO]) ?_
    refine exI_eq cOut .zero _ (body .zero .zero .zero)
      (safe_bAll (Or.inr ⟨by simp [Term.vars],
        Or.inr ⟨by simp [Term.vars], ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩⟩))
      (by simp [body, betaAt_subst (Ne.symm hcq), Form.bAll, Form.subst, Term.subst,
                Ne.symm hci, Ne.symm hcv,
                term_subst_of_not_free b cOut .zero hcB, term_subst_of_not_free c cOut .zero hcC,
                term_subst_of_not_free offset cOut .zero hcO]) ?_
    exact bAllI jVar .zero (hCtxF jVar (by simp)) (botE (negE (ltZeroCtx (.var jVar)) assumeHead))
  · -- Step `k → S k`
    rw [hPsub (.succ (.var kVar))]
    let bNew := kVar + 1; let cNew := kVar + 2; let wVal := kVar + 3
    have hzP : ∀ z t, kVar < z → (∀ u ∈ t.vars, u ≤ kVar) → z ∉ (P t).freeVars := by
      intro z t hzk ht
      have hzt : z ∉ t.vars := fun hm => by have := ht _ hm; omega
      have hzo : z ∉ offset.vars := below_not_mem hbo (by omega)
      apply not_mem_freeVars_ex (Or.inr ?_)
      apply not_mem_freeVars_ex (Or.inr ?_)
      apply not_mem_freeVars_bAll (Or.inr ⟨hzt, ?_⟩)
      apply not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (below_not_mem hbb (by omega)) (below_not_mem hbc_v (by omega))
          (by simp [Term.vars, hzo, show z ≠ jVar by omega])
          (by simp [Term.vars, show z ≠ vVar by omega]))
        (betaAt_not_free (by simp [Term.vars, show z ≠ bOut by omega])
          (by simp [Term.vars, show z ≠ cOut by omega])
          (by simp [Term.vars, show z ≠ jVar by omega])
          (by simp [Term.vars, show z ≠ vVar by omega]))))
    have hzBody : ∀ z, kVar < z → z ∉ (body (.var bOut) (.var cOut) (.var kVar)).freeVars := by
      intro z hzk
      have hzo : z ∉ offset.vars := below_not_mem hbo (by omega)
      apply not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, ?_⟩)
      apply not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (below_not_mem hbb (by omega)) (below_not_mem hbc_v (by omega))
          (by simp [Term.vars, hzo, show z ≠ jVar by omega])
          (by simp [Term.vars, show z ≠ vVar by omega]))
        (betaAt_not_free (by simp [Term.vars, show z ≠ bOut by omega])
          (by simp [Term.vars, show z ≠ cOut by omega])
          (by simp [Term.vars, show z ≠ jVar by omega])
          (by simp [Term.vars, show z ≠ vVar by omega]))))
    refine exE2 bOut cOut
      (freshInCtx_cons (not_mem_freeVars_ex_self bOut _) (hCtxF bOut (by simp)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self cOut _))) (hCtxF cOut (by simp)))
      (not_mem_freeVars_ex_self bOut _)
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self cOut _))) assumeHead ?_
    let ihB := body (.var bOut) (.var cOut) (.var kVar)
    have hwVal_o : wVal ∉ offset.vars := below_not_mem hbo (by omega)
    have htotW : Prov (ihB :: P (.var kVar) :: Γ)
        (.ex wVal (betaAt qVar b c (.add offset (.var kVar)) (.var wVal))) :=
      beta_total qVar wVal b c (.add offset (.var kVar)) (by omega)
        hqB hqC (by simp [Term.vars, hqO, show qVar ≠ kVar by omega])
        (below_not_mem hbb (by omega)) (below_not_mem hbc_v (by omega))
        (by simp [Term.vars, hwVal_o, show wVal ≠ kVar by omega])
    refine exE wVal
      (freshInCtx_cons (hzBody wVal (by omega))
        (freshInCtx_cons (hzP wVal (.var kVar) (by omega) (by simp [Term.vars]))
          (below_freshInCtx hbΓ (by omega))))
      (hzP wVal (.succ (.var kVar)) (by omega) (by simp [Term.vars])) htotW ?_
    have hdistN : [bNew, cNew, jVar, vVar, qVar].Nodup := by
      simp [bNew, cNew, hiv, hiq, hvq,
            show bNew ≠ jVar by omega, show bNew ≠ vVar by omega, show bNew ≠ qVar by omega,
            show cNew ≠ jVar by omega, show cNew ≠ vVar by omega, show cNew ≠ qVar by omega]
    have happ := beta_append_any
      (Γ := betaAt qVar b c (.add offset (.var kVar)) (.var wVal) :: ihB :: P (.var kVar) :: Γ)
      bNew cNew jVar vVar qVar (.var bOut) (.var cOut) (.var kVar) (.var wVal) hdistN (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu1
        · exact ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega,
                 by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩
        · rcases List.mem_cons.mp hu1 with rfl | hu2
          · exact ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega,
                   by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩
          · rcases List.mem_cons.mp hu2 with rfl | hu3
            · exact ⟨by simp [Term.vars, Ne.symm hbi], by simp [Term.vars, Ne.symm hci],
                     by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩
            · rcases List.mem_cons.mp hu3 with rfl | hu4
              · exact ⟨by simp [Term.vars, Ne.symm hbv], by simp [Term.vars, Ne.symm hcv],
                       by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩
              · have heq := List.mem_singleton.mp hu4; subst heq
                exact ⟨by simp [Term.vars, Ne.symm hbq], by simp [Term.vars, Ne.symm hcq],
                       by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
    have hfreshBC : ∀ z, kVar < z → z ≠ wVal →
        FreshInCtx z (betaAt qVar b c (.add offset (.var kVar)) (.var wVal) :: ihB :: P (.var kVar) :: Γ) := by
      intro z hzk hzw
      have hzo : z ∉ offset.vars := below_not_mem hbo (by omega)
      refine freshInCtx_cons (betaAt_not_free (below_not_mem hbb (by omega)) (below_not_mem hbc_v (by omega))
        (by simp [Term.vars, hzo, show z ≠ kVar by omega])
        (by simp [Term.vars, hzw])) ?_
      exact freshInCtx_cons (hzBody z hzk)
        (freshInCtx_cons (hzP z (.var kVar) hzk (by simp [Term.vars]))
          (below_freshInCtx hbΓ (by omega)))
    refine exE2 bNew cNew
      (hfreshBC bNew (by omega) (by omega)) (hfreshBC cNew (by omega) (by omega))
      (hzP bNew (.succ (.var kVar)) (by omega) (by simp [Term.vars]))
      (hzP cNew (.succ (.var kVar)) (by omega) (by simp [Term.vars])) happ ?_
    refine exI_eq bOut (.var bNew) _ (.ex cOut (body (.var bNew) (.var cOut) (.succ (.var kVar))))
      (Or.inr ⟨by simp [Term.vars]; omega, safe_bAll (Or.inr ⟨by simp [Term.vars]; omega,
        Or.inr ⟨by simp [Term.vars]; omega,
          ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
           betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩)⟩)
      (by simp [body, betaAt_subst (Ne.symm hbq), Form.bAll, Form.ex, Form.subst, Term.subst,
                Ne.symm hbc, Ne.symm hbi, Ne.symm hbv, show kVar ≠ bOut by omega,
                term_subst_of_not_free b bOut (.var bNew) hbB,
                term_subst_of_not_free c bOut (.var bNew) hbC,
                term_subst_of_not_free offset bOut (.var bNew) hbO]) ?_
    refine exI_eq cOut (.var cNew) _ (body (.var bNew) (.var cNew) (.succ (.var kVar)))
      (safe_bAll (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)),
         betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩))
      (by simp [body, betaAt_subst (Ne.symm hcq), Form.bAll, Form.subst, Term.subst,
                Ne.symm hci, Ne.symm hcv, show kVar ≠ cOut by omega, show bNew ≠ cOut by omega,
                term_subst_of_not_free b cOut (.var cNew) hcB,
                term_subst_of_not_free c cOut (.var cNew) hcC,
                term_subst_of_not_free offset cOut (.var cNew) hcO]) ?_
    let appBody : Form :=
      .and
        (.bAll jVar (.var kVar) (.all vVar
          (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar)))))
        (betaAt qVar (.var bNew) (.var cNew) (.var kVar) (.var wVal))
    have hj_ctx : FreshInCtx jVar (appBody :: betaAt qVar b c (.add offset (.var kVar)) (.var wVal) :: ihB :: P (.var kVar) :: Γ) := by
      refine freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_bAll (Or.inl rfl))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
      refine freshInCtx_cons (betaAt_not_free hjB hjC
        (by simp [Term.vars, hjO, show jVar ≠ kVar by omega]) (by simp [Term.vars]; omega)) ?_
      refine freshInCtx_cons (not_mem_freeVars_bAll (Or.inl rfl)) ?_
      exact freshInCtx_cons
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_bAll (Or.inl rfl))))))
        (hCtxF jVar (by simp))
    refine bAllI jVar (.succ (.var kVar)) hj_ctx ?_
    have hv_ctx : FreshInCtx vVar (.lt (.var jVar) (.succ (.var kVar)) :: appBody :: betaAt qVar b c (.add offset (.var kVar)) (.var wVal) :: ihB :: P (.var kVar) :: Γ) := by
      refine freshInCtx_cons (by simp [Form.freeVars, Term.vars, Ne.symm hiv]; omega) ?_
      refine freshInCtx_cons (not_mem_freeVars_and
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inl rfl)⟩))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
      refine freshInCtx_cons (betaAt_not_free hvB hvC
        (by simp [Term.vars, hvO, show vVar ≠ kVar by omega]) (by simp [Term.vars]; omega)) ?_
      refine freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inl rfl)⟩)) ?_
      exact freshInCtx_cons
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
          (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inl rfl)⟩))))))
        (hCtxF vVar (by simp))
    refine allI vVar hv_ctx ?_
    refine impI ?_
    refine ltSuccE (weakHead assumeHead) ?_ ?_
    · let Δ1 := Form.lt (.var jVar) (.var kVar) ::
          betaAt qVar b c (.add offset (.var jVar)) (.var vVar) ::
          .lt (.var jVar) (.succ (.var kVar)) :: appBody ::
          betaAt qVar b c (.add offset (.var kVar)) (.var wVal) :: ihB :: P (.var kVar) :: Γ
      have hih : Prov Δ1 ihB := assume (Γ := Δ1) (p := ihB) (by simp [Δ1])
      have hjlt : Prov Δ1 (.lt (.var jVar) (.var kVar)) := assume (Γ := Δ1) (by simp [Δ1])
      have hsrc : Prov Δ1 (betaAt qVar b c (.add offset (.var jVar)) (.var vVar)) :=
        assume (Γ := Δ1) (by simp [Δ1])
      have happL : Prov Δ1 (.bAll jVar (.var kVar) (.all vVar
          (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar))))) :=
        andEL (assume (Γ := Δ1) (p := appBody) (by simp [Δ1]))
      have hOld : Prov Δ1 (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar)) :=
        impE (allE_self vVar
          (.imp (betaAt qVar b c (.add offset (.var jVar)) (.var vVar))
                (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar)))
          (bAllE_self jVar (.var kVar)
            (.all vVar (.imp (betaAt qVar b c (.add offset (.var jVar)) (.var vVar))
                             (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))))
            hih hjlt)) hsrc
      exact impE (allE_self vVar
          (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar)))
          (bAllE_self jVar (.var kVar)
            (.all vVar (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                             (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar))))
            happL hjlt)) hOld
    · let Δ2 := Form.eq (.var jVar) (.var kVar) ::
          betaAt qVar b c (.add offset (.var jVar)) (.var vVar) ::
          .lt (.var jVar) (.succ (.var kVar)) :: appBody ::
          betaAt qVar b c (.add offset (.var kVar)) (.var wVal) :: ihB :: P (.var kVar) :: Γ
      have hjk : Prov Δ2 (.eq (.var jVar) (.var kVar)) := assume (Γ := Δ2) (by simp [Δ2])
      have hAtJ : Prov Δ2 (betaAt qVar b c (.add offset (.var jVar)) (.var vVar)) := assume (Γ := Δ2) (by simp [Δ2])
      have hAtK : Prov Δ2 (betaAt qVar b c (.add offset (.var kVar)) (.var vVar)) :=
        beta_congr qVar hqB hqC (by simp [Term.vars, hqO, Ne.symm hiq]) (by simp [Term.vars, Ne.symm hvq])
          hqB hqC (by simp [Term.vars, hqO, show qVar ≠ kVar by omega]) (by simp [Term.vars, Ne.symm hvq])
          (eqRefl b) (eqRefl c) (congrAddR offset hjk) (eqRefl (.var vVar)) hAtJ
      have hW : Prov Δ2 (betaAt qVar b c (.add offset (.var kVar)) (.var wVal)) := assume (Γ := Δ2) (by simp [Δ2])
      have hvEqW : Prov Δ2 (.eq (.var wVal) (.var vVar)) :=
        beta_unique qVar qVar hqB hqC (by simp [Term.vars, hqO, show qVar ≠ kVar by omega])
          (by simp [Term.vars]; omega)
          hqB hqC (by simp [Term.vars, hqO, show qVar ≠ kVar by omega]) (by simp [Term.vars, Ne.symm hvq])
          hW hAtK
      have hNew : Prov Δ2 (betaAt qVar (.var bNew) (.var cNew) (.var kVar) (.var wVal)) :=
        andER (assume (Γ := Δ2) (p := appBody) (by simp [Δ2]))
      exact beta_congr qVar
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars, Ne.symm hiq]) (by simp [Term.vars, Ne.symm hvq])
        (eqRefl (.var bNew)) (eqRefl (.var cNew)) (eqSymm hjk) hvEqW hNew

/-- Strict monotonicity of addition on the right: `a < b → c + a < c + b`. -/
theorem addLtAddL {Γ : List Form} (c : Term) {a b : Term} (h : Prov Γ (.lt a b)) :
    Prov Γ (.lt (.add c a) (.add c b)) :=
  ltOfSuccLe (leRwL (.add c b) (addSucc c a) (addLeAddL c (succLeOfLt h)))

/-- Existence of a 1-element β-sequence with `β(b, c, 0) = val`. -/
theorem beta_singleton {Γ : List Form} (bOut cOut qVar : Nat) (val : Term)
    (hDist : [bOut, cOut, qVar].Nodup)
    (hValF : ∀ u ∈ [bOut, cOut, qVar], u ∉ val.vars) :
    Prov Γ (.ex bOut (.ex cOut (betaAt qVar (.var bOut) (.var cOut) .zero val))) := by
  let allV : List Nat := [bOut, cOut, qVar] ++ val.vars ++ Γ.flatMap Form.freeVars
  let w0 : Nat := freshVar allV
  have hbw : Below w0 allV := below_freshVar allV
  have hlt_b : bOut < w0 := hbw bOut (by simp [allV])
  have hlt_c : cOut < w0 := hbw cOut (by simp [allV])
  have hlt_q : qVar < w0 := hbw qVar (by simp [allV])
  let iVar := w0
  let vVar := w0 + 1
  have hbc : bOut ≠ cOut := by simp at hDist; exact hDist.1.1
  have hbq : bOut ≠ qVar := by simp at hDist; exact hDist.1.2
  have hcq : cOut ≠ qVar := by simp at hDist; exact hDist.2
  have hValNot : ∀ k, w0 + k ∉ val.vars := fun k =>
    below_not_mem (below_appendR (below_appendL hbw)) (by omega)
  let wB := w0 + 2
  let wC := w0 + 3
  have hDistW : [wB, wC, iVar, vVar, qVar].Nodup := by
    simp [List.nodup_cons]; omega
  have hOutFW : ∀ u ∈ [wB, wC, iVar, vVar, qVar],
      u ∉ Term.zero.vars ∧ u ∉ Term.zero.vars ∧ u ∉ Term.zero.vars ∧ u ∉ val.vars := by
    intro u hu
    simp [Term.vars]
    rcases (by simpa using hu : u = wB ∨ u = wC ∨ u = iVar ∨ u = vVar ∨ u = qVar) with
      rfl | rfl | rfl | rfl | rfl
    · exact hValNot 2
    · exact hValNot 3
    · exact hValNot 0
    · exact hValNot 1
    · exact hValF u (by simp)
  have hApp := beta_append_any (Γ := Γ) wB wC iVar vVar qVar .zero .zero .zero val hDistW hOutFW
  have hCtxW : ∀ k, FreshInCtx (w0 + k) Γ := fun k =>
    below_freshInCtx (below_appendR hbw) (by omega)
  have hF_wB : FreshInCtx wB Γ := hCtxW 2
  have hF_wC : FreshInCtx wC Γ := hCtxW 3
  have htarget_wB : wB ∉ (Form.ex bOut (.ex cOut (betaAt qVar (.var bOut) (.var cOut) .zero val))).freeVars :=
    not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]) (hValNot 2)))))
  have htarget_wC : wC ∉ (Form.ex bOut (.ex cOut (betaAt qVar (.var bOut) (.var cOut) .zero val))).freeVars :=
    not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]) (hValNot 3)))))
  refine exE2 wB wC hF_wB hF_wC htarget_wB htarget_wC hApp ?_
  refine exI bOut (.var wB) (.ex cOut (betaAt qVar (.var bOut) (.var cOut) .zero val))
    (Or.inr ⟨by simp [Term.vars]; omega, betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩) ?_
  rw [show (Form.ex cOut (betaAt qVar (.var bOut) (.var cOut) .zero val)).subst bOut (.var wB) =
      .ex cOut (betaAt qVar (.var wB) (.var cOut) .zero val) by
    simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
          Ne.symm hbc, Ne.symm hbq, term_subst_of_not_free val bOut (.var wB) (hValF bOut (by simp))]]
  refine exI cOut (.var wC) (betaAt qVar (.var wB) (.var cOut) .zero val)
    (betaAt_safe (Or.inr (by simp [Term.vars]; omega))) ?_
  rw [show (betaAt qVar (.var wB) (.var cOut) .zero val).subst cOut (.var wC) =
      betaAt qVar (.var wB) (.var wC) .zero val by
    simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
          show wB ≠ cOut by omega, Ne.symm hcq,
          term_subst_of_not_free val cOut (.var wC) (hValF cOut (by simp))]]
  exact andER assumeHead

/-- Concatenate two β-sequences `(b1, c1)` of length `L1` and `(b2, c2)` of length `L2`
    into a single β-sequence `(bOut, cOut)` of length `L1 + L2`. -/
theorem beta_concat {Γ : List Form}
    (bOut cOut jVar vVar qVar : Nat) (b1 c1 L1 b2 c2 L2 : Term)
    (hDist : [bOut, cOut, jVar, vVar, qVar].Nodup)
    (hTermF : ∀ u ∈ [bOut, cOut, jVar, vVar, qVar],
      u ∉ b1.vars ∧ u ∉ c1.vars ∧ u ∉ L1.vars ∧ u ∉ b2.vars ∧ u ∉ c2.vars ∧ u ∉ L2.vars)
    (hCtxF : ∀ u ∈ [bOut, cOut, jVar, vVar, qVar], FreshInCtx u Γ) :
    Prov Γ (.ex bOut (.ex cOut
      (.and
        (.bAll jVar L1 (.all vVar
          (.imp (betaAt qVar b1 c1 (.var jVar) (.var vVar))
                (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar)))))
        (.bAll jVar L2 (.all vVar
          (.imp (betaAt qVar b2 c2 (.var jVar) (.var vVar))
                (betaAt qVar (.var bOut) (.var cOut) (.add L1 (.var jVar)) (.var vVar)))))))) := by
  let allV : List Nat := [bOut, cOut, jVar, vVar, qVar] ++
    b1.vars ++ c1.vars ++ L1.vars ++ b2.vars ++ c2.vars ++ L2.vars ++ Γ.flatMap Form.freeVars
  let w0 : Nat := freshVar allV
  have hbw : Below w0 allV := below_freshVar allV
  have hlt_b : bOut < w0 := hbw bOut (by simp [allV])
  have hlt_c : cOut < w0 := hbw cOut (by simp [allV])
  have hlt_j : jVar < w0 := hbw jVar (by simp [allV])
  have hlt_v : vVar < w0 := hbw vVar (by simp [allV])
  have hlt_q : qVar < w0 := hbw qVar (by simp [allV])
  have hbc : bOut ≠ cOut := by simp at hDist; exact hDist.1.1
  have hbj : bOut ≠ jVar := by simp at hDist; exact hDist.1.2.1
  have hbv : bOut ≠ vVar := by simp at hDist; exact hDist.1.2.2.1
  have hbq : bOut ≠ qVar := by simp at hDist; exact hDist.1.2.2.2
  have hcj : cOut ≠ jVar := by simp at hDist; exact hDist.2.1.1
  have hcv : cOut ≠ vVar := by simp at hDist; exact hDist.2.1.2.1
  have hcq : cOut ≠ qVar := by simp at hDist; exact hDist.2.1.2.2
  have hjv : jVar ≠ vVar := by simp at hDist; exact hDist.2.2.1.1
  have hjq : jVar ≠ qVar := by simp at hDist; exact hDist.2.2.1.2
  have hvq : vVar ≠ qVar := by simp at hDist; exact hDist.2.2.2
  have hNotB1 : ∀ k, w0 + k ∉ b1.vars := fun k =>
    below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL (below_appendL (below_appendL (below_appendL hbw))))))) (by omega)
  have hNotC1 : ∀ k, w0 + k ∉ c1.vars := fun k =>
    below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL (below_appendL (below_appendL hbw)))))) (by omega)
  have hNotL1 : ∀ k, w0 + k ∉ L1.vars := fun k =>
    below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL (below_appendL hbw))))) (by omega)
  have hNotB2 : ∀ k, w0 + k ∉ b2.vars := fun k =>
    below_not_mem (below_appendR (below_appendL (below_appendL (below_appendL hbw)))) (by omega)
  have hNotC2 : ∀ k, w0 + k ∉ c2.vars := fun k =>
    below_not_mem (below_appendR (below_appendL (below_appendL hbw))) (by omega)
  have hCtxW : ∀ k, FreshInCtx (w0 + k) Γ := fun k =>
    below_freshInCtx (below_appendR hbw) (by omega)
  have ⟨hbB1, hbC1, hbL1, hbB2, hbC2, _⟩ := hTermF bOut (by simp)
  have ⟨hcB1, hcC1, hcL1, hcB2, hcC2, _⟩ := hTermF cOut (by simp)
  have ⟨hjB1, hjC1, hjL1, hjB2, hjC2, _⟩ := hTermF jVar (by simp)
  have ⟨hvB1, hvC1, hvL1, hvB2, hvC2, _⟩ := hTermF vVar (by simp)
  have ⟨hqB1, hqC1, hqL1, hqB2, hqC2, _⟩ := hTermF qVar (by simp)
  let kVar := w0
  let wVal := w0 + 1
  let bNew := w0 + 2
  let cNew := w0 + 3
  let part1 (b c : Term) : Form :=
    .bAll jVar L1 (.all vVar
      (.imp (betaAt qVar b1 c1 (.var jVar) (.var vVar))
            (betaAt qVar b c (.var jVar) (.var vVar))))
  let part2 (b c k : Term) : Form :=
    .bAll jVar k (.all vVar
      (.imp (betaAt qVar b2 c2 (.var jVar) (.var vVar))
            (betaAt qVar b c (.add L1 (.var jVar)) (.var vVar))))
  let P (k : Term) : Form :=
    .ex bOut (.ex cOut (.and (part1 (.var bOut) (.var cOut)) (part2 (.var bOut) (.var cOut) k)))
  have hsafeP : ∀ t : Term, (∀ u ∈ [bOut, cOut, jVar, vVar, qVar], u ∉ t.vars) →
      SafeSubst kVar t (P (.var kVar)) := by
    intro t ht
    refine Or.inr ⟨ht bOut (by simp), Or.inr ⟨ht cOut (by simp), ?_⟩⟩
    refine ⟨Or.inr ⟨ht jVar (by simp), ⟨trivial, Or.inr ⟨ht vVar (by simp),
      ⟨betaAt_safe (Or.inr (ht qVar (by simp))), betaAt_safe (Or.inr (ht qVar (by simp)))⟩⟩⟩⟩,
      Or.inr ⟨ht jVar (by simp), ⟨trivial, Or.inr ⟨ht vVar (by simp),
      ⟨betaAt_safe (Or.inr (ht qVar (by simp))), betaAt_safe (Or.inr (ht qVar (by simp)))⟩⟩⟩⟩⟩
  have hsubstP : ∀ t : Term, (P (.var kVar)).subst kVar t = P t := by
    intro t
    have hkB1 := hNotB1 0; have hkC1 := hNotC1 0; have hkL1 := hNotL1 0
    have hkB2 := hNotB2 0; have hkC2 := hNotC2 0
    simp [P, part1, part2, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and,
          Form.subst, Term.subst, show bOut ≠ kVar by omega, show cOut ≠ kVar by omega,
          show jVar ≠ kVar by omega, show vVar ≠ kVar by omega, show qVar ≠ kVar by omega,
          term_subst_of_not_free b1 kVar t hkB1, term_subst_of_not_free c1 kVar t hkC1,
          term_subst_of_not_free L1 kVar t hkL1, term_subst_of_not_free b2 kVar t hkB2,
          term_subst_of_not_free c2 kVar t hkC2]
  have hP := indOnTerm kVar L2 (P (.var kVar)) (hCtxW 0)
    (hsafeP L2 (fun u hu => (hTermF u hu).2.2.2.2.2))
    ?_ ?_
  · rw [hsubstP L2] at hP; exact hP
  · -- Base case: k = 0, witness bOut = b1, cOut = c1
    rw [hsubstP .zero]
    refine exI bOut b1 (.ex cOut (.and (part1 (.var bOut) (.var cOut)) (part2 (.var bOut) (.var cOut) .zero)))
      (Or.inr ⟨hcB1,
        ⟨Or.inr ⟨hjB1, ⟨trivial, Or.inr ⟨hvB1, ⟨betaAt_safe (Or.inr hqB1), betaAt_safe (Or.inr hqB1)⟩⟩⟩⟩,
         Or.inr ⟨hjB1, ⟨trivial, Or.inr ⟨hvB1, ⟨betaAt_safe (Or.inr hqB1), betaAt_safe (Or.inr hqB1)⟩⟩⟩⟩⟩⟩) ?_
    rw [show (Form.ex cOut (.and (part1 (.var bOut) (.var cOut)) (part2 (.var bOut) (.var cOut) .zero))).subst bOut b1 =
        .ex cOut (.and (part1 b1 (.var cOut)) (part2 b1 (.var cOut) .zero)) by
      simp [part1, part2, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, Ne.symm hbc, Ne.symm hbj, Ne.symm hbv, Ne.symm hbq,
            term_subst_of_not_free b1 bOut b1 hbB1, term_subst_of_not_free c1 bOut b1 hbC1,
            term_subst_of_not_free L1 bOut b1 hbL1, term_subst_of_not_free b2 bOut b1 hbB2,
            term_subst_of_not_free c2 bOut b1 hbC2]]
    refine exI cOut c1 (.and (part1 b1 (.var cOut)) (part2 b1 (.var cOut) .zero))
      ⟨Or.inr ⟨hjC1, ⟨trivial, Or.inr ⟨hvC1, ⟨betaAt_safe (Or.inr hqC1), betaAt_safe (Or.inr hqC1)⟩⟩⟩⟩,
       Or.inr ⟨hjC1, ⟨trivial, Or.inr ⟨hvC1, ⟨betaAt_safe (Or.inr hqC1), betaAt_safe (Or.inr hqC1)⟩⟩⟩⟩⟩ ?_
    rw [show (Form.and (part1 b1 (.var cOut)) (part2 b1 (.var cOut) .zero)).subst cOut c1 =
        .and (part1 b1 c1) (part2 b1 c1 .zero) by
      simp [part1, part2, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, Ne.symm hcj, Ne.symm hcv, Ne.symm hcq,
            term_subst_of_not_free b1 cOut c1 hcB1, term_subst_of_not_free c1 cOut c1 hcC1,
            term_subst_of_not_free L1 cOut c1 hcL1, term_subst_of_not_free b2 cOut c1 hcB2,
            term_subst_of_not_free c2 cOut c1 hcC2]]
    refine andI ?_ ?_
    · refine bAllI jVar L1 (hCtxF jVar (by simp)) ?_
      refine allI vVar (freshInCtx_cons (by simp [Form.freeVars, Term.vars, Ne.symm hjv, hvL1])
        (hCtxF vVar (by simp))) ?_
      exact impI assumeHead
    · refine bAllI jVar .zero (hCtxF jVar (by simp)) ?_
      exact botE (negE (ltZeroCtx (.var jVar)) assumeHead)
  · -- Step case: P(kVar) → P(S kVar)
    rw [hsubstP (.succ (.var kVar))]
    let ihBody := Form.and (part1 (.var bOut) (.var cOut)) (part2 (.var bOut) (.var cOut) (.var kVar))
    have hPnotB : bOut ∉ (P (.succ (.var kVar))).freeVars := not_mem_freeVars_ex (Or.inl rfl)
    have hPnotC : cOut ∉ (P (.succ (.var kVar))).freeVars :=
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl rfl)))
    refine exE2 bOut cOut
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inl rfl)) (hCtxF bOut (by simp)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl rfl)))) (hCtxF cOut (by simp)))
      hPnotB hPnotC assumeHead ?_
    have hValEx := beta_total (Γ := ihBody :: P (.var kVar) :: Γ) qVar wVal b2 c2 (.var kVar)
      (by omega) hqB2 hqC2 (by simp [Term.vars]; omega)
      (hNotB2 1) (hNotC2 1) (by simp [Term.vars]; omega)
    have hFreshWVal : FreshInCtx wVal (ihBody :: P (.var kVar) :: Γ) := by
      have h1 : wVal ∉ ihBody.freeVars :=
        not_mem_freeVars_and
          (not_mem_freeVars_bAll (Or.inr ⟨hNotL1 1, not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp
              (betaAt_not_free (hNotB1 1) (hNotC1 1) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
          (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp
              (betaAt_not_free (hNotB2 1) (hNotC2 1) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars, wVal, hNotL1 1]; omega) (by simp [Term.vars]; omega))))⟩))
      have h2 : wVal ∉ (P (.var kVar)).freeVars :=
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr h1)))
      exact freshInCtx_cons h1 (freshInCtx_cons h2 (hCtxW 1))
    have hPnotWVal : wVal ∉ (P (.succ (.var kVar))).freeVars :=
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_bAll (Or.inr ⟨hNotL1 1, not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp
            (betaAt_not_free (hNotB1 1) (hNotC1 1) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
              (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp
            (betaAt_not_free (hNotB2 1) (hNotC2 1) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
              (by simp [Term.vars, wVal, hNotL1 1]; omega) (by simp [Term.vars]; omega))))⟩))))))
    refine exE wVal hFreshWVal hPnotWVal hValEx ?_
    have hApp := beta_append_any
      (Γ := betaAt qVar b2 c2 (.var kVar) (.var wVal) :: ihBody :: P (.var kVar) :: Γ)
      bNew cNew jVar vVar qVar (.var bOut) (.var cOut) (.add L1 (.var kVar)) (.var wVal)
      (by simp [List.nodup_cons, hjv, hjq, hvq]; refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩)
      (by
        intro u hu
        rcases (by simpa using hu : u = bNew ∨ u = cNew ∨ u = jVar ∨ u = vVar ∨ u = qVar) with
          hu' | hu' | hu' | hu' | hu'
        · subst hu'; exact ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars, bNew, hNotL1 2]; omega, by simp [Term.vars]; omega⟩
        · subst hu'; exact ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars, cNew, hNotL1 3]; omega, by simp [Term.vars]; omega⟩
        · subst hu'; exact ⟨by simp [Term.vars, Ne.symm hbj], by simp [Term.vars, Ne.symm hcj], by simp [Term.vars, hjL1]; omega, by simp [Term.vars]; omega⟩
        · subst hu'; exact ⟨by simp [Term.vars, Ne.symm hbv], by simp [Term.vars, Ne.symm hcv], by simp [Term.vars, hvL1]; omega, by simp [Term.vars]; omega⟩
        · subst hu'; exact ⟨by simp [Term.vars, Ne.symm hbq], by simp [Term.vars, Ne.symm hcq], by simp [Term.vars, hqL1]; omega, by simp [Term.vars]; omega⟩)
    let appBody : Form :=
      .and
        (.bAll jVar (.add L1 (.var kVar)) (.all vVar
          (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar)))))
        (betaAt qVar (.var bNew) (.var cNew) (.add L1 (.var kVar)) (.var wVal))
    have hFreshNew : ∀ k, k = 2 ∨ k = 3 →
        FreshInCtx (w0 + k) (betaAt qVar b2 c2 (.var kVar) (.var wVal) :: ihBody :: P (.var kVar) :: Γ) ∧
        (w0 + k) ∉ (P (.succ (.var kVar))).freeVars := by
      intro k hk
      have hihF : (w0 + k) ∉ ihBody.freeVars :=
        not_mem_freeVars_and
          (not_mem_freeVars_bAll (Or.inr ⟨hNotL1 k, not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp
              (betaAt_not_free (hNotB1 k) (hNotC1 k) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
          (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp
              (betaAt_not_free (hNotB2 k) (hNotC2 k) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars, hNotL1 k]; omega) (by simp [Term.vars]; omega))))⟩))
      refine ⟨freshInCtx_cons
        (betaAt_not_free (hNotB2 k) (hNotC2 k) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons hihF (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hihF)))) (hCtxW k))),
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_bAll (Or.inr ⟨hNotL1 k, not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp
              (betaAt_not_free (hNotB1 k) (hNotC1 k) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
          (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp
              (betaAt_not_free (hNotB2 k) (hNotC2 k) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars, hNotL1 k]; omega) (by simp [Term.vars]; omega))))⟩))))))⟩
    refine exE2 bNew cNew
      (hFreshNew 2 (Or.inl rfl)).1 (hFreshNew 3 (Or.inr rfl)).1
      (hFreshNew 2 (Or.inl rfl)).2 (hFreshNew 3 (Or.inr rfl)).2 hApp ?_
    refine exI bOut (.var bNew)
      (.ex cOut (.and (part1 (.var bOut) (.var cOut)) (part2 (.var bOut) (.var cOut) (.succ (.var kVar)))))
      (Or.inr ⟨by simp [Term.vars]; omega,
        ⟨Or.inr ⟨by simp [Term.vars]; omega, ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)), betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩⟩,
         Or.inr ⟨by simp [Term.vars]; omega, ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega,
          ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)), betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩⟩⟩⟩) ?_
    rw [show (Form.ex cOut (.and (part1 (.var bOut) (.var cOut)) (part2 (.var bOut) (.var cOut) (.succ (.var kVar))))).subst bOut (.var bNew) =
        .ex cOut (.and (part1 (.var bNew) (.var cOut)) (part2 (.var bNew) (.var cOut) (.succ (.var kVar)))) by
      simp [part1, part2, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, Ne.symm hbc, Ne.symm hbj, Ne.symm hbv, Ne.symm hbq,
            show kVar ≠ bOut by omega,
            term_subst_of_not_free b1 bOut (.var bNew) hbB1, term_subst_of_not_free c1 bOut (.var bNew) hbC1,
            term_subst_of_not_free L1 bOut (.var bNew) hbL1, term_subst_of_not_free b2 bOut (.var bNew) hbB2,
            term_subst_of_not_free c2 bOut (.var bNew) hbC2]]
    refine exI cOut (.var cNew)
      (.and (part1 (.var bNew) (.var cOut)) (part2 (.var bNew) (.var cOut) (.succ (.var kVar))))
      ⟨Or.inr ⟨by simp [Term.vars]; omega, ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)), betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩⟩,
       Or.inr ⟨by simp [Term.vars]; omega, ⟨trivial, Or.inr ⟨by simp [Term.vars]; omega,
        ⟨betaAt_safe (Or.inr (by simp [Term.vars]; omega)), betaAt_safe (Or.inr (by simp [Term.vars]; omega))⟩⟩⟩⟩⟩ ?_
    rw [show (Form.and (part1 (.var bNew) (.var cOut)) (part2 (.var bNew) (.var cOut) (.succ (.var kVar)))).subst cOut (.var cNew) =
        .and (part1 (.var bNew) (.var cNew)) (part2 (.var bNew) (.var cNew) (.succ (.var kVar))) by
      simp [part1, part2, betaAt, boundedSlot, Form.bAll, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, Ne.symm hcj, Ne.symm hcv, Ne.symm hcq,
            show kVar ≠ cOut by omega, show bNew ≠ cOut by omega,
            term_subst_of_not_free b1 cOut (.var cNew) hcB1, term_subst_of_not_free c1 cOut (.var cNew) hcC1,
            term_subst_of_not_free L1 cOut (.var cNew) hcL1, term_subst_of_not_free b2 cOut (.var cNew) hcB2,
            term_subst_of_not_free c2 cOut (.var cNew) hcC2]]
    let ctxStep := appBody :: betaAt qVar b2 c2 (.var kVar) (.var wVal) :: ihBody :: P (.var kVar) :: Γ
    have hj_ctx : FreshInCtx jVar ctxStep := by
      refine freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_bAll (Or.inl rfl))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars, hjL1]; omega) (by simp [Term.vars]; omega))) ?_
      refine freshInCtx_cons (betaAt_not_free hjB2 hjC2 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) ?_
      refine freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_bAll (Or.inl rfl)) (not_mem_freeVars_bAll (Or.inl rfl))) ?_
      exact freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (not_mem_freeVars_bAll (Or.inl rfl)) (not_mem_freeVars_bAll (Or.inl rfl)))))))
        (hCtxF jVar (by simp))
    have hv_ctx_base : FreshInCtx vVar ctxStep := by
      refine freshInCtx_cons (not_mem_freeVars_and
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars, hvL1]; omega, not_mem_freeVars_all (Or.inl rfl)⟩))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars, hvL1]; omega) (by simp [Term.vars]; omega))) ?_
      refine freshInCtx_cons (betaAt_not_free hvB2 hvC2 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) ?_
      refine freshInCtx_cons (not_mem_freeVars_and
        (not_mem_freeVars_bAll (Or.inr ⟨hvL1, not_mem_freeVars_all (Or.inl rfl)⟩))
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inl rfl)⟩))) ?_
      exact freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and
          (not_mem_freeVars_bAll (Or.inr ⟨hvL1, not_mem_freeVars_all (Or.inl rfl)⟩))
          (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inl rfl)⟩)))))))
        (hCtxF vVar (by simp))
    refine andI ?_ ?_
    · -- part1 (bNew, cNew): j < L1 → j < L1 + kVar
      refine bAllI jVar L1 hj_ctx ?_
      refine allI vVar (freshInCtx_cons (by simp [Form.freeVars, Term.vars, Ne.symm hjv, hvL1]) hv_ctx_base) ?_
      refine impI ?_
      let Δ := betaAt qVar b1 c1 (.var jVar) (.var vVar) :: .lt (.var jVar) L1 :: ctxStep
      have hjlt1 : Prov Δ (.lt (.var jVar) L1) := assume (Γ := Δ) (by simp [Δ])
      have hsrc1 : Prov Δ (betaAt qVar b1 c1 (.var jVar) (.var vVar)) := assume (Γ := Δ) (by simp [Δ])
      have hp1 : Prov Δ (part1 (.var bOut) (.var cOut)) := andEL (assume (Γ := Δ) (p := ihBody) (by simp [Δ, ctxStep]))
      have hOld : Prov Δ (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar)) :=
        impE (allE_self vVar
          (.imp (betaAt qVar b1 c1 (.var jVar) (.var vVar))
                (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar)))
          (bAllE_self jVar L1
            (.all vVar (.imp (betaAt qVar b1 c1 (.var jVar) (.var vVar))
                             (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))))
            hp1 hjlt1)) hsrc1
      have hjltLk : Prov Δ (.lt (.var jVar) (.add L1 (.var kVar))) :=
        ltLeTransCtx hjlt1 (leftLeAdd L1 (.var kVar))
      have happL : Prov Δ (.bAll jVar (.add L1 (.var kVar)) (.all vVar
          (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar))))) :=
        andEL (assume (Γ := Δ) (p := appBody) (by simp [Δ, ctxStep]))
      exact impE (allE_self vVar
          (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar)))
          (bAllE_self jVar (.add L1 (.var kVar))
            (.all vVar (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                             (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar))))
            happL hjltLk)) hOld
    · -- part2 (bNew, cNew, S kVar): split j < kVar vs j = kVar
      refine bAllI jVar (.succ (.var kVar)) hj_ctx ?_
      refine allI vVar (freshInCtx_cons (by simp [Form.freeVars, Term.vars, Ne.symm hjv]; omega) hv_ctx_base) ?_
      refine impI ?_
      refine ltSuccE (weakHead assumeHead) ?_ ?_
      · let Δ1 := Form.lt (.var jVar) (.var kVar) ::
            betaAt qVar b2 c2 (.var jVar) (.var vVar) ::
            .lt (.var jVar) (.succ (.var kVar)) :: ctxStep
        have hjltk : Prov Δ1 (.lt (.var jVar) (.var kVar)) := assume (Γ := Δ1) (by simp [Δ1])
        have hsrc2 : Prov Δ1 (betaAt qVar b2 c2 (.var jVar) (.var vVar)) := assume (Γ := Δ1) (by simp [Δ1])
        have hp2 : Prov Δ1 (part2 (.var bOut) (.var cOut) (.var kVar)) :=
          andER (assume (Γ := Δ1) (p := ihBody) (by simp [Δ1, ctxStep]))
        have hOld : Prov Δ1 (betaAt qVar (.var bOut) (.var cOut) (.add L1 (.var jVar)) (.var vVar)) :=
          impE (allE_self vVar
            (.imp (betaAt qVar b2 c2 (.var jVar) (.var vVar))
                  (betaAt qVar (.var bOut) (.var cOut) (.add L1 (.var jVar)) (.var vVar)))
            (bAllE_self jVar (.var kVar)
              (.all vVar (.imp (betaAt qVar b2 c2 (.var jVar) (.var vVar))
                               (betaAt qVar (.var bOut) (.var cOut) (.add L1 (.var jVar)) (.var vVar))))
              hp2 hjltk)) hsrc2
        have hL1j_lt : Prov Δ1 (.lt (.add L1 (.var jVar)) (.add L1 (.var kVar))) :=
          addLtAddL L1 hjltk
        have happL : Prov Δ1 (.bAll jVar (.add L1 (.var kVar)) (.all vVar
            (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                  (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar))))) :=
          andEL (assume (Γ := Δ1) (p := appBody) (by simp [Δ1, ctxStep]))
        have hAppInst := bAllE jVar (.add L1 (.var kVar)) (.add L1 (.var jVar))
          (.all vVar (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
                           (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar))))
          (by simp [Term.vars, hjL1]; omega)
          (Or.inr ⟨by simp [Term.vars, hvL1, Ne.symm hjv],
            ⟨betaAt_safe (Or.inr (by simp [Term.vars, hqL1, Ne.symm hjq])),
             betaAt_safe (Or.inr (by simp [Term.vars, hqL1, Ne.symm hjq]))⟩⟩)
          happL hL1j_lt
        rw [show (Form.all vVar (.imp (betaAt qVar (.var bOut) (.var cOut) (.var jVar) (.var vVar))
              (betaAt qVar (.var bNew) (.var cNew) (.var jVar) (.var vVar)))).subst jVar (.add L1 (.var jVar)) =
            .all vVar (.imp (betaAt qVar (.var bOut) (.var cOut) (.add L1 (.var jVar)) (.var vVar))
                            (betaAt qVar (.var bNew) (.var cNew) (.add L1 (.var jVar)) (.var vVar))) by
          simp [betaAt, boundedSlot, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
                Ne.symm hjv, Ne.symm hjq, hbj, hcj, show bNew ≠ jVar by omega, show cNew ≠ jVar by omega]] at hAppInst
        exact impE (allE_self vVar
          (.imp (betaAt qVar (.var bOut) (.var cOut) (.add L1 (.var jVar)) (.var vVar))
                (betaAt qVar (.var bNew) (.var cNew) (.add L1 (.var jVar)) (.var vVar))) hAppInst) hOld
      · let Δ2 := Form.eq (.var jVar) (.var kVar) ::
            betaAt qVar b2 c2 (.var jVar) (.var vVar) ::
            .lt (.var jVar) (.succ (.var kVar)) :: ctxStep
        have hjk : Prov Δ2 (.eq (.var jVar) (.var kVar)) := assume (Γ := Δ2) (by simp [Δ2])
        have hAtJ : Prov Δ2 (betaAt qVar b2 c2 (.var jVar) (.var vVar)) := assume (Γ := Δ2) (by simp [Δ2])
        have hAtK : Prov Δ2 (betaAt qVar b2 c2 (.var kVar) (.var vVar)) :=
          beta_congr qVar hqB2 hqC2 (by simp [Term.vars, Ne.symm hjq]) (by simp [Term.vars, Ne.symm hvq])
            hqB2 hqC2 (by simp [Term.vars]; omega) (by simp [Term.vars, Ne.symm hvq])
            (eqRefl b2) (eqRefl c2) hjk (eqRefl (.var vVar)) hAtJ
        have hW : Prov Δ2 (betaAt qVar b2 c2 (.var kVar) (.var wVal)) :=
          assume (Γ := Δ2) (by simp [Δ2, ctxStep])
        have hweqv : Prov Δ2 (.eq (.var wVal) (.var vVar)) :=
          beta_unique qVar qVar hqB2 hqC2 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            hqB2 hqC2 (by simp [Term.vars]; omega) (by simp [Term.vars, Ne.symm hvq]) hW hAtK
        have hNew : Prov Δ2 (betaAt qVar (.var bNew) (.var cNew) (.add L1 (.var kVar)) (.var wVal)) :=
          andER (assume (Γ := Δ2) (p := appBody) (by simp [Δ2, ctxStep]))
        exact beta_congr qVar
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars, hqL1]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars, hqL1, Ne.symm hjq]) (by simp [Term.vars, Ne.symm hvq])
          (eqRefl (.var bNew)) (eqRefl (.var cNew)) (congrAddR L1 (eqSymm hjk)) hweqv hNew

#print axioms pair_inj
#print axioms pair_mono
#print axioms cons_inj
#print axioms beta_unique
#print axioms beta_congr
#print axioms beta_init
#print axioms beta_append_any
#print axioms beta_slice_exists
#print axioms beta_singleton
#print axioms beta_concat

end PAKit.Code
