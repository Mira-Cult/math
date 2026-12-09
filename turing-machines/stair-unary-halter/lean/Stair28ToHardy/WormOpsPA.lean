import PAKit.Horn
import Stair28ToHardy.GuardStepPA

/-!
# Shared Word & Battle Operations in `BeeperPA.Spec.PA` via `PAKit.Horn`

Defines the shared `List Nat` ("word" / "worm") predicates and proves their complete
algebraic laws inside `PAKit.ND.Prov`, using `PAKit.Horn`:
- Section 1: Variable-band helpers (`0..699` user, `700..799` closed-lemma binders,
  `800..898` Horn local `ex` binders `hv0..hv8`, `899` `hornV`, `900..905` Horn ledger).
- Section 2: `IsWord`, `App`, `RevAcc`/`Rev`, `RepZero`, `SumSize`.
- Section 3: `Plan`, `TruncStreamCycle`, `CandStep`.
-/
namespace Stair28ToHardy.WormOpsPA

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
set_option autoImplicit false

/-! ## 1. Variable-Band, Tuple, and Horn Proof Helpers -/

macro "hv0" : term => `((800 : Nat))
macro "hv1" : term => `((801 : Nat))
macro "hv2" : term => `((802 : Nat))
macro "hv3" : term => `((803 : Nat))
macro "hv4" : term => `((804 : Nat))
macro "hv5" : term => `((805 : Nat))
macro "hv6" : term => `((806 : Nat))
macro "hv7" : term => `((807 : Nat))
macro "hv8" : term => `((808 : Nat))

abbrev tup2 (a b : Term) : Term := pairT a b
abbrev tup3 (a b c : Term) : Term := pairT a (pairT b c)
abbrev tup4 (a b c d : Term) : Term := pairT a (pairT b (pairT c d))
abbrev tup5 (a b c d e : Term) : Term := pairT a (pairT b (pairT c (pairT d e)))

theorem termBelow_tup2 {N : Nat} {a b : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (tup2 a b) :=
  termBelow_pairT ha hb

theorem termBelow_tup3 {N : Nat} {a b c : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c) : TermBelow N (tup3 a b c) :=
  termBelow_pairT ha (termBelow_pairT hb hc)

theorem termBelow_tup4 {N : Nat} {a b c d : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c) (hd : TermBelow N d) :
    TermBelow N (tup4 a b c d) :=
  termBelow_pairT ha (termBelow_tup3 hb hc hd)

theorem termBelow_tup5 {N : Nat} {a b c d e : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (hc : TermBelow N c)
    (hd : TermBelow N d) (he : TermBelow N e) : TermBelow N (tup5 a b c d e) :=
  termBelow_pairT ha (termBelow_tup4 hb hc hd he)

theorem termBelow_push7 {N : Nat} (d : Nat) {t : Term} (ht : TermBelow N t) :
    TermBelow N (push7 d t) :=
  termBelow_add (termBelow_num N d) (termBelow_mul (termBelow_num N 7) ht)

theorem termBelow_push7T {N : Nat} {d t : Term}
    (hd : TermBelow N d) (ht : TermBelow N t) : TermBelow N (push7T d t) :=
  termBelow_add hd (termBelow_mul (termBelow_num N 7) ht)

theorem termOutside_pairT {lo hi : Nat} {a b : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) : TermOutside lo hi (pairT a b) := by
  intro x hx; rcases (pairT_vars a b x).mp hx with h | h; exact ha x h; exact hb x h

theorem termOutside_consT {lo hi : Nat} {a b : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) : TermOutside lo hi (consT a b) :=
  termOutside_pairT (termOutside_succ ha) (termOutside_succ hb)

theorem termOutside_tup2 {lo hi : Nat} {a b : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) : TermOutside lo hi (tup2 a b) :=
  termOutside_pairT ha hb

theorem termOutside_tup3 {lo hi : Nat} {a b c : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) (hc : TermOutside lo hi c) :
    TermOutside lo hi (tup3 a b c) :=
  termOutside_pairT ha (termOutside_pairT hb hc)

theorem termOutside_tup4 {lo hi : Nat} {a b c d : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b)
    (hc : TermOutside lo hi c) (hd : TermOutside lo hi d) : TermOutside lo hi (tup4 a b c d) :=
  termOutside_pairT ha (termOutside_tup3 hb hc hd)

theorem termOutside_tup5 {lo hi : Nat} {a b c d e : Term}
    (ha : TermOutside lo hi a) (hb : TermOutside lo hi b)
    (hc : TermOutside lo hi c) (hd : TermOutside lo hi d) (he : TermOutside lo hi e) :
    TermOutside lo hi (tup5 a b c d e) :=
  termOutside_pairT ha (termOutside_tup4 hb hc hd he)

theorem termOutside_not_mem {lo hi x : Nat} {t : Term}
    (ht : TermOutside lo hi t) (h1 : lo ≤ x) (h2 : x < hi) : x ∉ t.vars := fun hm => by
  rcases ht x hm with h | h <;> omega

theorem tup2_congr {Γ : List Form} {a a' b b' : Term}
    (ha : Prov Γ (.eq a a')) (hb : Prov Γ (.eq b b')) :
    Prov Γ (.eq (tup2 a b) (tup2 a' b')) :=
  pair_congr ha hb

theorem tup3_congr {Γ : List Form} {a a' b b' c c' : Term}
    (ha : Prov Γ (.eq a a')) (hb : Prov Γ (.eq b b')) (hc : Prov Γ (.eq c c')) :
    Prov Γ (.eq (tup3 a b c) (tup3 a' b' c')) :=
  pair_congr ha (pair_congr hb hc)

theorem tup4_congr {Γ : List Form} {a a' b b' c c' d d' : Term}
    (ha : Prov Γ (.eq a a')) (hb : Prov Γ (.eq b b'))
    (hc : Prov Γ (.eq c c')) (hd : Prov Γ (.eq d d')) :
    Prov Γ (.eq (tup4 a b c d) (tup4 a' b' c' d')) :=
  pair_congr ha (tup3_congr hb hc hd)

theorem tup5_congr {Γ : List Form} {a a' b b' c c' d d' e e' : Term}
    (ha : Prov Γ (.eq a a')) (hb : Prov Γ (.eq b b'))
    (hc : Prov Γ (.eq c c')) (hd : Prov Γ (.eq d d')) (he : Prov Γ (.eq e e')) :
    Prov Γ (.eq (tup5 a b c d e) (tup5 a' b' c' d' e')) :=
  pair_congr ha (tup4_congr hb hc hd he)

theorem tup3_inj {Γ : List Form} {a a' b b' c c' : Term}
    (h : Prov Γ (.eq (tup3 a b c) (tup3 a' b' c'))) :
    Prov Γ (.and (.eq a a') (.and (.eq b b') (.eq c c'))) :=
  andI (andEL (pair_inj h)) (pair_inj (andER (pair_inj h)))

theorem tup4_inj {Γ : List Form} {a a' b b' c c' d d' : Term}
    (h : Prov Γ (.eq (tup4 a b c d) (tup4 a' b' c' d'))) :
    Prov Γ (.and (.eq a a') (.and (.eq b b') (.and (.eq c c') (.eq d d')))) :=
  andI (andEL (pair_inj h)) (tup3_inj (andER (pair_inj h)))

theorem tup5_inj {Γ : List Form} {a a' b b' c c' d d' e e' : Term}
    (h : Prov Γ (.eq (tup5 a b c d e) (tup5 a' b' c' d' e'))) :
    Prov Γ (.and (.eq a a') (.and (.eq b b') (.and (.eq c c') (.and (.eq d d') (.eq e e'))))) :=
  andI (andEL (pair_inj h)) (tup4_inj (andER (pair_inj h)))

theorem exE4 {Γ : List Form} (w x y z : Nat) {p q : Form}
    (hwΓ : FreshInCtx w Γ) (hxΓ : FreshInCtx x Γ) (hyΓ : FreshInCtx y Γ) (hzΓ : FreshInCtx z Γ)
    (hwq : w ∉ q.freeVars) (hxq : x ∉ q.freeVars) (hyq : y ∉ q.freeVars) (hzq : z ∉ q.freeVars)
    (hex : Prov Γ (.ex w (.ex x (.ex y (.ex z p)))))
    (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE w hwΓ hwq hex
    (exE3 x y z
      (freshInCtx_cons (not_mem_freeVars_ex_self x _) hxΓ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self y _))) hyΓ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self z _))))) hzΓ)
      hxq hyq hzq assumeHead
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

theorem exE5 {Γ : List Form} (v w x y z : Nat) {p q : Form}
    (hvΓ : FreshInCtx v Γ) (hwΓ : FreshInCtx w Γ) (hxΓ : FreshInCtx x Γ)
    (hyΓ : FreshInCtx y Γ) (hzΓ : FreshInCtx z Γ)
    (hvq : v ∉ q.freeVars) (hwq : w ∉ q.freeVars) (hxq : x ∉ q.freeVars)
    (hyq : y ∉ q.freeVars) (hzq : z ∉ q.freeVars)
    (hex : Prov Γ (.ex v (.ex w (.ex x (.ex y (.ex z p))))))
    (hbody : Prov (p :: Γ) q) : Prov Γ q :=
  exE v hvΓ hvq hex
    (exE4 w x y z
      (freshInCtx_cons (not_mem_freeVars_ex_self w _) hwΓ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x _))) hxΓ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self y _))))) hyΓ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self z _))))))) hzΓ)
      hwq hxq hyq hzq assumeHead
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

/-- Generalized Horn congruence working for ANY `t1, t2` avoiding only ledger binders `900..905`
    (in particular `hv0..hv8 = 800..808` and all user/lemma terms `< 900`), with zero context freshness. -/
theorem hornDerivable_congr_any {Γ : List Form} {body : HornBody} (hv : body.Valid [])
    {t1 t2 : Term} (ht1 : TermOutside 900 906 t1) (ht2 : TermOutside 900 906 t2)
    (heq : Prov Γ (.eq t1 t2)) (hd : Prov Γ (hornDerivable body t1)) :
    Prov Γ (hornDerivable body t2) := by
  have hClosed : Prov [] (.imp (.eq t1 t2) (.imp (hornDerivable body t1) (hornDerivable body t2))) := by
    refine impI (impI ?_)
    have hF : ∀ u, 900 ≤ u → u < 906 →
        FreshInCtx u [hornDerivable body t1, .eq t1 t2] ∧
        u ∉ (hornDerivable body t2).freeVars := fun u h1 h2 =>
      ⟨freshInCtx_cons (hornDerivable_not_free hv (termOutside_not_mem ht1 h1 h2))
        (freshInCtx_cons (by simp [Form.freeVars, termOutside_not_mem ht1 h1 h2, termOutside_not_mem ht2 h1 h2])
          (freshInCtx_nil _)),
       hornDerivable_not_free hv (termOutside_not_mem ht2 h1 h2)⟩
    refine exE3 hornB hornC hornLen
      (hF hornB (by omega) (by omega)).1 (hF hornC (by omega) (by omega)).1 (hF hornLen (by omega) (by omega)).1
      (hF hornB (by omega) (by omega)).2 (hF hornC (by omega) (by omega)).2 (hF hornLen (by omega) (by omega)).2
      assumeHead ?_
    refine exI_self hornB _ (exI_self hornC _ (exI_self hornLen _ ?_))
    refine andI (andEL assumeHead) ?_
    exact beta_congr hornQ
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (termOutside_not_mem ht1 (by omega) (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (termOutside_not_mem ht2 (by omega) (by omega))
      (eqRefl (.var hornB)) (eqRefl (.var hornC)) (eqRefl (.var hornLen))
      (weakHead (weakHead assumeHead)) (andER assumeHead)
  exact impE (impE (ofDerives hClosed) heq) hd

/-- Convenience `exI` when all bound vars of `p` lie in `[800, 906)` and witness `t` is `< 800`. -/
theorem exI_below {Γ : List Form} (x : Nat) (t : Term) (p : Form)
    (hp : AllBoundIn 800 906 p) (ht : TermBelow 800 t)
    (h : Prov Γ (p.subst x t)) : Prov Γ (.ex x p) :=
  exI x t p (safe_of_boundIn_below hp ht) h

/-- Convenience `allE` when all bound vars of `p` lie in `[lo, hi)` and witness `t` is `< lo`. -/
theorem allE_below {Γ : List Form} {lo hi : Nat} (x : Nat) (t : Term) (p : Form)
    (hp : AllBoundIn lo hi p) (ht : TermBelow lo t)
    (h : Prov Γ (.all x p)) : Prov Γ (p.subst x t) :=
  allE x t p (safe_of_boundIn_below hp ht) h

/-- Peel `∀ x, p` to a fresh high variable `y ≥ 906` whenever all bound vars of `p` lie in `[lo, 906)`. -/
theorem allE_ge906 {Γ : List Form} {lo : Nat} (x y : Nat) (p : Form)
    (hp : AllBoundIn lo 906 p) (hy : 906 ≤ y) (h : Prov Γ (.all x p)) :
    Prov Γ (p.subst x (.var y)) :=
  allE x (.var y) p (safe_of_boundIn_outside hp (termOutside_var_ge hy)) h

/-- Rename an existential binder `x` to `u` when `p` has `AllBoundIn lo hi` and `x, u < lo` (or `x, u` outside `[lo, hi)`). -/
theorem ex_rename_to {Γ : List Form} {lo hi : Nat} (x u : Nat) {p : Form}
    (hp : AllBoundIn lo hi p) (hxOut : x < lo ∨ hi ≤ x)
    (hxu : x ≠ u) (huFree : u ∉ p.freeVars) (huOut : u < lo ∨ hi ≤ u)
    (hex : Prov Γ (.ex x p)) : Prov Γ (.ex u (p.subst x (.var u))) := by
  have huBound : u ∉ boundVars p := fun hm => by
    have ⟨h1, h2⟩ := hp u hm; rcases huOut with h | h <;> omega
  have hSafe : SafeSubst u (.var x) (p.subst x (.var u)) :=
    safe_of_not_bound fun y hy hm => by
      rw [boundVars_subst] at hy
      simp only [Term.vars, List.mem_singleton] at hm
      subst hm
      have ⟨h1, h2⟩ := hp y hy
      rcases hxOut with h | h <;> omega
  have hClosed : Prov [] (.imp (.ex x p) (.ex u (p.subst x (.var u)))) := by
    refine impI (exE x (freshInCtx_cons (not_mem_freeVars_ex_self x _) (freshInCtx_nil x)) ?_ assumeHead ?_)
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_subst (Or.inr rfl) (by simp [Term.vars, hxu])))
    · refine exI u (.var x) (p.subst x (.var u)) hSafe ?_
      rw [form_subst_comp_not_mem p x u (.var x) huFree huBound, form_subst_self]
      exact assumeHead
  exact impE (ofDerives hClosed) hex

/-- Helper for proving `HornBody.Valid bound (.pure f)` when `f` is quantifier-free (`boundVars f = []`). -/
theorem valid_pure_qf {bound : List Nat} {f : Form}
    (hb : boundVars f = []) (hf : ∀ x ∈ f.freeVars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure f) :=
  ⟨(fun _ h => by rw [hb] at h; exact nomatch h), hf⟩

theorem valid_req {bound : List Nat} {t : Term}
    (ht : ∀ x ∈ t.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.req t) := ht

theorem not_mem_freeVars_eq_pair {x : Nat} {a b : Term}
    (ha : x ∉ a.vars) (hb : x ∉ b.vars) : x ∉ (Form.eq a b).freeVars := by
  simp [Form.freeVars, ha, hb]

theorem not_mem_tup3_vars {x : Nat} {a b c : Term}
    (ha : x ∉ a.vars) (hb : x ∉ b.vars) (hc : x ∉ c.vars) : x ∉ (tup3 a b c).vars :=
  not_mem_pairT_vars ha (not_mem_pairT_vars hb hc)

theorem not_mem_tup4_vars {x : Nat} {a b c d : Term}
    (ha : x ∉ a.vars) (hb : x ∉ b.vars) (hc : x ∉ c.vars) (hd : x ∉ d.vars) :
    x ∉ (tup4 a b c d).vars :=
  not_mem_pairT_vars ha (not_mem_tup3_vars hb hc hd)

theorem not_mem_tup5_vars {x : Nat} {a b c d e : Term}
    (ha : x ∉ a.vars) (hb : x ∉ b.vars) (hc : x ∉ c.vars) (hd : x ∉ d.vars) (he : x ∉ e.vars) :
    x ∉ (tup5 a b c d e).vars :=
  not_mem_pairT_vars ha (not_mem_tup4_vars hb hc hd he)

/-- Helper for proving `HornBody.Valid bound (.pure (hornDerivable prior t))`. -/
theorem valid_pure_horn {bound : List Nat} {prior : HornBody} (hp : prior.Valid []) {t : Term}
    (ht : ∀ x ∈ t.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (hornDerivable prior t)) :=
  ⟨hornDerivable_boundIn hp t, fun x hx => ht x (hornDerivable_freeVars hp t x hx)⟩

/-- Helper: unpack `hv0` into a fresh `u < 800` via `ex_eq_var` in a minimal context. -/
theorem ex_alias_intro {Γ : List Form} (u : Nat) (s : Term) (hu : u ∉ s.vars) :
    Prov Γ (.ex u (.eq (.var u) s)) :=
  ex_eq_var u s hu

/-! ## 2. Core Word (`List Nat`) Horn Predicates -/

/-! ### 2.1 `IsWord(w)`: valid `consT`-coded `List Nat` -/

def isWordBody : HornBody :=
  .or
    (.pure (.eq (.var hornV) .zero))
    (.ex hv0 (.ex hv1
      (.and (.pure (.eq (.var hornV) (consT (.var hv0) (.var hv1))))
            (.req (.var hv1)))))

theorem isWordBody_valid : isWordBody.Valid [] :=
  ⟨valid_pure_qf rfl (by decide), by decide, by decide, by decide,
   by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def IsWord (w : Term) : Form := hornDerivable isWordBody w

theorem isWord_boundIn (w : Term) : AllBoundIn 800 906 (IsWord w) :=
  hornDerivable_boundIn isWordBody_valid w

theorem isWord_freeVars (w : Term) : ∀ z ∈ (IsWord w).freeVars, z ∈ w.vars :=
  hornDerivable_freeVars isWordBody_valid w

theorem isWord_not_free {w : Term} {z : Nat} (hz : z ∉ w.vars) : z ∉ (IsWord w).freeVars :=
  hornDerivable_not_free isWordBody_valid hz

theorem isWord_subst (w : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (IsWord w).subst x s = IsWord (w.subst x s) :=
  hornDerivable_subst isWordBody_valid w hx s

theorem isWord_eval_subst (t : Term) :
    (isWordBody.eval (hornDerivable isWordBody)).subst hornV t =
      .or (.eq t .zero)
          (.ex hv0 (.ex hv1 (.and (.eq t (consT (.var hv0) (.var hv1))) (IsWord (.var hv1))))) := by
  change ((Form.or (.eq (.var hornV) .zero)
      (.ex hv0 (.ex hv1 (.and (.eq (.var hornV) (consT (.var hv0) (.var hv1))) (IsWord (.var hv1)))))).subst hornV t) = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, ↓reduceIte,
    isWord_subst (.var hv1) hornV (Or.inl (by decide)), Term.subst, consT_subst]

theorem isWord_congr {Γ : List Form} {w1 w2 : Term}
    (h1 : TermOutside 900 906 w1) (h2 : TermOutside 900 906 w2)
    (heq : Prov Γ (.eq w1 w2)) (hw : Prov Γ (IsWord w1)) : Prov Γ (IsWord w2) :=
  hornDerivable_congr_any isWordBody_valid h1 h2 heq hw

theorem isWord_nil {Γ : List Form} : Prov Γ (IsWord .zero) := by
  refine horn_intro isWordBody_valid (termBelow_zero 800) ?_
  rw [isWord_eval_subst]
  exact orIL (eqRefl .zero)

theorem isWord_cons {Γ : List Form} {x xs : Term}
    (hx : TermBelow 800 x) (hxs : TermBelow 800 xs)
    (hw : Prov Γ (IsWord xs)) : Prov Γ (IsWord (consT x xs)) := by
  refine horn_intro isWordBody_valid (termBelow_consT hx hxs) ?_
  rw [isWord_eval_subst]
  refine orIR (exI_below hv0 x _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (isWord_boundIn _))) hx ?_)
  rw [show (Form.ex hv1 (.and (.eq (consT x xs) (consT (.var hv0) (.var hv1))) (IsWord (.var hv1)))).subst hv0 x =
      .ex hv1 (.and (.eq (consT x xs) (consT x (.var hv1))) (IsWord (.var hv1))) by
    simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte,
      consT_subst, isWord_subst (.var hv1) hv0 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv0 x (termBelow_not_mem hxs (by omega))]]
  refine exI_below hv1 xs _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (isWord_boundIn _)) hxs ?_
  rw [show (Form.and (.eq (consT x xs) (consT x (.var hv1))) (IsWord (.var hv1))).subst hv1 xs =
      .and (.eq (consT x xs) (consT x xs)) (IsWord xs) by
    simp only [Form.and, Form.subst, consT_subst, isWord_subst (.var hv1) hv1 (Or.inl (by decide)),
      Term.subst, ↓reduceIte,
      term_subst_of_not_free x hv1 xs (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv1 xs (termBelow_not_mem hxs (by omega))]]
  exact andI (eqRefl (consT x xs)) hw

/-- Elimination of `IsWord w` into caller-chosen distinct user variables `hVar, tVar < 800`. -/
theorem isWord_cases {Γ : List Form} (hVar tVar : Nat) {w : Term} {q : Form}
    (hh800 : hVar < 800) (ht800 : tVar < 800) (hne : hVar ≠ tVar)
    (hw : TermBelow 800 w)
    (hhw : hVar ∉ w.vars) (htw : tVar ∉ w.vars)
    (hhΓ : FreshInCtx hVar Γ) (htΓ : FreshInCtx tVar Γ)
    (hhq : hVar ∉ q.freeVars) (htq : tVar ∉ q.freeVars)
    (hW : Prov Γ (IsWord w))
    (hnil : Prov (.eq w .zero :: Γ) q)
    (hcons : Prov (.and (.eq w (consT (.var hVar) (.var tVar))) (IsWord (.var tVar)) :: Γ) q) :
    Prov Γ q := by
  let goalDisj := Form.or (.eq w .zero)
    (.ex hVar (.ex tVar (.and (.eq w (consT (.var hVar) (.var tVar))) (IsWord (.var tVar)))))
  have hClosed : Prov [] (.imp (IsWord w) goalDisj) := by
    refine impI ?_
    have he := horn_elim isWordBody_valid hw (assumeHead (Γ := []) (p := IsWord w))
    rw [isWord_eval_subst] at he
    refine orE he (orIL assumeHead) (orIR ?_)
    let exBranch := Form.ex hv0 (.ex hv1 (.and (.eq w (consT (.var hv0) (.var hv1))) (IsWord (.var hv1))))
    let innerGoal := Form.ex hVar (.ex tVar (.and (.eq w (consT (.var hVar) (.var tVar))) (IsWord (.var tVar))))
    have hFresh0 : FreshInCtx hv0 [exBranch, IsWord w] :=
      freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (isWord_not_free (termBelow_not_mem hw (by omega))) (freshInCtx_nil _))
    have hFresh1 : FreshInCtx hv1 [exBranch, IsWord w] :=
      freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))
        (freshInCtx_cons (isWord_not_free (termBelow_not_mem hw (by omega))) (freshInCtx_nil _))
    have hGoalNF : ∀ z, 800 ≤ z → z ∉ innerGoal.freeVars := fun z hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem hw hz)
          (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (isWord_not_free (by simp [Term.vars]; omega))))))
    refine exE2 hv0 hv1 hFresh0 hFresh1 (hGoalNF hv0 (by omega)) (hGoalNF hv1 (by omega)) assumeHead ?_
    let Δ0 := Form.and (.eq w (consT (.var hv0) (.var hv1))) (IsWord (.var hv1)) :: [exBranch, IsWord w]
    have hFreshH0 : FreshInCtx hVar Δ0 :=
      freshInCtx_cons (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair hhw (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (isWord_not_free (by simp [Term.vars]; omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair hhw (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega)))))))
          (freshInCtx_cons (isWord_not_free hhw) (freshInCtx_nil _)))
    refine exE hVar hFreshH0 (not_mem_freeVars_ex_self hVar _)
      (ex_eq_var hVar (.var hv0) (by simp [Term.vars]; omega)) ?_
    let Δ1 := Form.eq (.var hVar) (.var hv0) :: Δ0
    have hFreshT1 : FreshInCtx tVar Δ1 :=
      freshInCtx_cons (by simp [Form.freeVars, Term.vars, Ne.symm hne, show tVar ≠ hv0 by omega])
        (freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair htw (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair htw (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (isWord_not_free (by simp [Term.vars]; omega)))))))
            (freshInCtx_cons (isWord_not_free htw) (freshInCtx_nil _))))
    refine exE tVar hFreshT1 (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self tVar _)))
      (ex_eq_var tVar (.var hv1) (by simp [Term.vars]; omega)) ?_
    let Δ2 := Form.eq (.var tVar) (.var hv1) :: Δ1
    have heqT : Prov Δ2 (.eq (.var tVar) (.var hv1)) := assumeHead
    have heqH : Prov Δ2 (.eq (.var hVar) (.var hv0)) := weakHead assumeHead
    have hBody : Prov Δ2 (.and (.eq w (consT (.var hv0) (.var hv1))) (IsWord (.var hv1))) :=
      weakHead (weakHead assumeHead)
    have hWCons : Prov Δ2 (.eq w (consT (.var hVar) (.var tVar))) :=
      eqTrans (andEL hBody) (cons_congr (eqSymm heqH) (eqSymm heqT))
    have hWT : Prov Δ2 (IsWord (.var tVar)) :=
      isWord_congr (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
        (eqSymm heqT) (andER hBody)
    exact exI_self hVar _ (exI_self tVar _ (andI hWCons hWT))
  refine orE (impE (ofDerives hClosed) hW) hnil ?_
  exact exE2 hVar tVar
    (freshInCtx_cons (not_mem_freeVars_ex_self hVar _) hhΓ)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self tVar _))) htΓ)
    hhq htq assumeHead
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hcons)

theorem isWord_tail_of_cons {Γ : List Form} {x xs : Term}
    (hx : TermBelow 800 x) (hxs : TermBelow 800 xs)
    (hw : Prov Γ (IsWord (consT x xs))) : Prov Γ (IsWord xs) := by
  have hClosed : Prov [] (.imp (IsWord (consT x xs)) (IsWord xs)) := by
    refine impI ?_
    have he := horn_elim isWordBody_valid (termBelow_consT hx hxs) (assumeHead (Γ := []) (p := IsWord (consT x xs)))
    rw [isWord_eval_subst] at he
    refine orE he (negE (cons_ne_zero x xs) assumeHead) ?_
    have hF0 : FreshInCtx hv0 [.ex hv0 (.ex hv1 (.and (.eq (consT x xs) (consT (.var hv0) (.var hv1))) (IsWord (.var hv1)))), IsWord (consT x xs)] :=
      freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (isWord_not_free (termBelow_not_mem (termBelow_consT hx hxs) (by omega))) (freshInCtx_nil _))
    have hF1 : FreshInCtx hv1 [.ex hv0 (.ex hv1 (.and (.eq (consT x xs) (consT (.var hv0) (.var hv1))) (IsWord (.var hv1)))), IsWord (consT x xs)] :=
      freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))
        (freshInCtx_cons (isWord_not_free (termBelow_not_mem (termBelow_consT hx hxs) (by omega))) (freshInCtx_nil _))
    refine exE2 hv0 hv1 hF0 hF1
      (isWord_not_free (termBelow_not_mem hxs (by omega)))
      (isWord_not_free (termBelow_not_mem hxs (by omega))) assumeHead ?_
    let Δ := Form.and (.eq (consT x xs) (consT (.var hv0) (.var hv1))) (IsWord (.var hv1)) ::
      [.ex hv0 (.ex hv1 (.and (.eq (consT x xs) (consT (.var hv0) (.var hv1))) (IsWord (.var hv1)))), IsWord (consT x xs)]
    have heqT : Prov Δ (.eq (.var hv1) xs) := eqSymm (andER (cons_inj (andEL (assumeHead : Prov Δ _))))
    exact isWord_congr (termOutside_var_lt (by omega)) (termOutside_of_below (termBelow_mono (by omega) hxs))
      heqT (andER (assumeHead : Prov Δ _))
  exact impE (ofDerives hClosed) hw

/-! ### 2.2 `App(xs, ys, out)`: word concatenation -/

def appBody : HornBody :=
  .or
    (.ex hv0 (.pure (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0)))))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.pure (.eq (.var hornV) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3)))))
            (.req (tup3 (.var hv1) (.var hv2) (.var hv3))))))))

theorem appBody_valid : appBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def App (xs ys out : Term) : Form := hornDerivable appBody (tup3 xs ys out)

theorem app_boundIn (xs ys out : Term) : AllBoundIn 800 906 (App xs ys out) :=
  hornDerivable_boundIn appBody_valid (tup3 xs ys out)

theorem app_freeVars (xs ys out : Term) :
    ∀ z ∈ (App xs ys out).freeVars, z ∈ xs.vars ∨ z ∈ ys.vars ∨ z ∈ out.vars := by
  intro z hz
  have hm := hornDerivable_freeVars appBody_valid (tup3 xs ys out) z hz
  rcases (pairT_vars xs (pairT ys out) z).mp hm with h1 | h2
  · exact Or.inl h1
  · rcases (pairT_vars ys out z).mp h2 with h3 | h4
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)

theorem app_not_free {xs ys out : Term} {z : Nat}
    (h1 : z ∉ xs.vars) (h2 : z ∉ ys.vars) (h3 : z ∉ out.vars) :
    z ∉ (App xs ys out).freeVars := fun hm => by
  rcases app_freeVars xs ys out z hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem app_subst (xs ys out : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (App xs ys out).subst x s = App (xs.subst x s) (ys.subst x s) (out.subst x s) :=
  hornDerivable_subst appBody_valid (tup3 xs ys out) hx s

theorem app_eval_subst (t : Term) :
    (appBody.eval (hornDerivable appBody)).subst hornV t =
      .or (.ex hv0 (.eq t (tup3 .zero (.var hv0) (.var hv0))))
          (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (.eq t (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
                  (App (.var hv1) (.var hv2) (.var hv3))))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (.var hornV) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
              (App (.var hv1) (.var hv2) (.var hv3)))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide,
    show hv2 ≠ hornV by decide, show hv3 ≠ hornV by decide, ↓reduceIte,
    app_subst (.var hv1) (.var hv2) (.var hv3) hornV (Or.inl (by decide)),
    Term.subst, consT_subst, pairT_subst]

theorem app_congr {Γ : List Form} {xs xs' ys ys' o o' : Term}
    (h1 : TermOutside 900 906 xs) (h2 : TermOutside 900 906 ys) (h3 : TermOutside 900 906 o)
    (h1' : TermOutside 900 906 xs') (h2' : TermOutside 900 906 ys') (h3' : TermOutside 900 906 o')
    (e1 : Prov Γ (.eq xs xs')) (e2 : Prov Γ (.eq ys ys')) (e3 : Prov Γ (.eq o o'))
    (h : Prov Γ (App xs ys o)) : Prov Γ (App xs' ys' o') :=
  hornDerivable_congr_any appBody_valid (termOutside_tup3 h1 h2 h3) (termOutside_tup3 h1' h2' h3')
    (tup3_congr e1 e2 e3) h

theorem app_nil {Γ : List Form} {ys : Term} (hys : TermBelow 800 ys) :
    Prov Γ (App .zero ys ys) := by
  refine horn_intro appBody_valid (termBelow_tup3 (termBelow_zero 800) hys hys) ?_
  rw [app_eval_subst]
  refine orIL (exI_below hv0 ys _ (allBoundIn_eq _ _ _ _) hys ?_)
  rw [show (Form.eq (tup3 .zero ys ys) (tup3 .zero (.var hv0) (.var hv0))).subst hv0 ys =
      .eq (tup3 .zero ys ys) (tup3 .zero ys ys) by
    simp only [Form.subst, pairT_subst, Term.subst, ↓reduceIte,
      term_subst_of_not_free ys hv0 ys (termBelow_not_mem hys (by omega))]]
  exact eqRefl _

theorem app_cons {Γ : List Form} {x xs ys r : Term}
    (hx : TermBelow 800 x) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hr : TermBelow 800 r)
    (h : Prov Γ (App xs ys r)) : Prov Γ (App (consT x xs) ys (consT x r)) := by
  refine horn_intro appBody_valid (termBelow_tup3 (termBelow_consT hx hxs) hys (termBelow_consT hx hr)) ?_
  rw [app_eval_subst]
  refine orIR ?_
  have hB : AllBoundIn 800 906
      (.ex hv1 (.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
        (App (.var hv1) (.var hv2) (.var hv3)))))) :=
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (app_boundIn _ _ _))))
  refine exI_below hv0 x _ hB hx ?_
  rw [show (Form.ex hv1 (.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
        (App (.var hv1) (.var hv2) (.var hv3)))))).subst hv0 x =
      .ex hv1 (.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT x (.var hv1)) (.var hv2) (consT x (.var hv3))))
        (App (.var hv1) (.var hv2) (.var hv3))))) by
    simp only [Form.ex, Form.and, Form.subst,
      show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
      consT_subst, pairT_subst, app_subst (.var hv1) (.var hv2) (.var hv3) hv0 (Or.inl (by decide)),
      Term.subst,
      term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv0 x (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys hv0 x (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free r hv0 x (termBelow_not_mem hr (by omega))]]
  refine exI_below hv1 xs _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (app_boundIn _ _ _)))) hxs ?_
  rw [show (Form.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT x (.var hv1)) (.var hv2) (consT x (.var hv3))))
        (App (.var hv1) (.var hv2) (.var hv3))))).subst hv1 xs =
      .ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT x xs) (.var hv2) (consT x (.var hv3))))
        (App xs (.var hv2) (.var hv3)))) by
    simp only [Form.ex, Form.and, Form.subst,
      show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
      consT_subst, pairT_subst, app_subst (.var hv1) (.var hv2) (.var hv3) hv1 (Or.inl (by decide)),
      Term.subst,
      term_subst_of_not_free x hv1 xs (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv1 xs (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys hv1 xs (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free r hv1 xs (termBelow_not_mem hr (by omega))]]
  refine exI_below hv2 ys _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (app_boundIn _ _ _))) hys ?_
  rw [show (Form.ex hv3 (.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT x xs) (.var hv2) (consT x (.var hv3))))
        (App xs (.var hv2) (.var hv3)))).subst hv2 ys =
      .ex hv3 (.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT x xs) ys (consT x (.var hv3))))
        (App xs ys (.var hv3))) by
    simp only [Form.ex, Form.and, Form.subst,
      show hv3 ≠ hv2 by decide, ↓reduceIte,
      consT_subst, pairT_subst, app_subst xs (.var hv2) (.var hv3) hv2 (Or.inl (by decide)),
      Term.subst,
      term_subst_of_not_free x hv2 ys (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv2 ys (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys hv2 ys (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free r hv2 ys (termBelow_not_mem hr (by omega))]]
  refine exI_below hv3 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (app_boundIn _ _ _)) hr ?_
  rw [show (Form.and
        (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT x xs) ys (consT x (.var hv3))))
        (App xs ys (.var hv3))).subst hv3 r =
      .and (.eq (tup3 (consT x xs) ys (consT x r)) (tup3 (consT x xs) ys (consT x r))) (App xs ys r) by
    simp only [Form.and, Form.subst,
      consT_subst, pairT_subst, app_subst xs ys (.var hv3) hv3 (Or.inl (by decide)),
      Term.subst, ↓reduceIte,
      term_subst_of_not_free x hv3 r (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv3 r (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys hv3 r (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free r hv3 r (termBelow_not_mem hr (by omega))]]
  exact andI (eqRefl _) h

theorem app_elim_nil {Γ : List Form} {ys out : Term}
    (hys : TermBelow 800 ys) (hout : TermBelow 800 out)
    (h : Prov Γ (App .zero ys out)) : Prov Γ (.eq out ys) := by
  have hClosed : Prov [] (.imp (App .zero ys out) (.eq out ys)) := by
    refine impI ?_
    have he := horn_elim appBody_valid (termBelow_tup3 (termBelow_zero 800) hys hout)
      (assumeHead (Γ := []) (p := App .zero ys out))
    rw [app_eval_subst] at he
    have hAppNF : ∀ z, 800 ≤ z → z ∉ (App .zero ys out).freeVars := fun z hz =>
      app_not_free (by simp [Term.vars]) (termBelow_not_mem hys hz) (termBelow_not_mem hout hz)
    have hGoalNF : ∀ z, 800 ≤ z → z ∉ (Form.eq out ys).freeVars := fun z hz => by
      simp [Form.freeVars, termBelow_not_mem hout hz, termBelow_not_mem hys hz]
    refine orE he ?_ ?_
    · refine exE hv0
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hAppNF hv0 (by omega)) (freshInCtx_nil _)))
        (hGoalNF hv0 (by omega)) assumeHead ?_
      let Δ0 := Form.eq (tup3 .zero ys out) (tup3 .zero (.var hv0) (.var hv0)) ::
        [.ex hv0 (.eq (tup3 .zero ys out) (tup3 .zero (.var hv0) (.var hv0))), App .zero ys out]
      have hi := tup3_inj (assumeHead : Prov Δ0 _)
      exact eqTrans (andER (andER hi)) (eqSymm (andEL (andER hi)))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hAppNF hv0 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hAppNF hv1 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hAppNF hv2 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hAppNF hv3 (by omega)) (freshInCtx_nil _)))
        (hGoalNF hv0 (by omega)) (hGoalNF hv1 (by omega)) (hGoalNF hv2 (by omega)) (hGoalNF hv3 (by omega))
        assumeHead ?_
      let Δ1 := Form.and (.eq (tup3 .zero ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
          (App (.var hv1) (.var hv2) (.var hv3)) ::
        [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (tup3 .zero ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
                (App (.var hv1) (.var hv2) (.var hv3)))))), App .zero ys out]
      have h0 : Prov Δ1 (.eq (consT (.var hv0) (.var hv1)) .zero) := eqSymm (andEL (tup3_inj (andEL (assumeHead : Prov Δ1 _))))
      exact negE (cons_ne_zero (.var hv0) (.var hv1)) h0
  exact impE (ofDerives hClosed) h

theorem app_elim_cons {Γ : List Form} (rVar : Nat) {x xs ys out : Term}
    (hr800 : rVar < 800)
    (hx : TermBelow 800 x) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hout : TermBelow 800 out)
    (hr_x : rVar ∉ x.vars) (hr_xs : rVar ∉ xs.vars) (hr_ys : rVar ∉ ys.vars) (hr_out : rVar ∉ out.vars)
    (h : Prov Γ (App (consT x xs) ys out)) :
    Prov Γ (.ex rVar (.and (.eq out (consT x (.var rVar))) (App xs ys (.var rVar)))) := by
  let goal := Form.ex rVar (.and (.eq out (consT x (.var rVar))) (App xs ys (.var rVar)))
  have hClosed : Prov [] (.imp (App (consT x xs) ys out) goal) := by
    refine impI ?_
    have he := horn_elim appBody_valid (termBelow_tup3 (termBelow_consT hx hxs) hys hout)
      (assumeHead (Γ := []) (p := App (consT x xs) ys out))
    rw [app_eval_subst] at he
    have hAppNF : ∀ z, 800 ≤ z → z ∉ (App (consT x xs) ys out).freeVars := fun z hz =>
      app_not_free (termBelow_not_mem (termBelow_consT hx hxs) hz) (termBelow_not_mem hys hz) (termBelow_not_mem hout hz)
    have hGoalNF : ∀ z, 800 ≤ z → z ∉ goal.freeVars := fun z hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem hout hz)
          (not_mem_consT_vars (termBelow_not_mem hx hz) (by simp [Term.vars]; omega)))
        (app_not_free (termBelow_not_mem hxs hz) (termBelow_not_mem hys hz) (by simp [Term.vars]; omega))))
    refine orE he ?_ ?_
    · refine exE hv0
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hAppNF hv0 (by omega)) (freshInCtx_nil _)))
        (hGoalNF hv0 (by omega)) assumeHead ?_
      exact negE (cons_ne_zero x xs) (andEL (tup3_inj assumeHead))
    · let exB := Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (tup3 (consT x xs) ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
              (App (.var hv1) (.var hv2) (.var hv3))))))
      refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hAppNF hv0 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hAppNF hv1 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hAppNF hv2 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hAppNF hv3 (by omega)) (freshInCtx_nil _)))
        (hGoalNF hv0 (by omega)) (hGoalNF hv1 (by omega)) (hGoalNF hv2 (by omega)) (hGoalNF hv3 (by omega))
        assumeHead ?_
      have hFrR : FreshInCtx rVar
          [.and (.eq (tup3 (consT x xs) ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
                (App (.var hv1) (.var hv2) (.var hv3)), exB, App (consT x xs) ys out] := by
        have hEqNF : rVar ∉ (Form.eq (tup3 (consT x xs) ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3)))).freeVars :=
          not_mem_freeVars_eq_pair
            (not_mem_tup3_vars (not_mem_consT_vars hr_x hr_xs) hr_ys hr_out)
            (not_mem_tup3_vars (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (by simp [Term.vars]; omega) (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        have hBodyNF : rVar ∉ (Form.and (.eq (tup3 (consT x xs) ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
            (App (.var hv1) (.var hv2) (.var hv3))).freeVars :=
          not_mem_freeVars_and hEqNF
            (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        exact freshInCtx_cons hBodyNF
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hBodyNF))))))))
            (freshInCtx_cons (app_not_free (not_mem_consT_vars hr_x hr_xs) hr_ys hr_out) (freshInCtx_nil _)))
      refine exE rVar hFrR (not_mem_freeVars_ex_self rVar _)
        (ex_eq_var rVar (.var hv3) (by simp [Term.vars]; omega)) ?_
      let Δc := Form.eq (.var rVar) (.var hv3) ::
        Form.and (.eq (tup3 (consT x xs) ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
          (App (.var hv1) (.var hv2) (.var hv3)) :: [exB, App (consT x xs) ys out]
      have heqR : Prov Δc (.eq (.var rVar) (.var hv3)) := assumeHead
      have hB : Prov Δc (.and (.eq (tup3 (consT x xs) ys out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
                             (App (.var hv1) (.var hv2) (.var hv3))) := weakHead assumeHead
      have hi := tup3_inj (andEL hB)
      have heqX : Prov Δc (.eq x (.var hv0)) := andEL (cons_inj (andEL hi))
      have heqXs : Prov Δc (.eq xs (.var hv1)) := andER (cons_inj (andEL hi))
      have heqYs : Prov Δc (.eq ys (.var hv2)) := andEL (andER hi)
      have heqOut : Prov Δc (.eq out (consT x (.var rVar))) :=
        eqTrans (andER (andER hi)) (cons_congr (eqSymm heqX) (eqSymm heqR))
      have hApp : Prov Δc (App xs ys (.var rVar)) :=
        app_congr (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (termOutside_of_below (termBelow_mono (by omega) hxs))
          (termOutside_of_below (termBelow_mono (by omega) hys))
          (termOutside_var_lt (by omega))
          (eqSymm heqXs) (eqSymm heqYs) (eqSymm heqR) (andER hB)
      exact exI_self rVar _ (andI heqOut hApp)
  exact impE (ofDerives hClosed) h

/-- Totality of `App` (closed): `∀ 700, IsWord 700 → ∀ 710, ∃ 711, App 700 710 711`. -/
theorem app_total_closed :
    Derives (.all 700 (.imp (IsWord (.var 700)) (.all 710 (.ex 711 (App (.var 700) (.var 710) (.var 711)))))) := by
  let P : Form := .imp (IsWord (.var 700)) (.all 710 (.ex 711 (App (.var 700) (.var 710) (.var 711))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))))
  have hPsub : ∀ s, P.subst 700 s = .imp (IsWord s) (.all 710 (.ex 711 (App s (.var 710) (.var 711)))) := fun s => by
    simp only [P, Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      ↓reduceIte, isWord_subst (.var 700) 700 (Or.inl (by decide)),
      app_subst (.var 700) (.var 710) (.var 711) 700 (Or.inl (by decide)), Term.subst]
  refine strongIndOn 700 701 P (by decide) (freshInCtx_nil 700) (freshInCtx_nil 701)
    (safe_of_boundIn_below hPbound (termBelow_var (by omega))) ?_
  let IH := Form.bAll 701 (.var 700) (P.subst 700 (.var 701))
  have hIHnf : ∀ z, 702 ≤ z → z ∉ IH.freeVars := fun z hz => by
    have hsub := hPsub (.var 701)
    refine not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, ?_⟩)
    rw [hsub]
    exact not_mem_freeVars_imp (isWord_not_free (by simp [Term.vars]; omega))
      (not_mem_freeVars_all (by
        by_cases h10 : z = 710
        · exact Or.inl h10
        · exact Or.inr (not_mem_freeVars_ex (by
            by_cases h11 : z = 711
            · exact Or.inl h11
            · exact Or.inr (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars, h10]) (by simp [Term.vars, h11]))))))
  refine impI (allI 710
    (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (hIHnf 710 (by omega)) (freshInCtx_nil _))) ?_)
  let goal := Form.ex 711 (App (.var 700) (.var 710) (.var 711))
  have hGoalNF : ∀ z, 702 ≤ z → z ≠ 710 → z ∉ goal.freeVars := fun z hz h10 =>
    not_mem_freeVars_ex (by
      by_cases h11 : z = 711
      · exact Or.inl h11
      · exact Or.inr (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars, h10]) (by simp [Term.vars, h11])))
  refine isWord_cases 702 703 (by omega) (by omega) (by decide) (termBelow_var (by omega))
    (by simp [Term.vars]) (by simp [Term.vars])
    (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (hIHnf 702 (by omega)) (freshInCtx_nil _)))
    (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (hIHnf 703 (by omega)) (freshInCtx_nil _)))
    (hGoalNF 702 (by omega) (by omega)) (hGoalNF 703 (by omega) (by omega))
    assumeHead ?_ ?_
  · refine exI_below 711 (.var 710) (App (.var 700) (.var 710) (.var 711))
      (app_boundIn _ _ _) (termBelow_var (by omega)) ?_
    rw [app_subst _ _ _ 711 (Or.inl (by decide))]
    simp only [Term.subst, ↓reduceIte, show (700 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide]
    exact app_congr (termOutside_zero _ _) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
      (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
      (eqSymm assumeHead) (eqRefl _) (eqRefl _) (app_nil (termBelow_var (by omega)))
  · let Δs := [.and (.eq (.var 700) (consT (.var 702) (.var 703))) (IsWord (.var 703)), IsWord (.var 700), IH]
    have hEqW : Prov Δs (.eq (.var 700) (consT (.var 702) (.var 703))) := andEL assumeHead
    have hWT : Prov Δs (IsWord (.var 703)) := andER assumeHead
    have hLt : Prov Δs (.lt (.var 703) (.var 700)) :=
      ltRwR (.var 703) (eqSymm hEqW) (cons_tail_lt (.var 702) (.var 703))
    have hIHInst : Prov Δs ((P.subst 700 (.var 701)).subst 701 (.var 703)) :=
      bAllE 701 (.var 700) (.var 703) (P.subst 700 (.var 701)) (by simp [Term.vars])
        (safe_of_boundIn_below (lo := 710) (hi := 906) (by
          rw [hPsub]
          exact allBoundIn_imp
            (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
            (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))))
          (termBelow_var (by omega)))
        (weakHead (weakHead assumeHead)) hLt
    rw [hPsub, show (Form.imp (IsWord (.var 701)) (.all 710 (.ex 711 (App (.var 701) (.var 710) (.var 711))))).subst 701 (.var 703) =
        .imp (IsWord (.var 703)) (.all 710 (.ex 711 (App (.var 703) (.var 710) (.var 711)))) by
      simp only [Form.ex, Form.subst, show (710 : Nat) ≠ 701 by decide, show (711 : Nat) ≠ 701 by decide,
        ↓reduceIte, isWord_subst (.var 701) 701 (Or.inl (by decide)),
        app_subst (.var 701) (.var 710) (.var 711) 701 (Or.inl (by decide)), Term.subst]] at hIHInst
    have hEx : Prov Δs (.ex 711 (App (.var 703) (.var 710) (.var 711))) :=
      allE_self 710 _ (impE hIHInst hWT)
    have hFr11 : FreshInCtx 711 Δs :=
      freshInCtx_cons (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars])
          (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])))
        (isWord_not_free (by simp [Term.vars])))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
          (freshInCtx_cons (hIHnf 711 (by omega)) (freshInCtx_nil _)))
    refine exE 711 hFr11 (not_mem_freeVars_ex_self 711 _) hEx ?_
    refine exI_below 711 (consT (.var 702) (.var 711)) (App (.var 700) (.var 710) (.var 711))
      (app_boundIn _ _ _) (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega))) ?_
    rw [app_subst _ _ _ 711 (Or.inl (by decide))]
    simp only [Term.subst, ↓reduceIte, show (700 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide]
    exact app_congr (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
      (termOutside_var_lt (by omega))
      (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
      (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
      (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
      (eqSymm (weakHead hEqW)) (eqRefl _) (eqRefl _)
      (app_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)

/-- Instantiate totality of `App` for arbitrary `TermBelow 800` terms `xs, ys` and output binder `outVar < 800`. -/
theorem app_total {Γ : List Form} (outVar : Nat) {xs ys : Term}
    (ho : outVar < 800) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (ho_xs : outVar ∉ xs.vars) (ho_ys : outVar ∉ ys.vars)
    (hW : Prov Γ (IsWord xs)) :
    Prov Γ (.ex outVar (App xs ys (.var outVar))) := by
  -- Bounce closed binders `700, 710, 711` → `910, 911, 912` so ANY `TermBelow 800` instantiates safely!
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910)) (.all 911 (.ex 912 (App (.var 910) (.var 911) (.var 912)))))) := by
    have h0 := allE_ge906 (lo := 710) 700 910
      (.imp (IsWord (.var 700)) (.all 710 (.ex 711 (App (.var 700) (.var 710) (.var 711)))))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))))
      (by omega) (ofDerives (Γ := []) app_total_closed)
    rw [show (Form.imp (IsWord (.var 700)) (.all 710 (.ex 711 (App (.var 700) (.var 710) (.var 711))))).subst 700 (.var 910) =
        .imp (IsWord (.var 910)) (.all 710 (.ex 711 (App (.var 910) (.var 710) (.var 711)))) by
      simp only [Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
        isWord_subst (.var 700) 700 (Or.inl (by decide)),
        app_subst (.var 700) (.var 710) (.var 711) 700 (Or.inl (by decide)), Term.subst]] at h0
    refine allI 910 (freshInCtx_nil _) (impI (allI 911 (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)) ?_))
    have h1 := allE_ge906 (lo := 711) 710 911 _
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))
      (by omega) (impE (weakHead h0) assumeHead)
    rw [show (Form.ex 711 (App (.var 910) (.var 710) (.var 711))).subst 710 (.var 911) =
        .ex 711 (App (.var 910) (.var 911) (.var 711)) by
      simp only [Form.ex, Form.subst, show (711 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
        app_subst (.var 910) (.var 710) (.var 711) 710 (Or.inl (by decide)), Term.subst]] at h1
    have h2 := ex_rename_to (lo := 800) (hi := 906) 711 912 (app_boundIn _ _ _) (Or.inl (by omega))
      (by decide) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (Or.inr (by omega)) h1
    rw [app_subst _ _ _ 711 (Or.inl (by decide))] at h2
    simpa [Term.subst] using h2
  have h1 := allE_below (lo := 800) (hi := 920) 910 xs _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))))
    hxs (ofDerives (Γ := Γ) hHigh)
  rw [show (Form.imp (IsWord (.var 910)) (.all 911 (.ex 912 (App (.var 910) (.var 911) (.var 912))))).subst 910 xs =
      .imp (IsWord xs) (.all 911 (.ex 912 (App xs (.var 911) (.var 912)))) by
    simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
      isWord_subst (.var 910) 910 (Or.inr (by decide)),
      app_subst (.var 910) (.var 911) (.var 912) 910 (Or.inr (by decide)), Term.subst]] at h1
  have h2 := allE_below (lo := 800) (hi := 920) 911 ys _
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))
    hys (impE h1 hW)
  rw [show (Form.ex 912 (App xs (.var 911) (.var 912))).subst 911 ys = .ex 912 (App xs ys (.var 912)) by
    simp only [Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
      app_subst xs (.var 911) (.var 912) 911 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega))]] at h2
  have h3 := ex_rename_to (lo := 800) (hi := 906) 912 outVar (app_boundIn _ _ _) (Or.inr (by omega))
    (by omega) (app_not_free ho_xs ho_ys (by simp [Term.vars]; omega)) (Or.inl (by omega)) h2
  rw [app_subst _ _ _ 912 (Or.inr (by decide)),
      term_subst_of_not_free xs 912 (.var outVar) (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys 912 (.var outVar) (termBelow_not_mem hys (by omega))] at h3
  simpa [Term.subst] using h3

/-! ### 2.3 Generic Structural Induction on `IsWord` (`word_ind`) -/

def FormBelow (N : Nat) (f : Form) : Prop := ∀ z ∈ f.freeVars, z < N
def CtxBelow (N : Nat) (Γ : List Form) : Prop := ∀ f ∈ Γ, FormBelow N f

theorem ctxBelow_nil (N : Nat) : CtxBelow N [] := fun _ h => nomatch h
theorem ctxBelow_cons {N : Nat} {f : Form} {Γ : List Form}
    (hf : FormBelow N f) (hΓ : CtxBelow N Γ) : CtxBelow N (f :: Γ) := by
  intro g hg; rcases List.mem_cons.mp hg with rfl | hm; exact hf; exact hΓ g hm
theorem ctxBelow_fresh {N x : Nat} {Γ : List Form} (hΓ : CtxBelow N Γ) (hx : N ≤ x) :
    FreshInCtx x Γ := fun f hf hm => Nat.not_lt_of_ge hx (hΓ f hf x hm)
theorem formBelow_not_mem {N x : Nat} {f : Form} (hf : FormBelow N f) (hx : N ≤ x) :
    x ∉ f.freeVars := fun hm => Nat.not_lt_of_ge hx (hf x hm)
theorem formBelow_eq {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    FormBelow N (.eq a b) := by
  intro z hz; simp only [Form.freeVars, List.mem_append] at hz
  rcases hz with h | h; exact ha z h; exact hb z h
theorem formBelow_lt {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    FormBelow N (.lt a b) := by
  intro z hz; simp only [Form.freeVars, List.mem_append] at hz
  rcases hz with h | h; exact ha z h; exact hb z h
theorem formBelow_le {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    FormBelow N (.le a b) := formBelow_lt ha (termBelow_succ hb)
theorem formBelow_neg {N : Nat} {a : Form} (ha : FormBelow N a) : FormBelow N (.neg a) := ha
theorem formBelow_imp {N : Nat} {a b : Form} (ha : FormBelow N a) (hb : FormBelow N b) :
    FormBelow N (.imp a b) := by
  intro z hz; simp only [Form.freeVars, List.mem_append] at hz
  rcases hz with h | h; exact ha z h; exact hb z h
theorem formBelow_and {N : Nat} {a b : Form} (ha : FormBelow N a) (hb : FormBelow N b) :
    FormBelow N (.and a b) := formBelow_neg (formBelow_imp ha (formBelow_neg hb))
theorem formBelow_or {N : Nat} {a b : Form} (ha : FormBelow N a) (hb : FormBelow N b) :
    FormBelow N (.or a b) := formBelow_imp (formBelow_neg ha) hb
theorem formBelow_all {N x : Nat} {a : Form} (ha : ∀ z ∈ a.freeVars, z < N ∨ z = x) :
    FormBelow N (.all x a) := by
  intro z hz; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
  rcases ha z hz.1 with h | h; exact h; exact absurd h hz.2
theorem formBelow_ex {N x : Nat} {a : Form} (ha : ∀ z ∈ a.freeVars, z < N ∨ z = x) :
    FormBelow N (.ex x a) := formBelow_neg (formBelow_all ha)
theorem formBelow_horn {N : Nat} {body : HornBody} (hv : body.Valid []) {t : Term}
    (ht : TermBelow N t) : FormBelow N (hornDerivable body t) :=
  fun z hz => ht z (hornDerivable_freeVars hv t z hz)
theorem formBelow_mono {M N : Nat} {f : Form} (h : M ≤ N) (hf : FormBelow M f) : FormBelow N f :=
  fun z hz => Nat.lt_of_lt_of_le (hf z hz) h
theorem formBelow_subst {N x : Nat} {s : Term} {f : Form}
    (hf : ∀ z ∈ f.freeVars, z < N ∨ z = x) (hs : TermBelow N s) :
    FormBelow N (f.subst x s) := by
  intro z hz
  rcases Nat.lt_or_ge z N with hlt | hge
  · exact hlt
  · exfalso
    have hnot : z ∉ (f.subst x s).freeVars :=
      not_mem_freeVars_subst
        (by
          by_cases hzx : z = x
          · exact Or.inr hzx
          · exact Or.inl fun hm => by rcases hf z hm with h | h; omega; exact hzx h)
        (fun hm => Nat.not_lt_of_ge hge (hs z hm))
    exact hnot hz

/-- Ordinary natural-number induction on `v700` with `AllBoundIn 710 906 P` and `FormBelow 701 P`. -/
theorem nat_ind {Γ : List Form} (P : Form)
    (hΓ : CtxBelow 700 Γ)
    (hbase : Prov Γ (P.subst 700 .zero))
    (hstep : Prov (P :: Γ) (P.subst 700 (.succ (.var 700)))) :
    Prov Γ (.all 700 P) :=
  indOn 700 P (ctxBelow_fresh hΓ (by omega)) hbase hstep

theorem nat_ind_term {Γ : List Form} (P : Form) {n : Term}
    (hΓ : CtxBelow 700 Γ) (hn : TermBelow 710 n) (hPbound : AllBoundIn 710 906 P)
    (hbase : Prov Γ (P.subst 700 .zero))
    (hstep : Prov (P :: Γ) (P.subst 700 (.succ (.var 700)))) :
    Prov Γ (P.subst 700 n) :=
  indOnTerm 700 n P (ctxBelow_fresh hΓ (by omega)) (safe_of_boundIn_below hPbound hn) hbase hstep

/-- Structural induction on `IsWord` for any formula `P` with `AllBoundIn 710 906 P` and `FormBelow 701 P`
    (free vars in `< 700` plus induction variable `700`), in any context `Γ` with `CtxBelow 700 Γ`. -/
theorem word_ind {Γ : List Form} (P : Form)
    (hΓ : CtxBelow 700 Γ)
    (hPbound : AllBoundIn 710 906 P)
    (hPfree : FormBelow 701 P)
    (hbase : Prov Γ (P.subst 700 .zero))
    (hstep : Prov (P.subst 700 (.var 703) :: IsWord (.var 703) :: Γ)
      (P.subst 700 (consT (.var 702) (.var 703)))) :
    Prov Γ (.all 700 (.imp (IsWord (.var 700)) P)) := by
  let Q : Form := .imp (IsWord (.var 700)) P
  have hQbound : AllBoundIn 710 906 Q :=
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) hPbound
  have hQfree : FormBelow 701 Q :=
    formBelow_imp (formBelow_horn isWordBody_valid (termBelow_var (by omega))) hPfree
  have hQsub : ∀ s, Q.subst 700 s = .imp (IsWord s) (P.subst 700 s) := fun s => by
    simp only [Q, Form.subst, isWord_subst (.var 700) 700 (Or.inl (by decide)), Term.subst, ↓reduceIte]
  refine strongIndOn 700 701 Q (by decide) (ctxBelow_fresh hΓ (by omega)) (ctxBelow_fresh hΓ (by omega))
    (safe_of_boundIn_below hQbound (termBelow_var (by omega))) ?_
  let IH := Form.bAll 701 (.var 700) (Q.subst 700 (.var 701))
  have hIHfree : FormBelow 701 IH := by
    refine formBelow_all (fun z hz => ?_)
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with hlt | hq
    · simp only [Term.vars, List.mem_singleton] at hlt
      rcases hlt with rfl | rfl; exact Or.inr rfl; exact Or.inl (by omega)
    · have hfb := formBelow_subst (N := 702) (x := 700) (s := .var 701)
        (fun w hw => Or.inl (Nat.lt_trans (hQfree w hw) (by omega))) (termBelow_var (by omega)) z hq
      by_cases h1 : z = 701
      · exact Or.inr h1
      · exact Or.inl (by omega)
  refine impI ?_
  let Δ := IsWord (.var 700) :: IH :: Γ
  have hΔfree : CtxBelow 701 Δ :=
    ctxBelow_cons (formBelow_horn isWordBody_valid (termBelow_var (by omega)))
      (ctxBelow_cons hIHfree (fun f hf => formBelow_mono (by omega) (hΓ f hf)))
  refine isWord_cases 702 703 (by omega) (by omega) (by decide) (termBelow_var (by omega))
    (by simp [Term.vars]) (by simp [Term.vars])
    (ctxBelow_fresh hΔfree (by omega)) (ctxBelow_fresh hΔfree (by omega))
    (formBelow_not_mem hPfree (by omega)) (formBelow_not_mem hPfree (by omega))
    assumeHead ?_ ?_
  · -- Nil case: `v700 = 0`
    have hEq0 : Prov (.eq (.var 700) .zero :: Δ) (.eq .zero (.var 700)) := eqSymm assumeHead
    have hSub := eqSubstCtx 700 .zero (.var 700) P
      (safe_zero 700 P) (safe_self 700 P) hEq0 (weakHead (weakHead (weakHead hbase)))
    rwa [form_subst_self] at hSub
  · -- Cons case: `v700 = consT v702 v703 ∧ IsWord v703`
    let Δs := Form.and (.eq (.var 700) (consT (.var 702) (.var 703))) (IsWord (.var 703)) :: Δ
    have hEqW : Prov Δs (.eq (.var 700) (consT (.var 702) (.var 703))) := andEL assumeHead
    have hWT : Prov Δs (IsWord (.var 703)) := andER assumeHead
    have hLt : Prov Δs (.lt (.var 703) (.var 700)) :=
      ltRwR (.var 703) (eqSymm hEqW) (cons_tail_lt (.var 702) (.var 703))
    have hBoundQ1 : AllBoundIn 710 906 (Q.subst 700 (.var 701)) := fun y hy => by
      rw [boundVars_subst] at hy; exact hQbound y hy
    have hIHInst : Prov Δs ((Q.subst 700 (.var 701)).subst 701 (.var 703)) :=
      bAllE 701 (.var 700) (.var 703) (Q.subst 700 (.var 701)) (by simp [Term.vars])
        (safe_of_boundIn_below hBoundQ1 (termBelow_var (by omega)))
        (weakHead (weakHead assumeHead)) hLt
    have hComp : (Q.subst 700 (.var 701)).subst 701 (.var 703) = Q.subst 700 (.var 703) :=
      form_subst_comp_not_mem Q 700 701 (.var 703) (formBelow_not_mem hQfree (by omega))
        (fun hm => by have := hQbound 701 hm; omega)
    rw [hComp, hQsub] at hIHInst
    have hP3 : Prov Δs (P.subst 700 (.var 703)) := impE hIHInst hWT
    have hPCons : Prov Δs (P.subst 700 (consT (.var 702) (.var 703))) :=
      cut hP3 (cut (weakHead hWT) (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2))))) hstep))
    have hSub := eqSubstCtx 700 (consT (.var 702) (.var 703)) (.var 700) P
      (safe_of_boundIn_below hPbound (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega))))
      (safe_self 700 P) (eqSymm hEqW) hPCons
    rwa [form_subst_self] at hSub

theorem word_ind_term {Γ : List Form} (P : Form) {w : Term}
    (hΓ : CtxBelow 700 Γ) (hw : TermBelow 700 w)
    (hPbound : AllBoundIn 710 906 P) (hPfree : FormBelow 701 P)
    (hW : Prov Γ (IsWord w))
    (hbase : Prov Γ (P.subst 700 .zero))
    (hstep : Prov (P.subst 700 (.var 703) :: IsWord (.var 703) :: Γ)
      (P.subst 700 (consT (.var 702) (.var 703)))) :
    Prov Γ (P.subst 700 w) := by
  have hall := word_ind P hΓ hPbound hPfree hbase hstep
  have hInst := allE_below (lo := 710) (hi := 906) 700 w (.imp (IsWord (.var 700)) P)
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) hPbound)
    (termBelow_mono (by omega) hw) hall
  rw [show (Form.imp (IsWord (.var 700)) P).subst 700 w = .imp (IsWord w) (P.subst 700 w) by
    simp only [Form.subst, isWord_subst (.var 700) 700 (Or.inl (by decide)), Term.subst, ↓reduceIte]] at hInst
  exact impE hInst hW

/-- Uniqueness of `App` for ANY `TermBelow 800` terms: `IsWord xs → App xs ys o1 → App xs ys o2 → o1 = o2`. -/
theorem app_unique {Γ : List Form} {xs ys o1 o2 : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hW : Prov Γ (IsWord xs))
    (h1 : Prov Γ (App xs ys o1)) (h2 : Prov Γ (App xs ys o2)) : Prov Γ (.eq o1 o2) := by
  let P : Form := .all 710 (.all 711 (.all 712
    (.imp (App (.var 700) (.var 710) (.var 711))
      (.imp (App (.var 700) (.var 710) (.var 712)) (.eq (.var 711) (.var 712))))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp
        (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)))))
  have hPfree : FormBelow 701 P := by
    intro z hz
    simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨ha | hb | heq, h12⟩, h11⟩, h10⟩
    · rcases app_freeVars _ _ _ z ha with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases app_freeVars _ _ _ z hb with h | h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars] at heq; rcases heq with rfl | rfl <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712
      (.imp (App s (.var 710) (.var 711)) (.imp (App s (.var 710) (.var 712)) (.eq (.var 711) (.var 712)))))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte,
      app_subst (.var 700) (.var 710) (.var 711) 700 (Or.inl (by decide)),
      app_subst (.var 700) (.var 710) (.var 712) 700 (Or.inl (by decide)), Term.subst]
  have hClosed : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI ?_))))
      let Δ0 := [App .zero (.var 710) (.var 712), App .zero (.var 710) (.var 711)]
      have e1 : Prov Δ0 (.eq (.var 711) (.var 710)) :=
        app_elim_nil (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead assumeHead)
      have e2 : Prov Δ0 (.eq (.var 712) (.var 710)) :=
        app_elim_nil (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead
      exact eqTrans e1 (eqSymm e2)
    · rw [hPsub, hPsub]
      have hFrC : ∀ u, 710 ≤ u → FreshInCtx u [P.subst 700 (.var 703), IsWord (.var 703)] := fun u hu => by
        refine freshInCtx_cons (formBelow_not_mem (N := 704)
          (formBelow_subst (N := 704) (x := 700) (s := .var 703)
            (fun z hz => Or.inl (Nat.lt_trans (hPfree z hz) (by omega))) (termBelow_var (by omega))) (by omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrC 710 (by omega)) (allI 711 (hFrC 711 (by omega)) (allI 712 (hFrC 712 (by omega)) (impI (impI ?_))))
      let Δ := [App (consT (.var 702) (.var 703)) (.var 710) (.var 712),
                App (consT (.var 702) (.var 703)) (.var 710) (.var 711),
                P.subst 700 (.var 703), IsWord (.var 703)]
      have he1 : Prov Δ (.ex 713 (.and (.eq (.var 711) (consT (.var 702) (.var 713))) (App (.var 703) (.var 710) (.var 713)))) :=
        app_elim_cons 713 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega))
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      have he2 : Prov Δ (.ex 714 (.and (.eq (.var 712) (consT (.var 702) (.var 714))) (App (.var 703) (.var 710) (.var 714)))) :=
        app_elim_cons 714 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega))
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      have hFr13 : FreshInCtx 713 Δ :=
        freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
            (hFrC 713 (by omega)))
      refine exE 713 hFr13 (by simp [Form.freeVars, Term.vars]) he1 ?_
      have hFr14 : FreshInCtx 714 (.and (.eq (.var 711) (consT (.var 702) (.var 713))) (App (.var 703) (.var 710) (.var 713)) :: Δ) :=
        freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])))
          (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
              (hFrC 714 (by omega))))
      refine exE 714 hFr14 (by simp [Form.freeVars, Term.vars]) (weakHead he2) ?_
      let Δ2 := Form.and (.eq (.var 712) (consT (.var 702) (.var 714))) (App (.var 703) (.var 710) (.var 714)) ::
        Form.and (.eq (.var 711) (consT (.var 702) (.var 713))) (App (.var 703) (.var 710) (.var 713)) :: Δ
      have hIH : Prov Δ2 (P.subst 700 (.var 703)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
      rw [hPsub] at hIH
      have hIH1 := allE_self 710 _ hIH
      have hIH2 := allE 711 (.var 713) _
        (safe_of_not_bound (fun y hy hm => by
          simp only [Term.vars, List.mem_singleton] at hm; subst hm
          simp only [boundVars, List.mem_cons, List.mem_append] at hy
          rcases hy with h0 | h1 | h2 | h3
          · omega
          · have := app_boundIn (.var 703) (.var 710) (.var 711) 713 h1; omega
          · have := app_boundIn (.var 703) (.var 710) (.var 712) 713 h2; omega
          · exact nomatch h3)) hIH1
      rw [show (Form.all 712 (.imp (App (.var 703) (.var 710) (.var 711))
            (.imp (App (.var 703) (.var 710) (.var 712)) (.eq (.var 711) (.var 712))))).subst 711 (.var 713) =
          .all 712 (.imp (App (.var 703) (.var 710) (.var 713))
            (.imp (App (.var 703) (.var 710) (.var 712)) (.eq (.var 713) (.var 712)))) by
        simp only [Form.subst, show (712 : Nat) ≠ 711 by decide,
          show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide, ↓reduceIte,
          app_subst (.var 703) (.var 710) (.var 711) 711 (Or.inl (by decide)),
          app_subst (.var 703) (.var 710) (.var 712) 711 (Or.inl (by decide)), Term.subst]] at hIH2
      have hIH3 := allE_below (lo := 800) (hi := 906) 712 (.var 714) _
        (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
        (termBelow_var (by omega)) hIH2
      rw [show (Form.imp (App (.var 703) (.var 710) (.var 713))
            (.imp (App (.var 703) (.var 710) (.var 712)) (.eq (.var 713) (.var 712)))).subst 712 (.var 714) =
          .imp (App (.var 703) (.var 710) (.var 713))
            (.imp (App (.var 703) (.var 710) (.var 714)) (.eq (.var 713) (.var 714))) by
        simp only [Form.subst,
          show (703 : Nat) ≠ 712 by decide, show (710 : Nat) ≠ 712 by decide, show (713 : Nat) ≠ 712 by decide,
          app_subst (.var 703) (.var 710) (.var 713) 712 (Or.inl (by decide)),
          app_subst (.var 703) (.var 710) (.var 712) 712 (Or.inl (by decide)), Term.subst, ↓reduceIte]] at hIH3
      have hEq1314 : Prov Δ2 (.eq (.var 713) (.var 714)) :=
        impE (impE hIH3 (andER (weakHead assumeHead))) (andER assumeHead)
      exact eqTrans (andEL (weakHead assumeHead)) (eqTrans (cons_congr (eqRefl (.var 702)) hEq1314) (eqSymm (andEL assumeHead)))
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913
      (.imp (IsWord (.var 910))
        (.imp (App (.var 910) (.var 911) (.var 912))
          (.imp (App (.var 910) (.var 911) (.var 913)) (.eq (.var 912) (.var 913))))))))) := by
    have ha := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) hPbound) (by omega) hClosed
    rw [show (Form.imp (IsWord (.var 700)) P).subst 700 (.var 910) = .imp (IsWord (.var 910)) (P.subst 700 (.var 910)) by
      simp only [Form.subst, isWord_subst (.var 700) 700 (Or.inl (by decide)), Term.subst, ↓reduceIte], hPsub] at ha
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _)
      (impI (impI (impI ?_))))))
    let Δh := [App (.var 910) (.var 911) (.var 913), App (.var 910) (.var 911) (.var 912), IsWord (.var 910)]
    have hb : Prov Δh _ := allE_ge906 (lo := 711) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp
        (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)))))
      (by omega) (impE (ofDerives (Γ := Δh) ha) (weakHead (weakHead assumeHead)))
    rw [show (Form.all 711 (.all 712 (.imp (App (.var 910) (.var 710) (.var 711))
          (.imp (App (.var 910) (.var 710) (.var 712)) (.eq (.var 711) (.var 712)))))).subst 710 (.var 911) =
        .all 711 (.all 712 (.imp (App (.var 910) (.var 911) (.var 711))
          (.imp (App (.var 910) (.var 911) (.var 712)) (.eq (.var 711) (.var 712))))) by
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
        show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
        app_subst (.var 910) (.var 710) (.var 711) 710 (Or.inl (by decide)),
        app_subst (.var 910) (.var 710) (.var 712) 710 (Or.inl (by decide)), Term.subst]] at hb
    have hc := allE_ge906 (lo := 712) 711 912 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp
        (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))))
      (by omega) hb
    rw [show (Form.all 712 (.imp (App (.var 910) (.var 911) (.var 711))
          (.imp (App (.var 910) (.var 911) (.var 712)) (.eq (.var 711) (.var 712))))).subst 711 (.var 912) =
        .all 712 (.imp (App (.var 910) (.var 911) (.var 912))
          (.imp (App (.var 910) (.var 911) (.var 712)) (.eq (.var 912) (.var 712)))) by
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide,
        show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte,
        app_subst (.var 910) (.var 911) (.var 711) 711 (Or.inl (by decide)),
        app_subst (.var 910) (.var 911) (.var 712) 711 (Or.inl (by decide)), Term.subst]] at hc
    have hd := allE_ge906 (lo := 800) 712 913 _
      (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
      (by omega) hc
    rw [show (Form.imp (App (.var 910) (.var 911) (.var 912))
          (.imp (App (.var 910) (.var 911) (.var 712)) (.eq (.var 912) (.var 712)))).subst 712 (.var 913) =
        .imp (App (.var 910) (.var 911) (.var 912))
          (.imp (App (.var 910) (.var 911) (.var 913)) (.eq (.var 912) (.var 913))) by
      simp only [Form.subst, show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide,
        show (912 : Nat) ≠ 712 by decide, ↓reduceIte,
        app_subst (.var 910) (.var 911) (.var 912) 712 (Or.inl (by decide)),
        app_subst (.var 910) (.var 911) (.var 712) 712 (Or.inl (by decide)), Term.subst]] at hd
    exact impE (impE hd (weakHead assumeHead)) assumeHead
  have h0 := allE_below (lo := 800) (hi := 920) 910 xs _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)))))))
    hxs (ofDerives (Γ := Γ) hHigh)
  rw [show (Form.all 911 (.all 912 (.all 913 (.imp (IsWord (.var 910))
        (.imp (App (.var 910) (.var 911) (.var 912))
          (.imp (App (.var 910) (.var 911) (.var 913)) (.eq (.var 912) (.var 913)))))))).subst 910 xs =
      .all 911 (.all 912 (.all 913 (.imp (IsWord xs)
        (.imp (App xs (.var 911) (.var 912))
          (.imp (App xs (.var 911) (.var 913)) (.eq (.var 912) (.var 913))))))) by
    simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
      show (913 : Nat) ≠ 910 by decide, ↓reduceIte,
      isWord_subst (.var 910) 910 (Or.inr (by decide)),
      app_subst (.var 910) (.var 911) (.var 912) 910 (Or.inr (by decide)),
      app_subst (.var 910) (.var 911) (.var 913) 910 (Or.inr (by decide)), Term.subst]] at h0
  have ha := allE_below (lo := 800) (hi := 920) 911 ys _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))))))
    hys h0
  rw [show (Form.all 912 (.all 913 (.imp (IsWord xs)
        (.imp (App xs (.var 911) (.var 912))
          (.imp (App xs (.var 911) (.var 913)) (.eq (.var 912) (.var 913))))))).subst 911 ys =
      .all 912 (.all 913 (.imp (IsWord xs)
        (.imp (App xs ys (.var 912))
          (.imp (App xs ys (.var 913)) (.eq (.var 912) (.var 913)))))) by
    simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, ↓reduceIte,
      isWord_subst xs 911 (Or.inr (by decide)),
      app_subst xs (.var 911) (.var 912) 911 (Or.inr (by decide)),
      app_subst xs (.var 911) (.var 913) 911 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega))]] at ha
  have hb := allE_below (lo := 800) (hi := 920) 912 o1 _
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)))))
    ho1 ha
  rw [show (Form.all 913 (.imp (IsWord xs)
        (.imp (App xs ys (.var 912))
          (.imp (App xs ys (.var 913)) (.eq (.var 912) (.var 913)))))).subst 912 o1 =
      .all 913 (.imp (IsWord xs)
        (.imp (App xs ys o1) (.imp (App xs ys (.var 913)) (.eq o1 (.var 913))))) by
    simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, ↓reduceIte,
      isWord_subst xs 912 (Or.inr (by decide)),
      app_subst xs ys (.var 912) 912 (Or.inr (by decide)),
      app_subst xs ys (.var 913) 912 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free xs 912 o1 (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys 912 o1 (termBelow_not_mem hys (by omega))]] at hb
  have hc := allE_below (lo := 800) (hi := 920) 913 o2 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))))
    ho2 hb
  rw [show (Form.imp (IsWord xs)
        (.imp (App xs ys o1) (.imp (App xs ys (.var 913)) (.eq o1 (.var 913))))).subst 913 o2 =
      .imp (IsWord xs) (.imp (App xs ys o1) (.imp (App xs ys o2) (.eq o1 o2))) by
    simp only [Form.subst, isWord_subst xs 913 (Or.inr (by decide)),
      app_subst xs ys o1 913 (Or.inr (by decide)),
      app_subst xs ys (.var 913) 913 (Or.inr (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free xs 913 o2 (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys 913 o2 (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free o1 913 o2 (termBelow_not_mem ho1 (by omega))]] at hc
  exact impE (impE (impE hc hW) h1) h2

/-- `IsWord xs → IsWord ys → App xs ys out → IsWord out` (for ANY `TermBelow 800` terms). -/
theorem app_isWord {Γ : List Form} {xs ys out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hout : TermBelow 800 out)
    (hWx : Prov Γ (IsWord xs)) (hWy : Prov Γ (IsWord ys))
    (hApp : Prov Γ (App xs ys out)) : Prov Γ (IsWord out) := by
  let P : Form := .all 710 (.all 711 (.imp (IsWord (.var 710)) (.imp (App (.var 700) (.var 710) (.var 711)) (IsWord (.var 711)))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)))))
  have hPfree : FormBelow 701 P := by
    intro z hz
    simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨hw1 | ha | hw2, h11⟩, h10⟩
    · have := isWord_freeVars _ z hw1; simp [Term.vars] at this; omega
    · rcases app_freeVars _ _ _ z ha with h | h | h <;> simp [Term.vars] at h <;> omega
    · have := isWord_freeVars _ z hw2; simp [Term.vars] at this; omega
  have hPsub : ∀ s, P.subst 700 s =
      .all 710 (.all 711 (.imp (IsWord (.var 710)) (.imp (App s (.var 710) (.var 711)) (IsWord (.var 711))))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      isWord_subst (.var 710) 700 (Or.inl (by decide)),
      app_subst (.var 700) (.var 710) (.var 711) 700 (Or.inl (by decide)),
      isWord_subst (.var 711) 700 (Or.inl (by decide)), Term.subst]
  have hClosed : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI ?_)))
      let Δ0 := [App .zero (.var 710) (.var 711), IsWord (.var 710)]
      have heq : Prov Δ0 (.eq (.var 711) (.var 710)) :=
        app_elim_nil (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead
      exact isWord_congr (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
        (eqSymm heq) (weakHead assumeHead)
    · rw [hPsub (consT (.var 702) (.var 703))]
      have hFrC : ∀ u, 710 ≤ u → FreshInCtx u [P.subst 700 (.var 703), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (formBelow_not_mem (N := 704) (formBelow_subst (N := 704) (x := 700) (s := .var 703)
          (fun z hz => Or.inl (Nat.lt_trans (hPfree z hz) (by omega))) (termBelow_var (by omega))) (by omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrC 710 (by omega)) (allI 711 (hFrC 711 (by omega)) (impI (impI ?_)))
      let Δ := App (consT (.var 702) (.var 703)) (.var 710) (.var 711) :: IsWord (.var 710) ::
        [P.subst 700 (.var 703), IsWord (.var 703)]
      have he := app_elim_cons 712 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (assumeHead : Prov Δ _)
      have hFr12 : FreshInCtx 712 Δ :=
        freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
          (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (hFrC 712 (by omega)))
      refine exE 712 hFr12 (isWord_not_free (by simp [Term.vars])) he ?_
      let Δ2 := Form.and (.eq (.var 711) (consT (.var 702) (.var 712))) (App (.var 703) (.var 710) (.var 712)) :: Δ
      have hIH : Prov Δ2 (P.subst 700 (.var 703)) := weakHead (weakHead (weakHead assumeHead))
      rw [hPsub] at hIH
      have hIH1 := allE_self 710 _ hIH
      have hIH2 := allE_below (lo := 800) (hi := 906) 711 (.var 712) _
        (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (isWord_boundIn _)))
        (termBelow_var (by omega)) hIH1
      rw [show (Form.imp (IsWord (.var 710)) (.imp (App (.var 703) (.var 710) (.var 711)) (IsWord (.var 711)))).subst 711 (.var 712) =
          .imp (IsWord (.var 710)) (.imp (App (.var 703) (.var 710) (.var 712)) (IsWord (.var 712))) by
        simp only [Form.subst, show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide, ↓reduceIte,
          isWord_subst (.var 710) 711 (Or.inl (by decide)),
          app_subst (.var 703) (.var 710) (.var 711) 711 (Or.inl (by decide)),
          isWord_subst (.var 711) 711 (Or.inl (by decide)), Term.subst]] at hIH2
      have hW12 : Prov Δ2 (IsWord (.var 712)) := impE (impE hIH2 (weakHead (weakHead assumeHead))) (andER assumeHead)
      exact isWord_congr (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
        (termOutside_var_lt (by omega)) (eqSymm (andEL assumeHead))
        (isWord_cons (termBelow_var (by omega)) (termBelow_var (by omega)) hW12)
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912
      (.imp (IsWord (.var 910)) (.imp (IsWord (.var 911)) (.imp (App (.var 910) (.var 911) (.var 912)) (IsWord (.var 912)))))))) := by
    have h0 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) hPbound) (by omega) hClosed
    rw [show (Form.imp (IsWord (.var 700)) P).subst 700 (.var 910) = .imp (IsWord (.var 910)) (P.subst 700 (.var 910)) by
      simp only [Form.subst, isWord_subst (.var 700) 700 (Or.inl (by decide)), Term.subst, ↓reduceIte], hPsub] at h0
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    let Δh := [App (.var 910) (.var 911) (.var 912), IsWord (.var 911), IsWord (.var 910)]
    have h1 : Prov Δh _ := allE_ge906 (lo := 711) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)))))
      (by omega) (impE (ofDerives (Γ := Δh) h0) (weakHead (weakHead assumeHead)))
    rw [show (Form.all 711 (.imp (IsWord (.var 710)) (.imp (App (.var 910) (.var 710) (.var 711)) (IsWord (.var 711))))).subst 710 (.var 911) =
        .all 711 (.imp (IsWord (.var 911)) (.imp (App (.var 910) (.var 911) (.var 711)) (IsWord (.var 711)))) by
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
        isWord_subst (.var 710) 710 (Or.inl (by decide)),
        app_subst (.var 910) (.var 710) (.var 711) 710 (Or.inl (by decide)),
        isWord_subst (.var 711) 710 (Or.inl (by decide)), Term.subst]] at h1
    have h2 := allE_ge906 (lo := 800) 711 912 _
      (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (isWord_boundIn _))) (by omega) h1
    rw [show (Form.imp (IsWord (.var 911)) (.imp (App (.var 910) (.var 911) (.var 711)) (IsWord (.var 711)))).subst 711 (.var 912) =
        .imp (IsWord (.var 911)) (.imp (App (.var 910) (.var 911) (.var 912)) (IsWord (.var 912))) by
      simp only [Form.subst, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte,
        isWord_subst (.var 911) 711 (Or.inl (by decide)),
        app_subst (.var 910) (.var 911) (.var 711) 711 (Or.inl (by decide)),
        isWord_subst (.var 711) 711 (Or.inl (by decide)), Term.subst]] at h2
    exact impE (impE h2 (weakHead assumeHead)) assumeHead
  have h0 := allE_below (lo := 800) (hi := 920) 910 xs _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
            (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)))))))
    hxs (ofDerives (Γ := Γ) hHigh)
  rw [show (Form.all 911 (.all 912 (.imp (IsWord (.var 910))
        (.imp (IsWord (.var 911)) (.imp (App (.var 910) (.var 911) (.var 912)) (IsWord (.var 912))))))).subst 910 xs =
      .all 911 (.all 912 (.imp (IsWord xs)
        (.imp (IsWord (.var 911)) (.imp (App xs (.var 911) (.var 912)) (IsWord (.var 912)))))) by
    simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
      isWord_subst (.var 910) 910 (Or.inr (by decide)),
      isWord_subst (.var 911) 910 (Or.inr (by decide)),
      app_subst (.var 910) (.var 911) (.var 912) 910 (Or.inr (by decide)),
      isWord_subst (.var 912) 910 (Or.inr (by decide)), Term.subst]] at h0
  have h1 := allE_below (lo := 800) (hi := 920) 911 ys _
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
            (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))))))
    hys h0
  rw [show (Form.all 912 (.imp (IsWord xs)
        (.imp (IsWord (.var 911)) (.imp (App xs (.var 911) (.var 912)) (IsWord (.var 912)))))).subst 911 ys =
      .all 912 (.imp (IsWord xs) (.imp (IsWord ys) (.imp (App xs ys (.var 912)) (IsWord (.var 912))))) by
    simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
      isWord_subst xs 911 (Or.inr (by decide)),
      isWord_subst (.var 911) 911 (Or.inr (by decide)),
      app_subst xs (.var 911) (.var 912) 911 (Or.inr (by decide)),
      isWord_subst (.var 912) 911 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega))]] at h1
  have h2 := allE_below (lo := 800) (hi := 920) 912 out _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)))))
    hout h1
  rw [show (Form.imp (IsWord xs) (.imp (IsWord ys) (.imp (App xs ys (.var 912)) (IsWord (.var 912))))).subst 912 out =
      .imp (IsWord xs) (.imp (IsWord ys) (.imp (App xs ys out) (IsWord out))) by
    simp only [Form.subst, isWord_subst xs 912 (Or.inr (by decide)),
      isWord_subst ys 912 (Or.inr (by decide)),
      app_subst xs ys (.var 912) 912 (Or.inr (by decide)),
      isWord_subst (.var 912) 912 (Or.inr (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free xs 912 out (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys 912 out (termBelow_not_mem hys (by omega))]] at h2
  exact impE (impE (impE h2 hWx) hWy) hApp

/-- `IsWord xs → App xs 0 xs` (for ANY `TermBelow 800` term). -/
theorem app_nil_right {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs)
    (hW : Prov Γ (IsWord xs)) : Prov Γ (App xs .zero xs) := by
  let P : Form := App (.var 700) .zero (.var 700)
  have hPbound : AllBoundIn 710 906 P := allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)
  have hPfree : FormBelow 701 P := formBelow_horn appBody_valid
    (termBelow_tup3 (termBelow_var (by omega)) (termBelow_zero 701) (termBelow_var (by omega)))
  have hPsub : ∀ s, P.subst 700 s = App s .zero s := fun s => by
    simp only [P, app_subst (.var 700) .zero (.var 700) 700 (Or.inl (by decide)), Term.subst, ↓reduceIte]
  have hClosed : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]; exact app_nil (termBelow_zero 800)
    · rw [hPsub, hPsub]
      exact app_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (termBelow_var (by omega)) assumeHead
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910)) (App (.var 910) .zero (.var 910)))) := by
    have h0 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) hPbound) (by omega) hClosed
    rw [show (Form.imp (IsWord (.var 700)) P).subst 700 (.var 910) = .imp (IsWord (.var 910)) (App (.var 910) .zero (.var 910)) by
      simp only [Form.subst, isWord_subst (.var 700) 700 (Or.inl (by decide)), hPsub, Term.subst, ↓reduceIte]] at h0
    exact allI 910 (freshInCtx_nil _) h0
  have hInst := allE_below (lo := 800) (hi := 920) 910 xs _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))
    hxs (ofDerives (Γ := Γ) hHigh)
  rw [show (Form.imp (IsWord (.var 910)) (App (.var 910) .zero (.var 910))).subst 910 xs =
      .imp (IsWord xs) (App xs .zero xs) by
    simp only [Form.subst, isWord_subst (.var 910) 910 (Or.inr (by decide)),
      app_subst (.var 910) .zero (.var 910) 910 (Or.inr (by decide)), Term.subst, ↓reduceIte]] at hInst
  exact impE hInst hW

/-- Every `App xs ys out` derivation implies `IsWord xs` (for ANY `TermBelow 800` terms). -/
theorem app_left_isWord {Γ : List Form} {xs ys out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hout : TermBelow 800 out)
    (hApp : Prov Γ (App xs ys out)) : Prov Γ (IsWord xs) := by
  let P : Form := .all 710 (.all 711 (.imp (App (.var 700) (.var 710) (.var 711)) (IsWord (.var 700))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))))
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.imp (App s (.var 710) (.var 711)) (IsWord s))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      app_subst (.var 700) (.var 710) (.var 711) 700 (Or.inl (by decide)),
      isWord_subst (.var 700) 700 (Or.inl (by decide)), Term.subst]
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 701 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below hPbound (termBelow_var (by omega))) ?_
    let IH := Form.bAll 701 (.var 700) (P.subst 700 (.var 701))
    have hIHnf : ∀ u, 710 ≤ u → u ∉ IH.freeVars := fun u hu => by
      refine not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, ?_⟩)
      rw [hPsub]
      refine not_mem_freeVars_all (by
        by_cases h10 : u = 710
        · exact Or.inl h10
        · exact Or.inr (not_mem_freeVars_all (by
            by_cases h11 : u = 711
            · exact Or.inl h11
            · exact Or.inr (not_mem_freeVars_imp
                (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars, h10]) (by simp [Term.vars, h11]))
                (isWord_not_free (by simp [Term.vars]; omega))))))
    refine allI 710 (freshInCtx_cons (hIHnf 710 (by omega)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (hIHnf 711 (by omega)) (freshInCtx_nil _)) (impI ?_))
    let Δ := [App (.var 700) (.var 710) (.var 711), IH]
    have he := horn_elim appBody_valid
      (termBelow_tup3 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
      (assumeHead : Prov Δ _)
    rw [app_eval_subst] at he
    have hFr : ∀ z, 800 ≤ z → FreshInCtx z Δ ∧ z ∉ (IsWord (.var 700)).freeVars := fun z hz =>
      ⟨freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hIHnf z (by omega)) (freshInCtx_nil _)),
       isWord_not_free (by simp [Term.vars]; omega)⟩
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega)).1)
        (hFr hv0 (by omega)).2 assumeHead ?_
      let Δ0 := Form.eq (tup3 (.var 700) (.var 710) (.var 711)) (tup3 .zero (.var hv0) (.var hv0)) ::
        Form.ex hv0 (.eq (tup3 (.var 700) (.var 710) (.var 711)) (tup3 .zero (.var hv0) (.var hv0))) :: Δ
      have h0 : Prov Δ0 (.eq .zero (.var 700)) := eqSymm (andEL (tup3_inj (assumeHead : Prov Δ0 _)))
      exact isWord_congr (termOutside_zero _ _) (termOutside_var_lt (by omega)) h0 isWord_nil
    · let exB := Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (tup3 (.var 700) (.var 710) (.var 711))
                   (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
              (App (.var hv1) (.var hv2) (.var hv3))))))
      refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega)).1)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega)).1)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega)).1)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hFr hv3 (by omega)).1)
        (hFr hv0 (by omega)).2 (hFr hv1 (by omega)).2 (hFr hv2 (by omega)).2 (hFr hv3 (by omega)).2
        assumeHead ?_
      -- Alias `hv1` → `702`, `hv3` → `703` so we can instantiate strong IH at `702 < 700`!
      let bodyF := Form.and (.eq (tup3 (.var 700) (.var 710) (.var 711))
          (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (consT (.var hv0) (.var hv3))))
        (App (.var hv1) (.var hv2) (.var hv3))
      have hFrU : ∀ u, 702 ≤ u → u < 710 → FreshInCtx u (bodyF :: exB :: Δ) := fun u h1 h2 => by
        have hBF : u ∉ bodyF.freeVars := not_mem_freeVars_and
          (not_mem_freeVars_eq_pair
            (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_tup3_vars (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (by simp [Term.vars]; omega) (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        have hIHu : u ∉ IH.freeVars := by
          refine not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, ?_⟩)
          rw [hPsub]
          refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
            (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (isWord_not_free (by simp [Term.vars]; omega))))))
        exact freshInCtx_cons hBF
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hBF))))))))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons hIHu (freshInCtx_nil _))))
      refine exE 702 (hFrU 702 (by omega) (by omega)) (isWord_not_free (by simp [Term.vars]))
        (ex_eq_var 702 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 703 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrU 703 (by omega) (by omega)))
        (isWord_not_free (by simp [Term.vars])) (ex_eq_var 703 (.var hv1) (by simp [Term.vars])) ?_
      refine exE 704 (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrU 704 (by omega) (by omega))))
        (isWord_not_free (by simp [Term.vars])) (ex_eq_var 704 (.var hv3) (by simp [Term.vars])) ?_
      let Δc := Form.eq (.var 704) (.var hv3) :: Form.eq (.var 703) (.var hv1) :: Form.eq (.var 702) (.var hv0) :: bodyF :: exB :: Δ
      have he4 : Prov Δc (.eq (.var 704) (.var hv3)) := assumeHead
      have he3 : Prov Δc (.eq (.var 703) (.var hv1)) := weakHead assumeHead
      have he2 : Prov Δc (.eq (.var 702) (.var hv0)) := weakHead (weakHead assumeHead)
      have hB : Prov Δc bodyF := weakHead (weakHead (weakHead assumeHead))
      have hIHc : Prov Δc IH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hi := tup3_inj (andEL hB)
      have hEqCons : Prov Δc (.eq (.var 700) (consT (.var 702) (.var 703))) :=
        eqTrans (andEL hi) (cons_congr (eqSymm he2) (eqSymm he3))
      have hEqY : Prov Δc (.eq (.var hv2) (.var 710)) := eqSymm (andEL (andER hi))
      have hApp3 : Prov Δc (App (.var 703) (.var 710) (.var 704)) :=
        app_congr (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (eqSymm he3) hEqY (eqSymm he4) (andER hB)
      have hLt : Prov Δc (.lt (.var 703) (.var 700)) :=
        ltRwR (.var 703) (eqSymm hEqCons) (cons_tail_lt (.var 702) (.var 703))
      have hIH1 := bAllE 701 (.var 700) (.var 703) (P.subst 700 (.var 701)) (by simp [Term.vars])
        (safe_of_boundIn_below (lo := 710) (hi := 906) (by
          rw [hPsub]
          exact allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
              (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))))) (termBelow_var (by omega)))
        hIHc hLt
      rw [hPsub, show (Form.all 710 (.all 711 (.imp (App (.var 701) (.var 710) (.var 711)) (IsWord (.var 701))))).subst 701 (.var 703) =
          .all 710 (.all 711 (.imp (App (.var 703) (.var 710) (.var 711)) (IsWord (.var 703)))) by
        simp only [Form.subst, show (710 : Nat) ≠ 701 by decide, show (711 : Nat) ≠ 701 by decide, ↓reduceIte,
          app_subst (.var 701) (.var 710) (.var 711) 701 (Or.inl (by decide)),
          isWord_subst (.var 701) 701 (Or.inl (by decide)), Term.subst]] at hIH1
      have hIH2 := allE_self 710 _ hIH1
      have hIH3 := allE_below (lo := 800) (hi := 906) 711 (.var 704) _
        (allBoundIn_imp (app_boundIn _ _ _) (isWord_boundIn _)) (termBelow_var (by omega)) hIH2
      rw [show (Form.imp (App (.var 703) (.var 710) (.var 711)) (IsWord (.var 703))).subst 711 (.var 704) =
          .imp (App (.var 703) (.var 710) (.var 704)) (IsWord (.var 703)) by
        simp only [Form.subst, show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide, ↓reduceIte,
          app_subst (.var 703) (.var 710) (.var 711) 711 (Or.inl (by decide)),
          isWord_subst (.var 703) 711 (Or.inl (by decide)), Term.subst]] at hIH3
      have hW3 : Prov Δc (IsWord (.var 703)) := impE hIH3 hApp3
      exact isWord_congr (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
        (termOutside_var_lt (by omega)) (eqSymm hEqCons)
        (isWord_cons (termBelow_var (by omega)) (termBelow_var (by omega)) hW3)
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.imp (App (.var 910) (.var 911) (.var 912)) (IsWord (.var 910)))))) := by
    have h0 := allE_ge906 (lo := 710) 700 910 P hPbound (by omega) hClosed
    rw [hPsub] at h0
    have h1 := allE_ge906 (lo := 711) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp
        (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)))) (by omega) h0
    rw [show (Form.all 711 (.imp (App (.var 910) (.var 710) (.var 711)) (IsWord (.var 910)))).subst 710 (.var 911) =
        .all 711 (.imp (App (.var 910) (.var 911) (.var 711)) (IsWord (.var 910))) by
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
        app_subst (.var 910) (.var 710) (.var 711) 710 (Or.inl (by decide)),
        isWord_subst (.var 910) 710 (Or.inl (by decide)), Term.subst]] at h1
    have h2 := allE_ge906 (lo := 800) 711 912 _
      (allBoundIn_imp (app_boundIn _ _ _) (isWord_boundIn _)) (by omega) h1
    rw [show (Form.imp (App (.var 910) (.var 911) (.var 711)) (IsWord (.var 910))).subst 711 (.var 912) =
        .imp (App (.var 910) (.var 911) (.var 912)) (IsWord (.var 910)) by
      simp only [Form.subst, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte,
        app_subst (.var 910) (.var 911) (.var 711) 711 (Or.inl (by decide)),
        isWord_subst (.var 910) 711 (Or.inl (by decide)), Term.subst]] at h2
    exact allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) h2))
  have h0 := allE_below (lo := 800) (hi := 920) 910 xs _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)))))
    hxs (ofDerives (Γ := Γ) hHigh)
  rw [show (Form.all 911 (.all 912 (.imp (App (.var 910) (.var 911) (.var 912)) (IsWord (.var 910))))).subst 910 xs =
      .all 911 (.all 912 (.imp (App xs (.var 911) (.var 912)) (IsWord xs))) by
    simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
      app_subst (.var 910) (.var 911) (.var 912) 910 (Or.inr (by decide)),
      isWord_subst (.var 910) 910 (Or.inr (by decide)), Term.subst]] at h0
  have h1 := allE_below (lo := 800) (hi := 920) 911 ys _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp
      (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
      (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))))
    hys h0
  rw [show (Form.all 912 (.imp (App xs (.var 911) (.var 912)) (IsWord xs))).subst 911 ys =
      .all 912 (.imp (App xs ys (.var 912)) (IsWord xs)) by
    simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
      app_subst xs (.var 911) (.var 912) 911 (Or.inr (by decide)),
      isWord_subst xs 911 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega))]] at h1
  have h2 := allE_below (lo := 800) (hi := 920) 912 out _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
      (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))) hout h1
  rw [show (Form.imp (App xs ys (.var 912)) (IsWord xs)).subst 912 out = .imp (App xs ys out) (IsWord xs) by
    simp only [Form.subst, app_subst xs ys (.var 912) 912 (Or.inr (by decide)),
      isWord_subst xs 912 (Or.inr (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free xs 912 out (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys 912 out (termBelow_not_mem hys (by omega))]] at h2
  exact impE h2 hApp

/-- Uniqueness of `App` for ANY `TermBelow 800` terms without requiring `IsWord xs`. -/
theorem app_unique' {Γ : List Form} {xs ys o1 o2 : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (App xs ys o1)) (h2 : Prov Γ (App xs ys o2)) : Prov Γ (.eq o1 o2) :=
  app_unique hxs hys ho1 ho2 (app_left_isWord hxs hys ho1 h1) h1 h2

/-- `App xs ys 0 → xs = 0 ∧ ys = 0`. -/
theorem app_eq_nil {Γ : List Form} {xs ys : Term}
    (hxs : TermBelow 700 xs) (hys : TermBelow 700 ys)
    (hApp : Prov Γ (App xs ys .zero)) : Prov Γ (.and (.eq xs .zero) (.eq ys .zero)) := by
  have hClosed : Prov [] (.imp (App xs ys .zero) (.and (.eq xs .zero) (.eq ys .zero))) := by
    refine impI ?_
    let Δ := [App xs ys .zero]
    have hW : Prov Δ (IsWord xs) := app_left_isWord (termBelow_mono (by omega) hxs) (termBelow_mono (by omega) hys) (termBelow_zero 800) assumeHead
    have hFr : ∀ u, 700 ≤ u → FreshInCtx u Δ ∧ u ∉ (Form.and (.eq xs .zero) (.eq ys .zero)).freeVars := fun u hu =>
      ⟨freshInCtx_cons (app_not_free (termBelow_not_mem hxs hu) (termBelow_not_mem hys hu) (by simp [Term.vars])) (freshInCtx_nil _),
       not_mem_freeVars_and (not_mem_freeVars_eq_pair (termBelow_not_mem hxs hu) (by simp [Term.vars]))
         (not_mem_freeVars_eq_pair (termBelow_not_mem hys hu) (by simp [Term.vars]))⟩
    refine isWord_cases 700 701 (by omega) (by omega) (by decide) (termBelow_mono (by omega) hxs)
      (termBelow_not_mem hxs (by omega)) (termBelow_not_mem hxs (by omega))
      (hFr 700 (by omega)).1 (hFr 701 (by omega)).1 (hFr 700 (by omega)).2 (hFr 701 (by omega)).2 hW ?_ ?_
    · have hApp0 : Prov (.eq xs .zero :: Δ) (App .zero ys .zero) :=
        app_congr (termOutside_of_below (termBelow_mono (by omega) hxs))
          (termOutside_of_below (termBelow_mono (by omega) hys)) (termOutside_zero _ _)
          (termOutside_zero _ _) (termOutside_of_below (termBelow_mono (by omega) hys)) (termOutside_zero _ _)
          assumeHead (eqRefl ys) (eqRefl .zero) (weakHead assumeHead)
      exact andI assumeHead (eqSymm (app_elim_nil (termBelow_mono (by omega) hys) (termBelow_zero 800) hApp0))
    · let Δc := Form.and (.eq xs (consT (.var 700) (.var 701))) (IsWord (.var 701)) :: Δ
      have hAppC : Prov Δc (App (consT (.var 700) (.var 701)) ys .zero) :=
        app_congr (termOutside_of_below (termBelow_mono (by omega) hxs))
          (termOutside_of_below (termBelow_mono (by omega) hys)) (termOutside_zero _ _)
          (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
          (termOutside_of_below (termBelow_mono (by omega) hys)) (termOutside_zero _ _)
          (andEL assumeHead) (eqRefl ys) (eqRefl .zero) (weakHead assumeHead)
      have hEx := app_elim_cons 702 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_mono (by omega) hys) (termBelow_zero 800)
        (by simp [Term.vars]) (by simp [Term.vars]) (termBelow_not_mem hys (by omega)) (by simp [Term.vars]) hAppC
      have hFr2 : FreshInCtx 702 Δc :=
        freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (termBelow_not_mem hxs (by omega))
            (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])))
          (isWord_not_free (by simp [Term.vars]))) (hFr 702 (by omega)).1
      refine exE 702 hFr2 (hFr 702 (by omega)).2 hEx ?_
      exact negE (cons_ne_zero (.var 700) (.var 702)) (eqSymm (andEL assumeHead))
  exact impE (ofDerives hClosed) hApp

/-- Associativity of `App`: `App xs ys xy → App xy zs xyz → App ys zs yz → App xs yz xyz`. -/
theorem app_assoc {Γ : List Form} {xs ys zs xy yz xyz : Term}
    (hxs : TermBelow 700 xs) (hys : TermBelow 700 ys) (hzs : TermBelow 700 zs)
    (hxy : TermBelow 700 xy) (hyz : TermBelow 700 yz) (hxyz : TermBelow 700 xyz)
    (h1 : Prov Γ (App xs ys xy)) (h2 : Prov Γ (App xy zs xyz)) (h3 : Prov Γ (App ys zs yz)) :
    Prov Γ (App xs yz xyz) := by
  let P : Form := .all 710 (.all 711
    (.imp (App (.var 700) ys (.var 710))
      (.imp (App (.var 710) zs (.var 711)) (App (.var 700) yz (.var 711)))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))))
  have hPfree : FormBelow 701 P := by
    intro z hz
    simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨ha | hb | hc, h11⟩, h10⟩
    · rcases app_freeVars _ _ _ z ha with h | h | h
      · simp [Term.vars] at h; omega
      · exact Nat.lt_trans (hys z h) (by omega)
      · simp [Term.vars] at h; omega
    · rcases app_freeVars _ _ _ z hb with h | h | h
      · simp [Term.vars] at h; omega
      · exact Nat.lt_trans (hzs z h) (by omega)
      · simp [Term.vars] at h; omega
    · rcases app_freeVars _ _ _ z hc with h | h | h
      · simp [Term.vars] at h; omega
      · exact Nat.lt_trans (hyz z h) (by omega)
      · simp [Term.vars] at h; omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711
      (.imp (App s ys (.var 710)) (.imp (App (.var 710) zs (.var 711)) (App s yz (.var 711))))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      app_subst (.var 700) ys (.var 710) 700 (Or.inl (by decide)),
      app_subst (.var 710) zs (.var 711) 700 (Or.inl (by decide)),
      app_subst (.var 700) yz (.var 711) 700 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free ys 700 s (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free zs 700 s (termBelow_not_mem hzs (by omega)),
      term_subst_of_not_free yz 700 s (termBelow_not_mem hyz (by omega))]
  have hBase : Prov [App ys zs yz] (P.subst 700 .zero) := by
    rw [hPsub]
    have hFr : ∀ u, 710 ≤ u → FreshInCtx u [App ys zs yz] := fun u hu =>
      freshInCtx_cons (app_not_free (termBelow_not_mem hys (by omega)) (termBelow_not_mem hzs (by omega))
        (termBelow_not_mem hyz (by omega))) (freshInCtx_nil _)
    refine allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (impI (impI ?_)))
    let Δ0 := [App (.var 710) zs (.var 711), App .zero ys (.var 710), App ys zs yz]
    have he10 : Prov Δ0 (.eq (.var 710) ys) :=
      app_elim_nil (termBelow_mono (by omega) hys) (termBelow_var (by omega)) (weakHead assumeHead)
    have hYzs : Prov Δ0 (App ys zs (.var 711)) :=
      app_congr (termOutside_var_lt (by omega)) (termOutside_of_below (termBelow_mono (by omega) hzs))
        (termOutside_var_lt (by omega)) (termOutside_of_below (termBelow_mono (by omega) hys))
        (termOutside_of_below (termBelow_mono (by omega) hzs)) (termOutside_var_lt (by omega))
        he10 (eqRefl zs) (eqRefl (.var 711)) assumeHead
    have hEqYz : Prov Δ0 (.eq yz (.var 711)) :=
      app_unique' (termBelow_mono (by omega) hys) (termBelow_mono (by omega) hzs)
        (termBelow_mono (by omega) hyz) (termBelow_var (by omega)) (weakHead (weakHead assumeHead)) hYzs
    exact app_congr (termOutside_zero _ _) (termOutside_of_below (termBelow_mono (by omega) hyz))
      (termOutside_of_below (termBelow_mono (by omega) hyz)) (termOutside_zero _ _)
      (termOutside_of_below (termBelow_mono (by omega) hyz)) (termOutside_var_lt (by omega))
      (eqRefl .zero) (eqRefl yz) hEqYz (app_nil (termBelow_mono (by omega) hyz))
  have hStep : Prov (P.subst 700 (.var 703) :: IsWord (.var 703) :: [App ys zs yz])
      (P.subst 700 (consT (.var 702) (.var 703))) := by
    rw [hPsub (consT (.var 702) (.var 703))]
    have hFrC : ∀ u, 710 ≤ u → FreshInCtx u [P.subst 700 (.var 703), IsWord (.var 703), App ys zs yz] := fun u hu =>
      freshInCtx_cons (formBelow_not_mem (N := 704) (formBelow_subst (N := 704) (x := 700) (s := .var 703)
        (fun z hz => Or.inl (Nat.lt_trans (hPfree z hz) (by omega))) (termBelow_var (by omega))) (by omega))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (termBelow_not_mem hys (by omega)) (termBelow_not_mem hzs (by omega))
            (termBelow_not_mem hyz (by omega))) (freshInCtx_nil _)))
    refine allI 710 (hFrC 710 (by omega)) (allI 711 (hFrC 711 (by omega)) (impI (impI ?_)))
    let Δ := App (.var 710) zs (.var 711) :: App (consT (.var 702) (.var 703)) ys (.var 710) ::
      P.subst 700 (.var 703) :: IsWord (.var 703) :: [App ys zs yz]
    have he1 := app_elim_cons 712 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_mono (by omega) hys) (termBelow_var (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (termBelow_not_mem hys (by omega)) (by simp [Term.vars])
      (weakHead assumeHead : Prov Δ _)
    have hFr12 : FreshInCtx 712 Δ :=
      freshInCtx_cons (app_not_free (by simp [Term.vars]) (termBelow_not_mem hzs (by omega)) (by simp [Term.vars]))
        (freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
          (termBelow_not_mem hys (by omega)) (by simp [Term.vars])) (hFrC 712 (by omega)))
    refine exE 712 hFr12 (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
      (termBelow_not_mem hyz (by omega)) (by simp [Term.vars])) he1 ?_
    let Δ1 := Form.and (.eq (.var 710) (consT (.var 702) (.var 712))) (App (.var 703) ys (.var 712)) :: Δ
    have hAppC : Prov Δ1 (App (consT (.var 702) (.var 712)) zs (.var 711)) :=
      app_congr (termOutside_var_lt (by omega)) (termOutside_of_below (termBelow_mono (by omega) hzs))
        (termOutside_var_lt (by omega))
        (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
        (termOutside_of_below (termBelow_mono (by omega) hzs)) (termOutside_var_lt (by omega))
        (andEL assumeHead) (eqRefl zs) (eqRefl (.var 711)) (weakHead assumeHead)
    have he2 := app_elim_cons 713 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_mono (by omega) hzs) (termBelow_var (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (termBelow_not_mem hzs (by omega)) (by simp [Term.vars]) hAppC
    have hFr13 : FreshInCtx 713 Δ1 :=
      freshInCtx_cons (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])))
        (app_not_free (by simp [Term.vars]) (termBelow_not_mem hys (by omega)) (by simp [Term.vars])))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]) (termBelow_not_mem hzs (by omega)) (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
            (termBelow_not_mem hys (by omega)) (by simp [Term.vars])) (hFrC 713 (by omega))))
    refine exE 713 hFr13 (app_not_free (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
      (termBelow_not_mem hyz (by omega)) (by simp [Term.vars])) he2 ?_
    let Δ2 := Form.and (.eq (.var 711) (consT (.var 702) (.var 713))) (App (.var 712) zs (.var 713)) :: Δ1
    have hIH : Prov Δ2 (P.subst 700 (.var 703)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    rw [hPsub] at hIH
    have hIH1 := allE 710 (.var 712) _
      (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; subst hm
        simp only [boundVars, List.mem_cons, List.mem_append] at hy
        rcases hy with h0 | h1 | h2 | h3
        · omega
        · have := app_boundIn (.var 703) ys (.var 710) 712 h1; omega
        · have := app_boundIn (.var 710) zs (.var 711) 712 h2; omega
        · have := app_boundIn (.var 703) yz (.var 711) 712 h3; omega) hIH
    rw [show (Form.all 711 (.imp (App (.var 703) ys (.var 710))
          (.imp (App (.var 710) zs (.var 711)) (App (.var 703) yz (.var 711))))).subst 710 (.var 712) =
        .all 711 (.imp (App (.var 703) ys (.var 712))
          (.imp (App (.var 712) zs (.var 711)) (App (.var 703) yz (.var 711)))) by
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (703 : Nat) ≠ 710 by decide, ↓reduceIte,
        app_subst (.var 703) ys (.var 710) 710 (Or.inl (by decide)),
        app_subst (.var 710) zs (.var 711) 710 (Or.inl (by decide)),
        app_subst (.var 703) yz (.var 711) 710 (Or.inl (by decide)), Term.subst,
        term_subst_of_not_free ys 710 (.var 712) (termBelow_not_mem hys (by omega)),
        term_subst_of_not_free zs 710 (.var 712) (termBelow_not_mem hzs (by omega)),
        term_subst_of_not_free yz 710 (.var 712) (termBelow_not_mem hyz (by omega))]] at hIH1
    have hIH2 := allE_below (lo := 800) (hi := 906) 711 (.var 713) _
      (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (app_boundIn _ _ _)))
      (termBelow_var (by omega)) hIH1
    rw [show (Form.imp (App (.var 703) ys (.var 712))
          (.imp (App (.var 712) zs (.var 711)) (App (.var 703) yz (.var 711)))).subst 711 (.var 713) =
        .imp (App (.var 703) ys (.var 712))
          (.imp (App (.var 712) zs (.var 713)) (App (.var 703) yz (.var 713))) by
      simp only [Form.subst, show (703 : Nat) ≠ 711 by decide, show (712 : Nat) ≠ 711 by decide, ↓reduceIte,
        app_subst (.var 703) ys (.var 712) 711 (Or.inl (by decide)),
        app_subst (.var 712) zs (.var 711) 711 (Or.inl (by decide)),
        app_subst (.var 703) yz (.var 711) 711 (Or.inl (by decide)), Term.subst,
        term_subst_of_not_free ys 711 (.var 713) (termBelow_not_mem hys (by omega)),
        term_subst_of_not_free zs 711 (.var 713) (termBelow_not_mem hzs (by omega)),
        term_subst_of_not_free yz 711 (.var 713) (termBelow_not_mem hyz (by omega))]] at hIH2
    have hTail : Prov Δ2 (App (.var 703) yz (.var 713)) :=
      impE (impE hIH2 (andER (weakHead assumeHead))) (andER assumeHead)
    exact app_congr
      (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
      (termOutside_of_below (termBelow_mono (by omega) hyz))
      (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
      (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
      (termOutside_of_below (termBelow_mono (by omega) hyz))
      (termOutside_var_lt (by omega))
      (eqRefl _) (eqRefl yz) (eqSymm (andEL assumeHead))
      (app_cons (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_mono (by omega) hyz) (termBelow_var (by omega)) hTail)
  have hW : Prov Γ (IsWord xs) := app_left_isWord (termBelow_mono (by omega) hxs)
    (termBelow_mono (by omega) hys) (termBelow_mono (by omega) hxy) h1
  have hMain := word_ind_term P
    (ctxBelow_cons (formBelow_horn isWordBody_valid hxs)
      (ctxBelow_cons (formBelow_horn appBody_valid (termBelow_tup3 hys hzs hyz)) (ctxBelow_nil 700)))
    hxs hPbound hPfree (assumeHead : Prov [IsWord xs, App ys zs yz] _)
    (weakHead hBase) (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2))) hStep)
  have hLift : Prov Γ (P.subst 700 xs) :=
    cut hW (cut (weakHead h3) (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · have heq := List.mem_singleton.mp hf1; subst heq; exact List.mem_cons_self) hMain))
  rw [hPsub] at hLift
  have ha := allE_below (lo := 711) (hi := 906) 710 xy _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp
      (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))))
    (termBelow_mono (by omega) hxy) hLift
  rw [show (Form.all 711 (.imp (App xs ys (.var 710))
        (.imp (App (.var 710) zs (.var 711)) (App xs yz (.var 711))))).subst 710 xy =
      .all 711 (.imp (App xs ys xy) (.imp (App xy zs (.var 711)) (App xs yz (.var 711)))) by
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte,
      app_subst xs ys (.var 710) 710 (Or.inl (by decide)),
      app_subst (.var 710) zs (.var 711) 710 (Or.inl (by decide)),
      app_subst xs yz (.var 711) 710 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free xs 710 xy (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys 710 xy (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free zs 710 xy (termBelow_not_mem hzs (by omega)),
      term_subst_of_not_free yz 710 xy (termBelow_not_mem hyz (by omega))]] at ha
  have hb := allE_below (lo := 800) (hi := 906) 711 xyz _
    (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (app_boundIn _ _ _)))
    (termBelow_mono (by omega) hxyz) ha
  rw [show (Form.imp (App xs ys xy) (.imp (App xy zs (.var 711)) (App xs yz (.var 711)))).subst 711 xyz =
      .imp (App xs ys xy) (.imp (App xy zs xyz) (App xs yz xyz)) by
    simp only [Form.subst,
      app_subst xs ys xy 711 (Or.inl (by decide)),
      app_subst xy zs (.var 711) 711 (Or.inl (by decide)),
      app_subst xs yz (.var 711) 711 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free xs 711 xyz (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free ys 711 xyz (termBelow_not_mem hys (by omega)),
      term_subst_of_not_free zs 711 xyz (termBelow_not_mem hzs (by omega)),
      term_subst_of_not_free xy 711 xyz (termBelow_not_mem hxy (by omega)),
      term_subst_of_not_free yz 711 xyz (termBelow_not_mem hyz (by omega))]] at hb
  exact impE (impE hb h1) h2

/-- Lift `app_eq_nil` to arbitrary `TermBelow 800` terms via high-variable bounce `690..691 → 910..911`. -/
theorem app_eq_nil_800 {Γ : List Form} {xs ys : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hApp : Prov Γ (App xs ys .zero)) : Prov Γ (.and (.eq xs .zero) (.eq ys .zero)) := by
  have hClosed : Prov [] (.all 690 (.all 691 (.imp (App (.var 690) (.var 691) .zero) (.and (.eq (.var 690) .zero) (.eq (.var 691) .zero))))) :=
    allI 690 (freshInCtx_nil _) (allI 691 (freshInCtx_nil _) (impI
      (app_eq_nil (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)))
  have h1 := allE_ge906 (lo := 691) 690 910 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))) (by omega) hClosed
  rw [show (Form.all 691 (.imp (App (.var 690) (.var 691) .zero) (.and (.eq (.var 690) .zero) (.eq (.var 691) .zero)))).subst 690 (.var 910) =
      .all 691 (.imp (App (.var 910) (.var 691) .zero) (.and (.eq (.var 910) .zero) (.eq (.var 691) .zero))) by
    simp only [Form.and, Form.subst, show (691 : Nat) ≠ 690 by decide, ↓reduceIte,
      app_subst (.var 690) (.var 691) .zero 690 (Or.inl (by decide)), Term.subst]] at h1
  have h2 := allE_ge906 (lo := 800) 691 911 _
    (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))) (by omega) h1
  rw [show (Form.imp (App (.var 910) (.var 691) .zero) (.and (.eq (.var 910) .zero) (.eq (.var 691) .zero))).subst 691 (.var 911) =
      .imp (App (.var 910) (.var 911) .zero) (.and (.eq (.var 910) .zero) (.eq (.var 911) .zero)) by
    simp only [Form.and, Form.subst, show (910 : Nat) ≠ 691 by decide, ↓reduceIte,
      app_subst (.var 910) (.var 691) .zero 691 (Or.inl (by decide)), Term.subst]] at h2
  have hHigh : Prov [] (.all 910 (.all 911 (.imp (App (.var 910) (.var 911) .zero) (.and (.eq (.var 910) .zero) (.eq (.var 911) .zero))))) :=
    allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) h2)
  have ha := allE_below (lo := 800) (hi := 920) 910 xs _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))) hxs (ofDerives (Γ := Γ) hHigh)
  rw [show (Form.all 911 (.imp (App (.var 910) (.var 911) .zero) (.and (.eq (.var 910) .zero) (.eq (.var 911) .zero)))).subst 910 xs =
      .all 911 (.imp (App xs (.var 911) .zero) (.and (.eq xs .zero) (.eq (.var 911) .zero))) by
    simp only [Form.and, Form.subst, show (911 : Nat) ≠ 910 by decide, ↓reduceIte,
      app_subst (.var 910) (.var 911) .zero 910 (Or.inr (by decide)), Term.subst]] at ha
  have hb := allE_below (lo := 800) (hi := 920) 911 ys _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))) hys ha
  rw [show (Form.imp (App xs (.var 911) .zero) (.and (.eq xs .zero) (.eq (.var 911) .zero))).subst 911 ys =
      .imp (App xs ys .zero) (.and (.eq xs .zero) (.eq ys .zero)) by
    simp only [Form.and, Form.subst, app_subst xs (.var 911) .zero 911 (Or.inr (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega))]] at hb
  exact impE hb hApp

/-- Lift `app_assoc` to arbitrary `TermBelow 800` terms via `690..695 → 910..915`. -/
theorem app_assoc_800 {Γ : List Form} {xs ys zs xy yz xyz : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hzs : TermBelow 800 zs)
    (hxy : TermBelow 800 xy) (hyz : TermBelow 800 yz) (hxyz : TermBelow 800 xyz)
    (h1 : Prov Γ (App xs ys xy)) (h2 : Prov Γ (App xy zs xyz)) (h3 : Prov Γ (App ys zs yz)) :
    Prov Γ (App xs yz xyz) := by
  let core (a b c ab bc abc : Term) : Form :=
    .imp (App a b ab) (.imp (App ab c abc) (.imp (App b c bc) (App a bc abc)))
  have hClosed : Prov [] (.all 690 (.all 691 (.all 692 (.all 693 (.all 694 (.all 695
      (core (.var 690) (.var 691) (.var 692) (.var 693) (.var 694) (.var 695)))))))) :=
    allI 690 (freshInCtx_nil _) (allI 691 (freshInCtx_nil _) (allI 692 (freshInCtx_nil _)
      (allI 693 (freshInCtx_nil _) (allI 694 (freshInCtx_nil _) (allI 695 (freshInCtx_nil _)
        (impI (impI (impI (app_assoc
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)))))))))
  have hcoreB : ∀ lo hi a b c ab bc abc, lo ≤ 800 → 906 ≤ hi → AllBoundIn lo hi (core a b c ab bc abc) :=
    fun _ _ _ _ _ _ _ _ h1 h2 => allBoundIn_imp (allBoundIn_mono h1 h2 (app_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono h1 h2 (app_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono h1 h2 (app_boundIn _ _ _)) (allBoundIn_mono h1 h2 (app_boundIn _ _ _))))
  have hcoreS : ∀ a b c ab bc abc x (hx : x < 900 ∨ 906 ≤ x) s,
      (core a b c ab bc abc).subst x s =
      core (a.subst x s) (b.subst x s) (c.subst x s) (ab.subst x s) (bc.subst x s) (abc.subst x s) :=
    fun _ _ _ _ _ _ _ hx _ => by
      simp only [core, Form.subst, app_subst _ _ _ _ hx]
  have e0 := allE_ge906 (lo := 691) 690 910 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega))))))) (by omega) hClosed
  simp only [Form.subst, show (691 : Nat) ≠ 690 by decide, show (692 : Nat) ≠ 690 by decide,
    show (693 : Nat) ≠ 690 by decide, show (694 : Nat) ≠ 690 by decide, show (695 : Nat) ≠ 690 by decide,
    ↓reduceIte, hcoreS _ _ _ _ _ _ 690 (Or.inl (by decide)), Term.subst] at e0
  have e1 := allE_ge906 (lo := 692) 691 911 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega)))))) (by omega) e0
  simp only [Form.subst, show (692 : Nat) ≠ 691 by decide, show (693 : Nat) ≠ 691 by decide,
    show (694 : Nat) ≠ 691 by decide, show (695 : Nat) ≠ 691 by decide, show (910 : Nat) ≠ 691 by decide,
    ↓reduceIte, hcoreS _ _ _ _ _ _ 691 (Or.inl (by decide)), Term.subst] at e1
  have e2 := allE_ge906 (lo := 693) 692 912 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega))))) (by omega) e1
  simp only [Form.subst, show (693 : Nat) ≠ 692 by decide, show (694 : Nat) ≠ 692 by decide,
    show (695 : Nat) ≠ 692 by decide, show (910 : Nat) ≠ 692 by decide, show (911 : Nat) ≠ 692 by decide,
    ↓reduceIte, hcoreS _ _ _ _ _ _ 692 (Or.inl (by decide)), Term.subst] at e2
  have e3 := allE_ge906 (lo := 694) 693 913 _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega)))) (by omega) e2
  simp only [Form.subst, show (694 : Nat) ≠ 693 by decide, show (695 : Nat) ≠ 693 by decide,
    show (910 : Nat) ≠ 693 by decide, show (911 : Nat) ≠ 693 by decide, show (912 : Nat) ≠ 693 by decide,
    ↓reduceIte, hcoreS _ _ _ _ _ _ 693 (Or.inl (by decide)), Term.subst] at e3
  have e4 := allE_ge906 (lo := 695) 694 914 _ (allBoundIn_all (by omega) (by omega)
    (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega))) (by omega) e3
  simp only [Form.subst, show (695 : Nat) ≠ 694 by decide, show (910 : Nat) ≠ 694 by decide,
    show (911 : Nat) ≠ 694 by decide, show (912 : Nat) ≠ 694 by decide, show (913 : Nat) ≠ 694 by decide,
    ↓reduceIte, hcoreS _ _ _ _ _ _ 694 (Or.inl (by decide)), Term.subst] at e4
  have e5 := allE_ge906 (lo := 800) 695 915 _ (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega)) (by omega) e4
  simp only [hcoreS _ _ _ _ _ _ 695 (Or.inl (by decide)), Term.subst,
    show (910 : Nat) ≠ 695 by decide, show (911 : Nat) ≠ 695 by decide, show (912 : Nat) ≠ 695 by decide,
    show (913 : Nat) ≠ 695 by decide, show (914 : Nat) ≠ 695 by decide, ↓reduceIte] at e5
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 (.all 915
      (core (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915)))))))) :=
    allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _)
      (allI 913 (freshInCtx_nil _) (allI 914 (freshInCtx_nil _) (allI 915 (freshInCtx_nil _) e5)))))
  have i0 := allE_below (lo := 800) (hi := 920) 910 xs _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega))))))) hxs (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide,
    ↓reduceIte, hcoreS _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i0
  have i1 := allE_below (lo := 800) (hi := 920) 911 ys _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega)))))) hys i0
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, show (915 : Nat) ≠ 911 by decide, ↓reduceIte,
    hcoreS _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega))] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 912 zs _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega))))) hzs i1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide,
    show (915 : Nat) ≠ 912 by decide, ↓reduceIte, hcoreS _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free xs 912 zs (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 912 zs (termBelow_not_mem hys (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 913 xy _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega)))) hxy i2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, ↓reduceIte,
    hcoreS _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free xs 913 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 913 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free zs 913 xy (termBelow_not_mem hzs (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 914 yz _ (allBoundIn_all (by omega) (by omega)
    (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega))) hyz i3
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, ↓reduceIte,
    hcoreS _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free xs 914 yz (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 914 yz (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free zs 914 yz (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free xy 914 yz (termBelow_not_mem hxy (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 920) 915 xyz _ (hcoreB _ _ _ _ _ _ _ _ (by omega) (by omega)) hxyz i4
  simp only [hcoreS _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs 915 xyz (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 915 xyz (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free zs 915 xyz (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free xy 915 xyz (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free yz 915 xyz (termBelow_not_mem hyz (by omega))] at i5
  exact impE (impE (impE i5 h1) h2) h3

/-- `App xs (consT a 0) w → App ys (consT b 0) w → xs = ys ∧ a = b` (for ANY `TermBelow 800`). -/
theorem app_snoc_inj {Γ : List Form} {xs ys a b w : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (ha : TermBelow 800 a)
    (hb : TermBelow 800 b) (hw : TermBelow 800 w)
    (h1 : Prov Γ (App xs (consT a .zero) w)) (h2 : Prov Γ (App ys (consT b .zero) w)) :
    Prov Γ (.and (.eq xs ys) (.eq a b)) := by
  let P : Form := .all 710 (.all 711 (.all 712 (.all 713
    (.imp (App (.var 700) (consT (.var 711) .zero) (.var 713))
      (.imp (App (.var 710) (consT (.var 712) .zero) (.var 713))
        (.and (.eq (.var 700) (.var 710)) (.eq (.var 711) (.var 712))))))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
            (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))))
  have hPfree : FormBelow 701 P := by
    intro z hz
    simp only [P, Form.freeVars, Form.and, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨hA | hB | hE, h13⟩, h12⟩, h11⟩, h10⟩
    · rcases app_freeVars _ _ _ z hA with h | h | h
      · simp [Term.vars] at h; omega
      · rcases (pairT_vars (.succ (.var 711)) (.succ .zero) z).mp h with h' | h'
        · simp [Term.vars] at h'; omega
        · simp [Term.vars] at h'
      · simp [Term.vars] at h; omega
    · rcases app_freeVars _ _ _ z hB with h | h | h
      · simp [Term.vars] at h; omega
      · rcases (pairT_vars (.succ (.var 712)) (.succ .zero) z).mp h with h' | h'
        · simp [Term.vars] at h'; omega
        · simp [Term.vars] at h'
      · simp [Term.vars] at h; omega
    · simp [Term.vars] at hE; rcases hE with (rfl | rfl) | (rfl | rfl) <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (.all 713
      (.imp (App s (consT (.var 711) .zero) (.var 713))
        (.imp (App (.var 710) (consT (.var 712) .zero) (.var 713))
          (.and (.eq s (.var 710)) (.eq (.var 711) (.var 712)))))))) := fun s => by
    simp only [P, Form.and, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, ↓reduceIte,
      app_subst (.var 700) (consT (.var 711) .zero) (.var 713) 700 (Or.inl (by decide)),
      app_subst (.var 710) (consT (.var 712) .zero) (.var 713) 700 (Or.inl (by decide)),
      consT_subst, Term.subst]
  have hClosed : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
        (allI 713 (freshInCtx_nil _) (impI (impI ?_)))))
      let Δ0 := [App (.var 710) (consT (.var 712) .zero) (.var 713), App .zero (consT (.var 711) .zero) (.var 713)]
      have hw1 : Prov Δ0 (.eq (.var 713) (consT (.var 711) .zero)) :=
        app_elim_nil (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) (termBelow_var (by omega)) (weakHead assumeHead)
      have hWy : Prov Δ0 (IsWord (.var 710)) :=
        app_left_isWord (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
          (termBelow_var (by omega)) assumeHead
      have hFr : ∀ u, 714 ≤ u → FreshInCtx u Δ0 ∧ u ∉ (Form.and (.eq .zero (.var 710)) (.eq (.var 711) (.var 712))).freeVars := fun u hu =>
        ⟨freshInCtx_cons (app_not_free (by simp [Term.vars]; omega)
            (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (by simp [Term.vars])
            (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)) (freshInCtx_nil _)),
         not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega) (by simp [Form.freeVars, Term.vars]; omega)⟩
      refine isWord_cases 714 715 (by omega) (by omega) (by decide) (termBelow_var (by omega))
        (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 714 (by omega)).1 (hFr 715 (by omega)).1 (hFr 714 (by omega)).2 (hFr 715 (by omega)).2 hWy ?_ ?_
      · let Δ00 := Form.eq (.var 710) .zero :: Δ0
        have hApp0 : Prov Δ00 (App .zero (consT (.var 712) .zero) (.var 713)) :=
          app_congr (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (termOutside_zero _ _) (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)
        have hw2 : Prov Δ00 (.eq (.var 713) (consT (.var 712) .zero)) :=
          app_elim_nil (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) (termBelow_var (by omega)) hApp0
        have hab : Prov Δ00 (.eq (.var 711) (.var 712)) :=
          andEL (cons_inj (eqTrans (eqSymm (weakHead hw1)) hw2))
        exact andI (eqSymm assumeHead) hab
      · let Δ01 := Form.and (.eq (.var 710) (consT (.var 714) (.var 715))) (IsWord (.var 715)) :: Δ0
        have hAppC : Prov Δ01 (App (consT (.var 714) (.var 715)) (consT (.var 712) .zero) (.var 713)) :=
          app_congr (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)
        have hEx := app_elim_cons 716 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) (termBelow_var (by omega))
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
          (by simp [Term.vars]) hAppC
        refine exE 716 (freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])))
          (isWord_not_free (by simp [Term.vars]))) (hFr 716 (by omega)).1) (hFr 716 (by omega)).2 hEx ?_
        let Δ02 := Form.and (.eq (.var 713) (consT (.var 714) (.var 716))) (App (.var 715) (consT (.var 712) .zero) (.var 716)) :: Δ01
        have hr0 : Prov Δ02 (.eq (.var 716) .zero) :=
          andER (cons_inj (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead hw1))))
        have hNil : Prov Δ02 (App (.var 715) (consT (.var 712) .zero) .zero) :=
          app_congr (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_zero _ _)
            (eqRefl _) (eqRefl _) hr0 (andER assumeHead)
        exact negE (cons_ne_zero (.var 712) .zero)
          (andER (app_eq_nil_800 (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) hNil))
    · rw [hPsub (consT (.var 702) (.var 703))]
      have hFrC : ∀ u, 710 ≤ u → FreshInCtx u [P.subst 700 (.var 703), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (formBelow_not_mem (N := 704) (formBelow_subst (N := 704) (x := 700) (s := .var 703)
          (fun z hz => Or.inl (Nat.lt_trans (hPfree z hz) (by omega))) (termBelow_var (by omega))) (by omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrC 710 (by omega)) (allI 711 (hFrC 711 (by omega))
        (allI 712 (hFrC 712 (by omega)) (allI 713 (hFrC 713 (by omega)) (impI (impI ?_)))))
      let Δ := [App (.var 710) (consT (.var 712) .zero) (.var 713),
                App (consT (.var 702) (.var 703)) (consT (.var 711) .zero) (.var 713),
                P.subst 700 (.var 703), IsWord (.var 703)]
      have he1 := app_elim_cons 714 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) (termBelow_var (by omega))
        (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
        (by simp [Term.vars]) (weakHead assumeHead : Prov Δ _)
      have hFrD : ∀ u, 714 ≤ u → FreshInCtx u Δ ∧ u ∉ (Form.and (.eq (consT (.var 702) (.var 703)) (.var 710)) (.eq (.var 711) (.var 712))).freeVars := fun u hu =>
        ⟨freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)) (hFrC u (by omega))),
         not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
           (by simp [Form.freeVars, Term.vars]; omega)⟩
      refine exE 714 (hFrD 714 (by omega)).1 (hFrD 714 (by omega)).2 he1 ?_
      let Δ1 := Form.and (.eq (.var 713) (consT (.var 702) (.var 714))) (App (.var 703) (consT (.var 711) .zero) (.var 714)) :: Δ
      have hFrD1 : ∀ u, 715 ≤ u → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
          (hFrD u (by omega)).1
      have hWy : Prov Δ1 (IsWord (.var 710)) :=
        app_left_isWord (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
          (termBelow_var (by omega)) (weakHead assumeHead)
      refine isWord_cases 715 716 (by omega) (by omega) (by decide) (termBelow_var (by omega))
        (by simp [Term.vars]) (by simp [Term.vars]) (hFrD1 715 (by omega)) (hFrD1 716 (by omega))
        (hFrD 715 (by omega)).2 (hFrD 716 (by omega)).2 hWy ?_ ?_
      · let Δ10 := Form.eq (.var 710) .zero :: Δ1
        have hApp0 : Prov Δ10 (App .zero (consT (.var 712) .zero) (.var 713)) :=
          app_congr (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (termOutside_zero _ _) (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
        have hw2 : Prov Δ10 (.eq (.var 713) (consT (.var 712) .zero)) :=
          app_elim_nil (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) (termBelow_var (by omega)) hApp0
        have hr0 : Prov Δ10 (.eq (.var 714) .zero) :=
          andER (cons_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) hw2))
        have hNil : Prov Δ10 (App (.var 703) (consT (.var 711) .zero) .zero) :=
          app_congr (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_zero _ _)
            (eqRefl _) (eqRefl _) hr0 (andER (weakHead assumeHead))
        exact negE (cons_ne_zero (.var 711) .zero)
          (andER (app_eq_nil_800 (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) hNil))
      · let Δ11 := Form.and (.eq (.var 710) (consT (.var 715) (.var 716))) (IsWord (.var 716)) :: Δ1
        have hAppC : Prov Δ11 (App (consT (.var 715) (.var 716)) (consT (.var 712) .zero) (.var 713)) :=
          app_congr (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
        have he2 := app_elim_cons 717 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800)) (termBelow_var (by omega))
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars]))
          (by simp [Term.vars]) hAppC
        refine exE 717 (freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])))
          (isWord_not_free (by simp [Term.vars]))) (hFrD1 717 (by omega))) (hFrD 717 (by omega)).2 he2 ?_
        let Δ12 := Form.and (.eq (.var 713) (consT (.var 715) (.var 717))) (App (.var 716) (consT (.var 712) .zero) (.var 717)) :: Δ11
        have hcEq : Prov Δ12 (.eq (consT (.var 702) (.var 714)) (consT (.var 715) (.var 717))) :=
          eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) (andEL assumeHead)
        have hhEq : Prov Δ12 (.eq (.var 702) (.var 715)) := andEL (cons_inj hcEq)
        have hrEq : Prov Δ12 (.eq (.var 714) (.var 717)) := andER (cons_inj hcEq)
        have hApp714 : Prov Δ12 (App (.var 716) (consT (.var 712) .zero) (.var 714)) :=
          app_congr (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (termOutside_var_lt (by omega))
            (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
            (eqRefl _) (eqRefl _) (eqSymm hrEq) (andER assumeHead)
        have hIH : Prov Δ12 (P.subst 700 (.var 703)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
        rw [hPsub] at hIH
        have hIH1 := allE 710 (.var 716) _
          (safe_of_not_bound fun y hy hm => by
            simp only [Term.vars, List.mem_singleton] at hm; subst hm
            simp only [boundVars, Form.and, List.mem_cons, List.mem_append] at hy
            rcases hy with h | h | h | h | h | h
            · omega
            · omega
            · omega
            · have := app_boundIn (.var 703) (consT (.var 711) .zero) (.var 713) 716 h; omega
            · have := app_boundIn (.var 710) (consT (.var 712) .zero) (.var 713) 716 h; omega
            · exact nomatch h) hIH
        rw [show (Form.all 711 (.all 712 (.all 713
              (.imp (App (.var 703) (consT (.var 711) .zero) (.var 713))
                (.imp (App (.var 710) (consT (.var 712) .zero) (.var 713))
                  (.and (.eq (.var 703) (.var 710)) (.eq (.var 711) (.var 712)))))))).subst 710 (.var 716) =
            .all 711 (.all 712 (.all 713
              (.imp (App (.var 703) (consT (.var 711) .zero) (.var 713))
                (.imp (App (.var 716) (consT (.var 712) .zero) (.var 713))
                  (.and (.eq (.var 703) (.var 716)) (.eq (.var 711) (.var 712))))))) by
          simp only [Form.and, Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
            show (713 : Nat) ≠ 710 by decide, show (703 : Nat) ≠ 710 by decide, ↓reduceIte,
            app_subst (.var 703) (consT (.var 711) .zero) (.var 713) 710 (Or.inl (by decide)),
            app_subst (.var 710) (consT (.var 712) .zero) (.var 713) 710 (Or.inl (by decide)),
            consT_subst, Term.subst]] at hIH1
        have hIH2 := allE_self 711 _ hIH1
        have hIH3 := allE_self 712 _ hIH2
        have hIH4 := allE_below (lo := 800) (hi := 906) 713 (.var 714) _
          (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _)
            (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))) (termBelow_var (by omega)) hIH3
        rw [show (Form.imp (App (.var 703) (consT (.var 711) .zero) (.var 713))
              (.imp (App (.var 716) (consT (.var 712) .zero) (.var 713))
                (.and (.eq (.var 703) (.var 716)) (.eq (.var 711) (.var 712))))).subst 713 (.var 714) =
            .imp (App (.var 703) (consT (.var 711) .zero) (.var 714))
              (.imp (App (.var 716) (consT (.var 712) .zero) (.var 714))
                (.and (.eq (.var 703) (.var 716)) (.eq (.var 711) (.var 712)))) by
          simp only [Form.and, Form.subst, show (703 : Nat) ≠ 713 by decide, show (711 : Nat) ≠ 713 by decide,
            show (712 : Nat) ≠ 713 by decide, show (716 : Nat) ≠ 713 by decide, ↓reduceIte,
            app_subst (.var 703) (consT (.var 711) .zero) (.var 713) 713 (Or.inl (by decide)),
            app_subst (.var 716) (consT (.var 712) .zero) (.var 713) 713 (Or.inl (by decide)),
            consT_subst, Term.subst]] at hIH4
        have hRes : Prov Δ12 (.and (.eq (.var 703) (.var 716)) (.eq (.var 711) (.var 712))) :=
          impE (impE hIH4 (andER (weakHead (weakHead assumeHead)))) hApp714
        exact andI (eqTrans (cons_congr hhEq (andEL hRes)) (eqSymm (andEL (weakHead assumeHead)))) (andER hRes)
  -- Bounce `700, 710, 711, 712, 713 → 910..914` and instantiate at `xs, ys, a, b, w`!
  let core (u v p q r : Term) : Form :=
    .imp (App u (consT p .zero) r) (.imp (App v (consT q .zero) r) (.and (.eq u v) (.eq p q)))
  have hcoreB : ∀ lo hi u v p q r, lo ≤ 800 → 906 ≤ hi → AllBoundIn lo hi (core u v p q r) :=
    fun _ _ _ _ _ _ _ h1 h2 => allBoundIn_imp (allBoundIn_mono h1 h2 (app_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono h1 h2 (app_boundIn _ _ _)) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
  have hcoreS : ∀ u v p q r x (hx : x < 900 ∨ 906 ≤ x) s,
      (core u v p q r).subst x s = core (u.subst x s) (v.subst x s) (p.subst x s) (q.subst x s) (r.subst x s) :=
    fun _ _ _ _ _ _ hx _ => by simp only [core, Form.and, Form.subst, app_subst _ _ _ _ hx, consT_subst, Term.subst]
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914
      (.imp (IsWord (.var 910)) (core (.var 910) (.var 911) (.var 912) (.var 913) (.var 914)))))))) := by
    have e0 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) hPbound) (by omega) hClosed
    rw [show (Form.imp (IsWord (.var 700)) P).subst 700 (.var 910) = .imp (IsWord (.var 910)) (P.subst 700 (.var 910)) by
      simp only [Form.subst, isWord_subst (.var 700) 700 (Or.inl (by decide)), Term.subst, ↓reduceIte], hPsub] at e0
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _)
      (allI 913 (freshInCtx_nil _) (allI 914 (freshInCtx_nil _) (impI ?_)))))
    have e1 := allE_ge906 (lo := 711) 710 911 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hcoreB _ _ _ _ _ _ _ (by omega) (by omega))))) (by omega)
      (impE (ofDerives (Γ := [IsWord (.var 910)]) e0) assumeHead)
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
      show (713 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
      hcoreS _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst] at e1
    have e2 := allE_ge906 (lo := 712) 711 912 _ (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hcoreB _ _ _ _ _ _ _ (by omega) (by omega)))) (by omega) e1
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide,
      show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte,
      hcoreS _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst] at e2
    have e3 := allE_ge906 (lo := 713) 712 913 _ (allBoundIn_all (by omega) (by omega)
      (hcoreB _ _ _ _ _ _ _ (by omega) (by omega))) (by omega) e2
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (910 : Nat) ≠ 712 by decide,
      show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide, ↓reduceIte,
      hcoreS _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst] at e3
    have e4 := allE_ge906 (lo := 800) 713 914 _ (hcoreB _ _ _ _ _ _ _ (by omega) (by omega)) (by omega) e3
    simp only [hcoreS _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 713 by decide,
      show (911 : Nat) ≠ 713 by decide, show (912 : Nat) ≠ 713 by decide, show (913 : Nat) ≠ 713 by decide, ↓reduceIte] at e4
    exact e4
  have i0 := allE_below (lo := 800) (hi := 920) 910 xs _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (hcoreB _ _ _ _ _ _ _ (by omega) (by omega))))))) hxs (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst (.var 910) 910 (Or.inr (by decide)), hcoreS _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i0
  have i1 := allE_below (lo := 800) (hi := 920) 911 ys _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (hcoreB _ _ _ _ _ _ _ (by omega) (by omega)))))) hys i0
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, ↓reduceIte, isWord_subst xs 911 (Or.inr (by decide)),
    hcoreS _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega))] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 912 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (hcoreB _ _ _ _ _ _ _ (by omega) (by omega))))) ha i1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, ↓reduceIte,
    isWord_subst xs 912 (Or.inr (by decide)), hcoreS _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free xs 912 a (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 912 a (termBelow_not_mem hys (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 913 b _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (hcoreB _ _ _ _ _ _ _ (by omega) (by omega)))) hb i2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, ↓reduceIte,
    isWord_subst xs 913 (Or.inr (by decide)), hcoreS _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free xs 913 b (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 913 b (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free a 913 b (termBelow_not_mem ha (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 914 w _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (hcoreB _ _ _ _ _ _ _ (by omega) (by omega))) hw i3
  simp only [Form.subst, isWord_subst xs 914 (Or.inr (by decide)), hcoreS _ _ _ _ _ 914 (Or.inr (by decide)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free xs 914 w (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 914 w (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free a 914 w (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 914 w (termBelow_not_mem hb (by omega))] at i4
  exact impE (impE (impE i4 (app_left_isWord hxs (termBelow_consT ha (termBelow_zero 800)) hw h1)) h1) h2

end Stair28ToHardy.WormOpsPA
