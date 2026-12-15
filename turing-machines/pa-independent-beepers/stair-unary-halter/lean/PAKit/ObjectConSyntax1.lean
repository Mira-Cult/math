import PAKit.BuchholzCloseF
import StairCore.ObjectConPABoundedProof

/-!
# Bridge from `StairCore.ObjectCon.allRows` to `PAKit.Buchholz` Syntax Predicates (Part 1)

Proves inside `BeeperPA.Spec.PA` (zero custom axioms):
1. Rail & slot utilities matching `StairCore.ObjectCon` (`slot`, `row`, `gPRow`, `capTerm`, `railBound`):
   uniqueness (`slot_unique`), congruence (`slot_congr`), tag contradiction (`slot0_ne_contra`),
   and numeric bounds (`slot_le_railB`, `slot_le_capTerm`, `slot_le_railBound`, `row_gP_le_capTerm`,
   `row_gT_le_capTerm`).
2. `isFormO_imp_inv` (`IsFormO (impO a b) → IsFormO a ∧ IsFormO b`).
3. Strong induction `allRows_syntaxRowOk` over all 58 clauses of `StairCore.ObjectCon.allRows`
   (39 `syntaxClauses` + 19 `hilbertClauses`), bridging every row `i < S v0` to `IsTermO`, `IsFormO`,
   `SubstTO`, `SubstFO`, `NotFreeTO`, `NotFreeFO`, `SafeSubstO`, and `row_gP_isFormO`.
4. Direct `allRows_slot_*`, `allRows_row_*`, and `allRows_premise_*` projection theorems for any
   `TermBelow 800` arguments (with `21 ∉ vars`).
-/
namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel
open StairCore.ObjectCon (slot row premise clauseAt allRows syntaxClauses hilbertClauses clauses
  railB railC gT gF gST gSF gNT gNF gS gP shift shiftTest CExpr Goal Clause Test
  tv tz ts ta tm eqn ltn imp neg all orN andN iffN bottom nz)
open StairCore.ObjectConPA (capTerm)

set_option autoImplicit false

/-! ## 1. Derived Object-Formula Macros, `slot`/`row`/`gPRow`, and Rail Bounds -/

abbrev orO (a b : Term) : Term := impO (negO a) b
abbrev andO (a b : Term) : Term := negO (impO a (negO b))
abbrev iffO (a b : Term) : Term := andO (impO a b) (impO b a)
abbrev botO : Term := negO (eqnO tzO tzO)

theorem termBelow_orO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    TermBelow N (orO a b) := termBelow_impO (termBelow_negO ha) hb

theorem termBelow_andO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    TermBelow N (andO a b) := termBelow_negO (termBelow_impO ha (termBelow_negO hb))

theorem termBelow_iffO {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) :
    TermBelow N (iffO a b) := termBelow_andO (termBelow_impO ha hb) (termBelow_impO hb ha)

theorem termBelow_botO (N : Nat) : TermBelow N botO :=
  termBelow_negO (termBelow_eqnO (termBelow_tzO N) (termBelow_tzO N))

theorem isFormO_or {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsFormO a)) (h2 : Prov Γ (IsFormO b)) : Prov Γ (IsFormO (orO a b)) :=
  isFormO_imp (termBelow_negO ha) hb (isFormO_neg ha h1) h2

theorem isFormO_and {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsFormO a)) (h2 : Prov Γ (IsFormO b)) : Prov Γ (IsFormO (andO a b)) :=
  isFormO_neg (termBelow_impO ha (termBelow_negO hb)) (isFormO_imp ha (termBelow_negO hb) h1 (isFormO_neg hb h2))

theorem isFormO_iff {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsFormO a)) (h2 : Prov Γ (IsFormO b)) : Prov Γ (IsFormO (iffO a b)) :=
  isFormO_and (termBelow_impO ha hb) (termBelow_impO hb ha) (isFormO_imp ha hb h1 h2) (isFormO_imp hb ha h2 h1)

theorem slot_eq_betaAt (j : Nat) (i a : Term) : slot j i a = betaAt 21 (railB j) (railC j) i a := rfl

theorem railB_not_mem {j z : Nat} (hj : j < 5) (hz : 11 ≤ z) : z ∉ (railB j).vars := by
  simp only [railB, Term.vars, List.mem_singleton]; omega

theorem railC_not_mem {j z : Nat} (hj : j < 5) (hz : 11 ≤ z) : z ∉ (railC j).vars := by
  simp only [railC, Term.vars, List.mem_singleton]; omega

theorem slot_not_free {j z : Nat} {i a : Term} (hj : j < 5) (hz : 11 ≤ z)
    (hi : z ∉ i.vars) (ha : z ∉ a.vars) : z ∉ (slot j i a).freeVars :=
  betaAt_not_free (railB_not_mem hj hz) (railC_not_mem hj hz) hi ha

theorem slot_safe {j z : Nat} {s i a : Term} (hs : 21 ∉ s.vars) :
    SafeSubst z s (slot j i a) :=
  betaAt_safe (Or.inr hs)

theorem slot_subst {j z : Nat} {s i a : Term} (hj : j < 5) (hz11 : 11 ≤ z) (hz21 : z ≠ 21) :
    (slot j i a).subst z s = slot j (i.subst z s) (a.subst z s) := by
  rw [slot_eq_betaAt, betaAt_subst (Ne.symm hz21),
    term_subst_of_not_free (railB j) z s (railB_not_mem hj hz11),
    term_subst_of_not_free (railC j) z s (railC_not_mem hj hz11)]
  rfl

theorem slot0_subst (z : Nat) {s i a : Term} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) :
    (slot 0 i a).subst z s = slot 0 (i.subst z s) (a.subst z s) := slot_subst (by omega) hz11 hz21
theorem slot1_subst (z : Nat) {s i a : Term} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) :
    (slot 1 i a).subst z s = slot 1 (i.subst z s) (a.subst z s) := slot_subst (by omega) hz11 hz21
theorem slot2_subst (z : Nat) {s i a : Term} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) :
    (slot 2 i a).subst z s = slot 2 (i.subst z s) (a.subst z s) := slot_subst (by omega) hz11 hz21
theorem slot3_subst (z : Nat) {s i a : Term} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) :
    (slot 3 i a).subst z s = slot 3 (i.subst z s) (a.subst z s) := slot_subst (by omega) hz11 hz21
theorem slot4_subst (z : Nat) {s i a : Term} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) :
    (slot 4 i a).subst z s = slot 4 (i.subst z s) (a.subst z s) := slot_subst (by omega) hz11 hz21

theorem allE' {Γ : List Form} {x : Nat} {p : Form}
    (h : Prov Γ (.all x p)) (t : Term) (hs : SafeSubst x t p) : Prov Γ (p.subst x t) :=
  allE x t p hs h

theorem safe_of_boundIn_above {lo hi x : Nat} {f : Form} {t : Term}
    (hf : AllBoundIn lo hi f) (ht : ∀ z ∈ t.vars, hi ≤ z) : SafeSubst x t f :=
  safe_of_not_bound fun z hz hm => by have h1 := hf z hz; have h2 := ht z hm; omega

theorem slot_freeBelow {N j : Nat} {i a : Term} (hj : j < 5) (hN : 11 ≤ N)
    (hi : TermBelow N i) (ha : TermBelow N a) : AllFreeBelow N (slot j i a) :=
  fun z hz => Classical.byContradiction fun hlt =>
    slot_not_free hj (by omega) (termBelow_not_mem hi (Nat.le_of_not_lt hlt)) (termBelow_not_mem ha (Nat.le_of_not_lt hlt)) hz

theorem slot_unique {Γ : List Form} {j : Nat} {i a b : Term}
    (hj : j < 5) (hi : 21 ∉ i.vars) (ha : 21 ∉ a.vars) (hb : 21 ∉ b.vars)
    (h1 : Prov Γ (slot j i a)) (h2 : Prov Γ (slot j i b)) : Prov Γ (.eq a b) :=
  beta_unique 21 21 (railB_not_mem hj (by omega)) (railC_not_mem hj (by omega)) hi ha
    (railB_not_mem hj (by omega)) (railC_not_mem hj (by omega)) hi hb h1 h2

theorem slot_congr {Γ : List Form} {j : Nat} {i1 a1 i2 a2 : Term}
    (hj : j < 5) (hi1 : 21 ∉ i1.vars) (ha1 : 21 ∉ a1.vars) (hi2 : 21 ∉ i2.vars) (ha2 : 21 ∉ a2.vars)
    (hei : Prov Γ (.eq i1 i2)) (hea : Prov Γ (.eq a1 a2)) (h : Prov Γ (slot j i1 a1)) :
    Prov Γ (slot j i2 a2) :=
  beta_congr 21 (railB_not_mem hj (by omega)) (railC_not_mem hj (by omega)) hi1 ha1
    (railB_not_mem hj (by omega)) (railC_not_mem hj (by omega)) hi2 ha2
    (eqRefl _) (eqRefl _) hei hea h

theorem slot0_ne_contra {Γ : List Form} {i : Term} {m n : Nat} {q : Form}
    (hi : 21 ∉ i.vars) (hne : m ≠ n)
    (h1 : Prov Γ (slot 0 i (.num m))) (h2 : Prov Γ (slot 0 i (.num n))) : Prov Γ q :=
  botE (negE (numNeq hne) (slot_unique (by omega) hi (by rw [term_vars_num]; simp) (by rw [term_vars_num]; simp) h1 h2))

/-! ### Rail Value Bounds (`capTerm` and `railBound`) -/

theorem termBelow_capTerm : TermBelow 11 capTerm :=
  fun k hk => StairCore.ObjectConPA.capTerm_small k hk

theorem capTerm_not_21 : 21 ∉ capTerm.vars := termBelow_not_mem termBelow_capTerm (by omega)

/-- Combined upper bound over `L = .var 0` and all 5 slot numerators (`railB 0..4`). -/
def railBound : Term := .add (.var 0) capTerm

theorem termBelow_railBound : TermBelow 11 railBound :=
  termBelow_add (termBelow_var (x := 0) (by omega)) termBelow_capTerm

theorem railBound_not_21 : 21 ∉ railBound.vars := termBelow_not_mem termBelow_railBound (by omega)

theorem var0_le_railBound {Γ : List Form} : Prov Γ (.le (.var 0) railBound) :=
  leftLeAdd (.var 0) capTerm

theorem capTerm_le_railBound {Γ : List Form} : Prov Γ (.le capTerm railBound) :=
  rightLeAdd (.var 0) capTerm

theorem slot_le_railB {Γ : List Form} {j : Nat} {i a : Term}
    (hj : j < 5) (ha : 21 ∉ a.vars) (h : Prov Γ (slot j i a)) : Prov Γ (.le a (railB j)) :=
  beta_val_le_b 21 (railB_not_mem hj (by omega)) ha h

theorem slot_le_capTerm {Γ : List Form} {j : Nat} {i a : Term}
    (hj : j < 5) (ha : 21 ∉ a.vars) (h : Prov Γ (slot j i a)) : Prov Γ (.le a capTerm) := by
  have hmem : railB j ∈ (List.range 5).map railB :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact leTransCtx (slot_le_railB hj ha h)
    (ofDerives (TMLibPA.CertifiedArithmetic.addlist_occurrence .zero (railB j) ((List.range 5).map railB) hmem))

theorem slot_le_railBound {Γ : List Form} {j : Nat} {i a : Term}
    (hj : j < 5) (ha : 21 ∉ a.vars) (h : Prov Γ (slot j i a)) : Prov Γ (.le a railBound) :=
  leTransCtx (slot_le_capTerm hj ha h) capTerm_le_railBound

/-- A Hilbert proof row (`gP p`, i.e., tag 8 with formula code `p` in column 1). -/
abbrev gPRow (i p : Term) : Form := .and (slot 0 i (.num 8)) (slot 1 i p)

theorem gPRow_subst {z : Nat} {s i p : Term} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) :
    (gPRow i p).subst z s = gPRow (i.subst z s) (p.subst z s) := by
  simp only [gPRow, form_subst_and, slot0_subst z hz11 hz21, slot1_subst z hz11 hz21, ND.term_subst_num]

theorem gPRow_safe {z : Nat} {s i p : Term} (hs : 21 ∉ s.vars) : SafeSubst z s (gPRow i p) :=
  ⟨slot_safe hs, slot_safe hs⟩

theorem gPRow_not_free {z : Nat} {i p : Term} (hz : 11 ≤ z) (hi : z ∉ i.vars) (hp : z ∉ p.vars) :
    z ∉ (gPRow i p).freeVars :=
  not_mem_freeVars_and (slot_not_free (by omega) hz hi (by rw [term_vars_num]; simp))
    (slot_not_free (by omega) hz hi hp)

theorem gPRow_freeBelow {N : Nat} {i p : Term} (hN : 11 ≤ N) (hi : TermBelow N i) (hp : TermBelow N p) :
    AllFreeBelow N (gPRow i p) :=
  allFreeBelow_and (slot_freeBelow (by omega) hN hi (termBelow_num N 8)) (slot_freeBelow (by omega) hN hi hp)

theorem gPRow_congr {Γ : List Form} {i1 p1 i2 p2 : Term}
    (hi1 : 21 ∉ i1.vars) (hp1 : 21 ∉ p1.vars) (hi2 : 21 ∉ i2.vars) (hp2 : 21 ∉ p2.vars)
    (hei : Prov Γ (.eq i1 i2)) (hep : Prov Γ (.eq p1 p2)) (h : Prov Γ (gPRow i1 p1)) :
    Prov Γ (gPRow i2 p2) :=
  andI (slot_congr (by omega) hi1 (by rw [term_vars_num]; simp) hi2 (by rw [term_vars_num]; simp) hei (eqRefl _) (andEL h))
    (slot_congr (by omega) hi1 hp1 hi2 hp2 hei hep (andER h))

theorem gPRow_le_capTerm {Γ : List Form} {i p : Term} (hp : 21 ∉ p.vars) (h : Prov Γ (gPRow i p)) :
    Prov Γ (.le p capTerm) :=
  slot_le_capTerm (by omega) hp (andER h)

theorem gPRow_le_railBound {Γ : List Form} {i p : Term} (hp : 21 ∉ p.vars) (h : Prov Γ (gPRow i p)) :
    Prov Γ (.le p railBound) :=
  slot_le_railBound (by omega) hp (andER h)

theorem row_gP_to_gPRow {Γ : List Form} {i : Term} {a : CExpr} (h : Prov Γ (row i (gP a))) :
    Prov Γ (gPRow i (shift 12 a)) :=
  andI (andEL h) (andEL (andER h))

theorem row_gP_le_capTerm {Γ : List Form} {i : Term} {a : CExpr}
    (ha : 21 ∉ (shift 12 a).vars) (h : Prov Γ (row i (gP a))) : Prov Γ (.le (shift 12 a) capTerm) :=
  gPRow_le_capTerm ha (row_gP_to_gPRow h)

theorem row_gT_le_capTerm {Γ : List Form} {i : Term} {a : CExpr}
    (ha : 21 ∉ (shift 12 a).vars) (h : Prov Γ (row i (gT a))) : Prov Γ (.le (shift 12 a) capTerm) :=
  slot_le_capTerm (by omega) ha (andEL (andER h))

/-! ### `conjList` / `disjList` Helpers & `allRows` Scope -/

theorem conjList_proj {Γ : List Form} {L : List Form} {f : Form} (hf : f ∈ L)
    (h : Prov Γ (conjList L)) : Prov Γ f :=
  lift1 (StairCore.ObjectConPA.conjList_projection L f hf) h

theorem conjList_subst (L : List Form) (x : Nat) (s : Term) :
    (conjList L).subst x s = conjList (L.map (fun f => f.subst x s)) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      change (Form.and a (conjList (b :: bs))).subst x s = Form.and (a.subst x s) (conjList ((b :: bs).map (fun f => f.subst x s)))
      rw [form_subst_and, ih]

theorem disjList_subst (L : List Form) (x : Nat) (s : Term) :
    (disjList L).subst x s = disjList (L.map (fun f => f.subst x s)) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      change (Form.or a (disjList (b :: bs))).subst x s = Form.or (a.subst x s) (disjList ((b :: bs).map (fun f => f.subst x s)))
      rw [form_subst_or, ih]

theorem disjList_elim {Γ : List Form} {L : List Form} {q : Form}
    (h : Prov Γ (disjList L)) (hcases : ∀ f ∈ L, Prov (f :: Γ) q) : Prov Γ q := by
  induction L generalizing Γ with
  | nil => exact botE (negE h (eqRefl .zero))
  | cons a as ih =>
    cases as with
    | nil => exact cut h (hcases a List.mem_cons_self)
    | cons b bs =>
      exact orE h (hcases a List.mem_cons_self)
        (ih assumeHead (fun f hf => weakSub (by
          intro g hg; rcases List.mem_cons.mp hg with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (hcases f (List.mem_cons_of_mem _ hf))))

theorem allRows_freeBelow : AllFreeBelow 11 allRows :=
  StairCore.ObjectCon.within_all_rows

theorem allRows_not_free {z : Nat} (hz : 11 ≤ z) : z ∉ allRows.freeVars :=
  allFreeBelow_not_mem allRows_freeBelow hz

private theorem exE_foldr_free {ls : List Nat} {f : Form} {k : Nat} (hk : k ∈ ls) :
    12 + k ∉ (ls.foldr (fun j acc => Form.ex (12 + j) acc) f).freeVars := by
  induction ls with
  | nil => contradiction
  | cons j js ih =>
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact not_mem_freeVars_ex_self _ _
    · exact not_mem_freeVars_ex (Or.inr (ih hmem))

theorem exE_range8 {Γ : List Form} {p q : Form}
    (hΓ : ∀ j < 8, FreshInCtx (12 + j) Γ) (hq : ∀ j < 8, 12 + j ∉ q.freeVars)
    (hex : Prov Γ ((List.range 8).foldr (fun j acc => Form.ex (12 + j) acc) p))
    (hbody : Prov (p :: Γ) q) : Prov Γ q := by
  have hgo : ∀ (ls : List Nat) (Δ : List Form),
      (∀ j ∈ ls, j < 8) → (∀ j ∈ ls, FreshInCtx (12 + j) Δ) →
      Prov Δ (ls.foldr (fun j acc => Form.ex (12 + j) acc) p) →
      Prov (p :: Δ) q → Prov Δ q := by
    intro ls
    induction ls with
    | nil => intro Δ _ _ h1 h2; exact cut h1 h2
    | cons j js ih =>
      intro Δ hls hΔ h1 h2
      have hj : j < 8 := hls j List.mem_cons_self
      refine exE (12 + j) (hΔ j List.mem_cons_self) (hq j hj) h1 ?_
      exact ih (js.foldr (fun k acc => Form.ex (12 + k) acc) p :: Δ)
        (fun k hk => hls k (List.mem_cons_of_mem _ hk))
        (fun k hk => freshInCtx_cons (exE_foldr_free hk) (hΔ k (List.mem_cons_of_mem _ hk)))
        assumeHead
        (weakSub (by
          intro g hg; rcases List.mem_cons.mp hg with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) h2)
  exact hgo (List.range 8) Γ (fun j hj => List.mem_range.mp hj) (fun j hj => hΓ j (List.mem_range.mp hj)) hex hbody

/-! ## 2. `isFormO_imp_inv` -/

private theorem orE_head {a b c : Form} (ha : Prov [a] c) (hb : Prov [b] c) : Prov [.or a b] c :=
  orE assumeHead
    (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) ha)
    (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hb)

theorem isFormO_imp_inv_closed :
    Derives (.all 0 (.all 1 (.imp (IsFormO (impO (.var 0) (.var 1)))
      (.and (IsFormO (.var 0)) (IsFormO (.var 1)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  have hE : Prov [IsFormO (impO (.var 0) (.var 1))] _ := horn_elim isFormOBody_valid (termBelow_impO (tbV8 0) (tbV8 1)) assumeHead
  have hE2 : AllFreeBelow 2 ((isFormOBody.eval (hornDerivable isFormOBody)).subst hornV (impO (.var 0) (.var 1))) :=
    allFreeBelow_horn_eval isFormOBody_valid (termBelow_impO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))
  rw [isFormO_eval_subst] at hE hE2
  have hG2 : AllFreeBelow 2 (.and (IsFormO (.var 0)) (IsFormO (.var 1))) :=
    allFreeBelow_and (allFreeBelow_horn isFormOBody_valid (termBelow_var (x := 0) (by omega)))
      (allFreeBelow_horn isFormOBody_valid (termBelow_var (x := 1) (by omega)))
  refine cut hE (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self)
    (orE_head ?_ (orE_head ?_ (orE_head ?_ (orE_head ?_ ?_)))))
  · refine exE2_low_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))
      (ctxFreeBelow_nil 2) hG2 (allFreeBelow_or_left hE2) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
    exact botE (negE (tag_disj (show (2 : Nat) ≠ 0 by omega) _ _) (andEL assumeHead))
  · refine exE2_low_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isTermO_boundIn _)))
      (ctxFreeBelow_nil 2) hG2 (allFreeBelow_or_left (allFreeBelow_or_right hE2)) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
    exact botE (negE (tag_disj (show (2 : Nat) ≠ 1 by omega) _ _) (andEL assumeHead))
  · refine exE2_low_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isFormO_boundIn _) (isFormO_boundIn _)))
      (ctxFreeBelow_nil 2) hG2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hE2))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
    exact andI (isFormO_congr (tbV8 10) (tbV8 0) (eqSymm (pair_injL (tag_inj (andEL assumeHead)))) (andEL (andER assumeHead)))
      (isFormO_congr (tbV8 11) (tbV8 1) (eqSymm (pair_injR (tag_inj (andEL assumeHead)))) (andER (andER assumeHead)))
  · refine exE1_low_head hv0 10 (by omega) ⟨by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (isFormO_boundIn _))
      (ctxFreeBelow_nil 2) hG2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hE2)))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega]
    exact botE (negE (tag_disj (show (2 : Nat) ≠ 3 by omega) _ _) (andEL assumeHead))
  · refine exE2_low_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (isFormO_boundIn _))
      (ctxFreeBelow_nil 2) hG2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hE2)))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
    exact botE (negE (tag_disj (show (2 : Nat) ≠ 4 by omega) _ _) (andEL assumeHead))

theorem isFormO_imp_inv {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (IsFormO (impO a b))) : Prov Γ (.and (IsFormO a) (IsFormO b)) := by
  have hi := inst01 (Γ := Γ) isFormO_imp_inv_closed
    (allBoundIn_imp (isFormO_boundIn _) (allBoundIn_and (isFormO_boundIn _) (isFormO_boundIn _))) ha hb
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    isFormO_subst (x := 0) (Or.inl (by omega)), isFormO_subst (x := 1) (Or.inl (by omega)),
    isFormO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

/-! ## 3. `SyntaxRowOk` Invariant (Tags 1–8) & Strong Induction over `allRows` -/

private abbrev ok1 (i : Term) : Form :=
  .all 790 (.imp (.and (slot 0 i (.num 1)) (slot 1 i (.var 790))) (IsTermO (.var 790)))

private abbrev ok2 (i : Term) : Form :=
  .all 790 (.imp (.and (slot 0 i (.num 2)) (slot 1 i (.var 790))) (IsFormO (.var 790)))

private abbrev ok3 (i : Term) : Form :=
  .all 790 (.all 791 (.all 792 (.all 793
    (.imp (.and (slot 0 i (.num 3)) (.and (slot 1 i (.var 790)) (.and (slot 2 i (.var 791)) (.and (slot 3 i (.var 792)) (slot 4 i (.var 793))))))
      (.and (SubstTO (.var 790) (.var 791) (.var 792) (.var 793))
        (.and (IsTermO (.var 791)) (.and (IsTermO (.var 792)) (IsTermO (.var 793)))))))))

private abbrev ok4 (i : Term) : Form :=
  .all 790 (.all 791 (.all 792 (.all 793
    (.imp (.and (slot 0 i (.num 4)) (.and (slot 1 i (.var 790)) (.and (slot 2 i (.var 791)) (.and (slot 3 i (.var 792)) (slot 4 i (.var 793))))))
      (.and (SubstFO (.var 790) (.var 791) (.var 792) (.var 793))
        (.and (IsTermO (.var 791)) (.and (IsFormO (.var 792)) (IsFormO (.var 793)))))))))

private abbrev ok5 (i : Term) : Form :=
  .all 790 (.all 791
    (.imp (.and (slot 0 i (.num 5)) (.and (slot 1 i (.var 790)) (slot 2 i (.var 791))))
      (.and (NotFreeTO (.var 790) (.var 791)) (IsTermO (.var 791)))))

private abbrev ok6 (i : Term) : Form :=
  .all 790 (.all 791
    (.imp (.and (slot 0 i (.num 6)) (.and (slot 1 i (.var 790)) (slot 2 i (.var 791))))
      (.and (NotFreeFO (.var 790) (.var 791)) (IsFormO (.var 791)))))

private abbrev ok7 (i : Term) : Form :=
  .all 790 (.all 791 (.all 792
    (.imp (.and (slot 0 i (.num 7)) (.and (slot 1 i (.var 790)) (.and (slot 2 i (.var 791)) (slot 3 i (.var 792)))))
      (.and (SafeSubstO (.var 790) (.var 791) (.var 792)) (.and (IsTermO (.var 791)) (IsFormO (.var 792)))))))

private abbrev ok8 (i : Term) : Form :=
  .all 790 (.imp (.and (slot 0 i (.num 8)) (slot 1 i (.var 790))) (IsFormO (.var 790)))

/-- Row invariant at index `i`: every syntax row (`tags 1..7`) satisfies its `PAKit.Buchholz`
    Horn predicate (plus `IsTermO`/`IsFormO` on components), and every proof row (`tag 8`) is `IsFormO`. -/
def SyntaxRowOk (i : Term) : Form :=
  .and (ok1 i) (.and (ok2 i) (.and (ok3 i) (.and (ok4 i) (.and (ok5 i) (.and (ok6 i) (.and (ok7 i) (ok8 i)))))))

private theorem ok1_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok1 i).freeVars := by
  by_cases h790 : z = 790
  · exact not_mem_freeVars_all (Or.inl h790)
  · refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
      (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h790]))) ?_))
    intro hm; have := hornDerivable_freeVars isTermOBody_valid (.var 790) z hm; simp [Term.vars, h790] at this

private theorem ok2_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok2 i).freeVars := by
  by_cases h790 : z = 790
  · exact not_mem_freeVars_all (Or.inl h790)
  · refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
      (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h790]))) ?_))
    intro hm; have := hornDerivable_freeVars isFormOBody_valid (.var 790) z hm; simp [Term.vars, h790] at this

private theorem ok3_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok3 i).freeVars := by
  by_cases h0 : z = 790; · exact not_mem_freeVars_all (Or.inl h0)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h1 : z = 791; · exact not_mem_freeVars_all (Or.inl h1)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h2 : z = 792; · exact not_mem_freeVars_all (Or.inl h2)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h3 : z = 793; · exact not_mem_freeVars_all (Or.inl h3)
  refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
    (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h0]))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h1]))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h2]))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h3]))))))
    (not_mem_freeVars_and (fun hm => by
      have := (pair4T_vars (.var 790) (.var 791) (.var 792) (.var 793) z).mp (hornDerivable_freeVars substTOBody_valid _ z hm)
      simp [Term.vars, h0, h1, h2, h3] at this)
    (not_mem_freeVars_and (fun hm => by have := hornDerivable_freeVars isTermOBody_valid (.var 791) z hm; simp [Term.vars, h1] at this)
    (not_mem_freeVars_and (fun hm => by have := hornDerivable_freeVars isTermOBody_valid (.var 792) z hm; simp [Term.vars, h2] at this)
      (fun hm => by have := hornDerivable_freeVars isTermOBody_valid (.var 793) z hm; simp [Term.vars, h3] at this))))))

private theorem ok4_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok4 i).freeVars := by
  by_cases h0 : z = 790; · exact not_mem_freeVars_all (Or.inl h0)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h1 : z = 791; · exact not_mem_freeVars_all (Or.inl h1)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h2 : z = 792; · exact not_mem_freeVars_all (Or.inl h2)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h3 : z = 793; · exact not_mem_freeVars_all (Or.inl h3)
  refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
    (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h0]))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h1]))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h2]))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h3]))))))
    (not_mem_freeVars_and (fun hm => by
      have := (pair4T_vars (.var 790) (.var 791) (.var 792) (.var 793) z).mp (hornDerivable_freeVars substFOBody_valid _ z hm)
      simp [Term.vars, h0, h1, h2, h3] at this)
    (not_mem_freeVars_and (fun hm => by have := hornDerivable_freeVars isTermOBody_valid (.var 791) z hm; simp [Term.vars, h1] at this)
    (not_mem_freeVars_and (fun hm => by have := hornDerivable_freeVars isFormOBody_valid (.var 792) z hm; simp [Term.vars, h2] at this)
      (fun hm => by have := hornDerivable_freeVars isFormOBody_valid (.var 793) z hm; simp [Term.vars, h3] at this))))))

private theorem ok5_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok5 i).freeVars := by
  by_cases h0 : z = 790; · exact not_mem_freeVars_all (Or.inl h0)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h1 : z = 791; · exact not_mem_freeVars_all (Or.inl h1)
  refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
    (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h0]))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h1]))))
    (not_mem_freeVars_and (fun hm => by
      have := (pairT_vars (.var 790) (.var 791) z).mp (hornDerivable_freeVars notFreeTOBody_valid _ z hm)
      simp [Term.vars, h0, h1] at this)
      (fun hm => by have := hornDerivable_freeVars isTermOBody_valid (.var 791) z hm; simp [Term.vars, h1] at this))))

private theorem ok6_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok6 i).freeVars := by
  by_cases h0 : z = 790; · exact not_mem_freeVars_all (Or.inl h0)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h1 : z = 791; · exact not_mem_freeVars_all (Or.inl h1)
  refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
    (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h0]))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h1]))))
    (not_mem_freeVars_and (fun hm => by
      have := (pairT_vars (.var 790) (.var 791) z).mp (hornDerivable_freeVars notFreeFOBody_valid _ z hm)
      simp [Term.vars, h0, h1] at this)
      (fun hm => by have := hornDerivable_freeVars isFormOBody_valid (.var 791) z hm; simp [Term.vars, h1] at this))))

private theorem ok7_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok7 i).freeVars := by
  by_cases h0 : z = 790; · exact not_mem_freeVars_all (Or.inl h0)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h1 : z = 791; · exact not_mem_freeVars_all (Or.inl h1)
  refine not_mem_freeVars_all (Or.inr ?_)
  by_cases h2 : z = 792; · exact not_mem_freeVars_all (Or.inl h2)
  refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
    (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h0]))
    (not_mem_freeVars_and (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h1]))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h2])))))
    (not_mem_freeVars_and (fun hm => by
      have := (pairT_vars (pairT (.var 790) (.var 791)) (.var 792) z).mp (hornDerivable_freeVars safeSubstOBody_valid _ z hm)
      simp only [pairT_vars] at this
      simp [Term.vars, h0, h1, h2] at this)
    (not_mem_freeVars_and (fun hm => by have := hornDerivable_freeVars isTermOBody_valid (.var 791) z hm; simp [Term.vars, h1] at this)
      (fun hm => by have := hornDerivable_freeVars isFormOBody_valid (.var 792) z hm; simp [Term.vars, h2] at this)))))

private theorem ok8_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) : z ∉ (ok8 i).freeVars := by
  by_cases h790 : z = 790
  · exact not_mem_freeVars_all (Or.inl h790)
  · refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (not_mem_freeVars_and
      (slot_not_free (by omega) hz11 hi (by rw [term_vars_num]; simp))
      (slot_not_free (by omega) hz11 hi (by simp [Term.vars, h790]))) ?_))
    intro hm; have := hornDerivable_freeVars isFormOBody_valid (.var 790) z hm; simp [Term.vars, h790] at this

theorem syntaxRowOk_not_free {z : Nat} {i : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) :
    z ∉ (SyntaxRowOk i).freeVars :=
  not_mem_freeVars_and (ok1_not_free hz11 hi)
  (not_mem_freeVars_and (ok2_not_free hz11 hi)
  (not_mem_freeVars_and (ok3_not_free hz11 hi)
  (not_mem_freeVars_and (ok4_not_free hz11 hi)
  (not_mem_freeVars_and (ok5_not_free hz11 hi)
  (not_mem_freeVars_and (ok6_not_free hz11 hi)
  (not_mem_freeVars_and (ok7_not_free hz11 hi) (ok8_not_free hz11 hi)))))))

theorem syntaxRowOk_safe {z : Nat} {s i : Term} (hs : TermBelow 790 s) (hs21 : 21 ∉ s.vars) :
    SafeSubst z s (SyntaxRowOk i) := by
  have hs8 : TermBelow 800 s := termBelow_mono (by omega) hs
  have h790 : 790 ∉ s.vars := termBelow_not_mem hs (by omega)
  have h791 : 791 ∉ s.vars := termBelow_not_mem hs (by omega)
  have h792 : 792 ∉ s.vars := termBelow_not_mem hs (by omega)
  have h793 : 793 ∉ s.vars := termBelow_not_mem hs (by omega)
  have hb : ∀ f, AllBoundIn 800 906 f → SafeSubst z s f := fun f hf => safe_of_boundIn_below hf hs8
  refine ⟨Or.inr ⟨h790, ⟨⟨slot_safe hs21, slot_safe hs21⟩, hb _ (isTermO_boundIn _)⟩⟩,
    Or.inr ⟨h790, ⟨⟨slot_safe hs21, slot_safe hs21⟩, hb _ (isFormO_boundIn _)⟩⟩,
    Or.inr ⟨h790, Or.inr ⟨h791, Or.inr ⟨h792, Or.inr ⟨h793,
      ⟨⟨slot_safe hs21, slot_safe hs21, slot_safe hs21, slot_safe hs21, slot_safe hs21⟩,
        hb _ (substTO_boundIn _ _ _ _), hb _ (isTermO_boundIn _), hb _ (isTermO_boundIn _), hb _ (isTermO_boundIn _)⟩⟩⟩⟩⟩,
    Or.inr ⟨h790, Or.inr ⟨h791, Or.inr ⟨h792, Or.inr ⟨h793,
      ⟨⟨slot_safe hs21, slot_safe hs21, slot_safe hs21, slot_safe hs21, slot_safe hs21⟩,
        hb _ (substFO_boundIn _ _ _ _), hb _ (isTermO_boundIn _), hb _ (isFormO_boundIn _), hb _ (isFormO_boundIn _)⟩⟩⟩⟩⟩,
    Or.inr ⟨h790, Or.inr ⟨h791, ⟨⟨slot_safe hs21, slot_safe hs21, slot_safe hs21⟩, hb _ (notFreeTO_boundIn _ _), hb _ (isTermO_boundIn _)⟩⟩⟩,
    Or.inr ⟨h790, Or.inr ⟨h791, ⟨⟨slot_safe hs21, slot_safe hs21, slot_safe hs21⟩, hb _ (notFreeFO_boundIn _ _), hb _ (isFormO_boundIn _)⟩⟩⟩,
    Or.inr ⟨h790, Or.inr ⟨h791, Or.inr ⟨h792, ⟨⟨slot_safe hs21, slot_safe hs21, slot_safe hs21, slot_safe hs21⟩,
      hb _ (safeSubstO_boundIn _ _ _), hb _ (isTermO_boundIn _), hb _ (isFormO_boundIn _)⟩⟩⟩⟩,
    Or.inr ⟨h790, ⟨⟨slot_safe hs21, slot_safe hs21⟩, hb _ (isFormO_boundIn _)⟩⟩⟩

theorem syntaxRowOk_subst {z : Nat} {s i : Term} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) (hz790 : z < 790) :
    (SyntaxRowOk i).subst z s = SyntaxRowOk (i.subst z s) := by
  simp only [SyntaxRowOk, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8,
    form_subst_and, Form.subst,
    show (790 : Nat) ≠ z by omega, show (791 : Nat) ≠ z by omega, show (792 : Nat) ≠ z by omega, show (793 : Nat) ≠ z by omega,
    slot0_subst z hz11 hz21, slot1_subst z hz11 hz21, slot2_subst z hz11 hz21, slot3_subst z hz11 hz21, slot4_subst z hz11 hz21, ND.term_subst_num,
    isTermO_subst (x := z) (Or.inl (by omega)), isFormO_subst (x := z) (Or.inl (by omega)),
    substTO_subst (z := z) (Or.inl (by omega)), substFO_subst (z := z) (Or.inl (by omega)),
    notFreeTO_subst (z := z) (Or.inl (by omega)), notFreeFO_subst (z := z) (Or.inl (by omega)),
    safeSubstO_subst (z := z) (Or.inl (by omega)), Term.subst, ↓reduceIte]

/-! ### Constructors (`mk_syntaxRowOk_1..8`) & Eliminators (`use_syntaxRowOk_1..8`) -/

private theorem ok1_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 1) :
    Prov [slot 0 i (.num k)] (ok1 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead)))

private theorem ok2_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 2) :
    Prov [slot 0 i (.num k)] (ok2 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead)))

private theorem ok3_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 3) :
    Prov [slot 0 i (.num k)] (ok3 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 791 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 792 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 793 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead))))))

private theorem ok4_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 4) :
    Prov [slot 0 i (.num k)] (ok4 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 791 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 792 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 793 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead))))))

private theorem ok5_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 5) :
    Prov [slot 0 i (.num k)] (ok5 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 791 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead))))

private theorem ok6_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 6) :
    Prov [slot 0 i (.num k)] (ok6 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 791 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead))))

private theorem ok7_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 7) :
    Prov [slot 0 i (.num k)] (ok7 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 791 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
  (allI 792 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead)))))

private theorem ok8_vac {i : Term} {k : Nat} (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (hk : k ≠ 8) :
    Prov [slot 0 i (.num k)] (ok8 i) :=
  allI 790 (freshInCtx_cons (slot_not_free (by omega) (by omega) (termBelow_not_mem hi (by omega)) (by rw [term_vars_num]; simp)) (freshInCtx_nil _))
    (impI (slot0_ne_contra hi21 hk (weakHead assumeHead) (andEL assumeHead)))

private theorem lift1_slot0 {Γ : List Form} {i : Term} {k : Nat} {q : Form}
    (h0 : Prov Γ (slot 0 i (.num k))) (h : Prov [slot 0 i (.num k)] q) : Prov Γ q :=
  cut h0 (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) h)

private theorem mk_syntaxRowOk_1 {Γ : List Form} {i a : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars)
    (h0 : Prov Γ (slot 0 i (.num 1))) (h1 : Prov Γ (slot 1 i a)) (hT : Prov Γ (IsTermO a)) :
    Prov Γ (SyntaxRowOk i) := by
  have hok1 : Prov [IsTermO a, slot 1 i a] (ok1 i) :=
    allI 790 (ctxFreeBelow_fresh (ctxFreeBelow_cons (allFreeBelow_horn isTermOBody_valid ha)
      (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha) (ctxFreeBelow_nil 790))) (by omega))
      (impI (isTermO_congr (termBelow_mono (by omega) ha) (tbV8 790)
        (slot_unique (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andER assumeHead))
        (weakHead assumeHead)))
  refine andI (cut h1 (cut (weakHead hT) (weakSub (by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · cases List.mem_singleton.mp hm; exact List.mem_cons_of_mem _ List.mem_cons_self) hok1)))
    (andI (lift1_slot0 h0 (ok2_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok3_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok4_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok5_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok6_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok7_vac hi hi21 (by omega))) (lift1_slot0 h0 (ok8_vac hi hi21 (by omega)))))))))

private theorem mk_syntaxRowOk_2 {Γ : List Form} {i a : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars)
    (h0 : Prov Γ (slot 0 i (.num 2))) (h1 : Prov Γ (slot 1 i a)) (hF : Prov Γ (IsFormO a)) :
    Prov Γ (SyntaxRowOk i) := by
  have hok2 : Prov [IsFormO a, slot 1 i a] (ok2 i) :=
    allI 790 (ctxFreeBelow_fresh (ctxFreeBelow_cons (allFreeBelow_horn isFormOBody_valid ha)
      (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha) (ctxFreeBelow_nil 790))) (by omega))
      (impI (isFormO_congr (termBelow_mono (by omega) ha) (tbV8 790)
        (slot_unique (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andER assumeHead))
        (weakHead assumeHead)))
  refine andI (lift1_slot0 h0 (ok1_vac hi hi21 (by omega)))
    (andI (cut h1 (cut (weakHead hF) (weakSub (by
      intro f hf; rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · cases List.mem_singleton.mp hm; exact List.mem_cons_of_mem _ List.mem_cons_self) hok2)))
    (andI (lift1_slot0 h0 (ok3_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok4_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok5_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok6_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok7_vac hi hi21 (by omega))) (lift1_slot0 h0 (ok8_vac hi hi21 (by omega)))))))))

private theorem mk_syntaxRowOk_3 {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 790 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 790 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 790 b) (hb21 : 21 ∉ b.vars)
    (h0 : Prov Γ (slot 0 i (.num 3))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b))
    (hP : Prov Γ (.and (SubstTO x w a b) (.and (IsTermO w) (.and (IsTermO a) (IsTermO b))))) :
    Prov Γ (SyntaxRowOk i) := by
  let Δ := [.and (SubstTO x w a b) (.and (IsTermO w) (.and (IsTermO a) (IsTermO b))), slot 1 i x, slot 2 i w, slot 3 i a, slot 4 i b]
  have hΔ : CtxFreeBelow 790 Δ :=
    ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_horn substTOBody_valid (termBelow_pair4T hx hw ha hb))
      (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid hw) (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid ha) (allFreeBelow_horn isTermOBody_valid hb))))
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hx)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hw)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hb) (ctxFreeBelow_nil 790)))))
  have hok3 : Prov Δ (ok3 i) :=
    let headF := Form.and (slot 0 i (.num 3)) (.and (slot 1 i (.var 790)) (.and (slot 2 i (.var 791)) (.and (slot 3 i (.var 792)) (slot 4 i (.var 793)))))
    allI 790 (ctxFreeBelow_fresh hΔ (by omega)) (allI 791 (ctxFreeBelow_fresh hΔ (by omega))
    (allI 792 (ctxFreeBelow_fresh hΔ (by omega)) (allI 793 (ctxFreeBelow_fresh hΔ (by omega)) (impI (by
      have ex1 : Prov (headF :: Δ) (.eq x (.var 790)) := slot_unique (j := 1) (by omega) hi21 hx21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead))
      have ex2 : Prov (headF :: Δ) (.eq w (.var 791)) := slot_unique (j := 2) (by omega) hi21 hw21 (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (andEL (andER (andER assumeHead)))
      have ex3 : Prov (headF :: Δ) (.eq a (.var 792)) := slot_unique (j := 3) (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andEL (andER (andER (andER assumeHead))))
      have ex4 : Prov (headF :: Δ) (.eq b (.var 793)) := slot_unique (j := 4) (by omega) hi21 hb21 (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER (andER (andER (andER assumeHead))))
      exact andI (substTO_congr (termBelow_mono (by omega) hx) (termBelow_mono (by omega) hw) (termBelow_mono (by omega) ha) (termBelow_mono (by omega) hb)
          (tbV8 790) (tbV8 791) (tbV8 792) (tbV8 793) ex1 ex2 ex3 ex4 (andEL (weakHead assumeHead)))
        (andI (isTermO_congr (termBelow_mono (by omega) hw) (tbV8 791) ex2 (andEL (andER (weakHead assumeHead))))
        (andI (isTermO_congr (termBelow_mono (by omega) ha) (tbV8 792) ex3 (andEL (andER (andER (weakHead assumeHead)))))
          (isTermO_congr (termBelow_mono (by omega) hb) (tbV8 793) ex4 (andER (andER (andER (weakHead assumeHead))))))))))))
  have hok3Γ : Prov Γ (ok3 i) :=
    cut h4 (cut (weakHead h3) (cut (weakHead (weakHead h2)) (cut (weakHead (weakHead (weakHead h1)))
      (cut (weakHead (weakHead (weakHead (weakHead hP)))) (weakSub (by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hok3)))))
  exact andI (lift1_slot0 h0 (ok1_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok2_vac hi hi21 (by omega)))
    (andI hok3Γ
    (andI (lift1_slot0 h0 (ok4_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok5_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok6_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok7_vac hi hi21 (by omega))) (lift1_slot0 h0 (ok8_vac hi hi21 (by omega)))))))))

private theorem mk_syntaxRowOk_4 {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 790 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 790 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 790 b) (hb21 : 21 ∉ b.vars)
    (h0 : Prov Γ (slot 0 i (.num 4))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b))
    (hP : Prov Γ (.and (SubstFO x w a b) (.and (IsTermO w) (.and (IsFormO a) (IsFormO b))))) :
    Prov Γ (SyntaxRowOk i) := by
  let Δ := [.and (SubstFO x w a b) (.and (IsTermO w) (.and (IsFormO a) (IsFormO b))), slot 1 i x, slot 2 i w, slot 3 i a, slot 4 i b]
  have hΔ : CtxFreeBelow 790 Δ :=
    ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_horn substFOBody_valid (termBelow_pair4T hx hw ha hb))
      (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid hw) (allFreeBelow_and (allFreeBelow_horn isFormOBody_valid ha) (allFreeBelow_horn isFormOBody_valid hb))))
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hx)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hw)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hb) (ctxFreeBelow_nil 790)))))
  have hok4 : Prov Δ (ok4 i) :=
    let headF := Form.and (slot 0 i (.num 4)) (.and (slot 1 i (.var 790)) (.and (slot 2 i (.var 791)) (.and (slot 3 i (.var 792)) (slot 4 i (.var 793)))))
    allI 790 (ctxFreeBelow_fresh hΔ (by omega)) (allI 791 (ctxFreeBelow_fresh hΔ (by omega))
    (allI 792 (ctxFreeBelow_fresh hΔ (by omega)) (allI 793 (ctxFreeBelow_fresh hΔ (by omega)) (impI (by
      have ex1 : Prov (headF :: Δ) (.eq x (.var 790)) := slot_unique (j := 1) (by omega) hi21 hx21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead))
      have ex2 : Prov (headF :: Δ) (.eq w (.var 791)) := slot_unique (j := 2) (by omega) hi21 hw21 (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (andEL (andER (andER assumeHead)))
      have ex3 : Prov (headF :: Δ) (.eq a (.var 792)) := slot_unique (j := 3) (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andEL (andER (andER (andER assumeHead))))
      have ex4 : Prov (headF :: Δ) (.eq b (.var 793)) := slot_unique (j := 4) (by omega) hi21 hb21 (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER (andER (andER (andER assumeHead))))
      exact andI (substFO_congr (termBelow_mono (by omega) hx) (termBelow_mono (by omega) hw) (termBelow_mono (by omega) ha) (termBelow_mono (by omega) hb)
          (tbV8 790) (tbV8 791) (tbV8 792) (tbV8 793) ex1 ex2 ex3 ex4 (andEL (weakHead assumeHead)))
        (andI (isTermO_congr (termBelow_mono (by omega) hw) (tbV8 791) ex2 (andEL (andER (weakHead assumeHead))))
        (andI (isFormO_congr (termBelow_mono (by omega) ha) (tbV8 792) ex3 (andEL (andER (andER (weakHead assumeHead)))))
          (isFormO_congr (termBelow_mono (by omega) hb) (tbV8 793) ex4 (andER (andER (andER (weakHead assumeHead))))))))))))
  have hok4Γ : Prov Γ (ok4 i) :=
    cut h4 (cut (weakHead h3) (cut (weakHead (weakHead h2)) (cut (weakHead (weakHead (weakHead h1)))
      (cut (weakHead (weakHead (weakHead (weakHead hP)))) (weakSub (by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hok4)))))
  exact andI (lift1_slot0 h0 (ok1_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok2_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok3_vac hi hi21 (by omega)))
    (andI hok4Γ
    (andI (lift1_slot0 h0 (ok5_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok6_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok7_vac hi hi21 (by omega))) (lift1_slot0 h0 (ok8_vac hi hi21 (by omega)))))))))

private theorem mk_syntaxRowOk_5 {Γ : List Form} {i x a : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 790 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars)
    (h0 : Prov Γ (slot 0 i (.num 5))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a))
    (hP : Prov Γ (.and (NotFreeTO x a) (IsTermO a))) : Prov Γ (SyntaxRowOk i) := by
  let Δ := [.and (NotFreeTO x a) (IsTermO a), slot 1 i x, slot 2 i a]
  have hΔ : CtxFreeBelow 790 Δ :=
    ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_horn notFreeTOBody_valid (termBelow_pairT hx ha)) (allFreeBelow_horn isTermOBody_valid ha))
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hx) (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha) (ctxFreeBelow_nil 790)))
  have hok5 : Prov Δ (ok5 i) :=
    let headF := Form.and (slot 0 i (.num 5)) (.and (slot 1 i (.var 790)) (slot 2 i (.var 791)))
    allI 790 (ctxFreeBelow_fresh hΔ (by omega)) (allI 791 (ctxFreeBelow_fresh hΔ (by omega)) (impI (by
      have ex1 : Prov (headF :: Δ) (.eq x (.var 790)) := slot_unique (j := 1) (by omega) hi21 hx21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead))
      have ex2 : Prov (headF :: Δ) (.eq a (.var 791)) := slot_unique (j := 2) (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (andER (andER assumeHead))
      exact andI (notFreeTO_congr (termBelow_mono (by omega) hx) (termBelow_mono (by omega) ha) (tbV8 790) (tbV8 791) ex1 ex2 (andEL (weakHead assumeHead)))
        (isTermO_congr (termBelow_mono (by omega) ha) (tbV8 791) ex2 (andER (weakHead assumeHead))))))
  have hok5Γ : Prov Γ (ok5 i) :=
    cut h2 (cut (weakHead h1) (cut (weakHead (weakHead hP)) (weakSub (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
      cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hok5)))
  exact andI (lift1_slot0 h0 (ok1_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok2_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok3_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok4_vac hi hi21 (by omega)))
    (andI hok5Γ
    (andI (lift1_slot0 h0 (ok6_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok7_vac hi hi21 (by omega))) (lift1_slot0 h0 (ok8_vac hi hi21 (by omega)))))))))

private theorem mk_syntaxRowOk_6 {Γ : List Form} {i x a : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 790 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars)
    (h0 : Prov Γ (slot 0 i (.num 6))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a))
    (hP : Prov Γ (.and (NotFreeFO x a) (IsFormO a))) : Prov Γ (SyntaxRowOk i) := by
  let Δ := [.and (NotFreeFO x a) (IsFormO a), slot 1 i x, slot 2 i a]
  have hΔ : CtxFreeBelow 790 Δ :=
    ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_horn notFreeFOBody_valid (termBelow_pairT hx ha)) (allFreeBelow_horn isFormOBody_valid ha))
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hx) (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha) (ctxFreeBelow_nil 790)))
  have hok6 : Prov Δ (ok6 i) :=
    let headF := Form.and (slot 0 i (.num 6)) (.and (slot 1 i (.var 790)) (slot 2 i (.var 791)))
    allI 790 (ctxFreeBelow_fresh hΔ (by omega)) (allI 791 (ctxFreeBelow_fresh hΔ (by omega)) (impI (by
      have ex1 : Prov (headF :: Δ) (.eq x (.var 790)) := slot_unique (j := 1) (by omega) hi21 hx21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead))
      have ex2 : Prov (headF :: Δ) (.eq a (.var 791)) := slot_unique (j := 2) (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (andER (andER assumeHead))
      exact andI (notFreeFO_congr (termBelow_mono (by omega) hx) (termBelow_mono (by omega) ha) (tbV8 790) (tbV8 791) ex1 ex2 (andEL (weakHead assumeHead)))
        (isFormO_congr (termBelow_mono (by omega) ha) (tbV8 791) ex2 (andER (weakHead assumeHead))))))
  have hok6Γ : Prov Γ (ok6 i) :=
    cut h2 (cut (weakHead h1) (cut (weakHead (weakHead hP)) (weakSub (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
      cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hok6)))
  exact andI (lift1_slot0 h0 (ok1_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok2_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok3_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok4_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok5_vac hi hi21 (by omega)))
    (andI hok6Γ
    (andI (lift1_slot0 h0 (ok7_vac hi hi21 (by omega))) (lift1_slot0 h0 (ok8_vac hi hi21 (by omega)))))))))

private theorem mk_syntaxRowOk_7 {Γ : List Form} {i x w a : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 790 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 790 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars)
    (h0 : Prov Γ (slot 0 i (.num 7))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w)) (h3 : Prov Γ (slot 3 i a))
    (hP : Prov Γ (.and (SafeSubstO x w a) (.and (IsTermO w) (IsFormO a)))) : Prov Γ (SyntaxRowOk i) := by
  let Δ := [.and (SafeSubstO x w a) (.and (IsTermO w) (IsFormO a)), slot 1 i x, slot 2 i w, slot 3 i a]
  have hΔ : CtxFreeBelow 790 Δ :=
    ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T hx hw ha))
      (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid hw) (allFreeBelow_horn isFormOBody_valid ha)))
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hx)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi hw)
    (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha) (ctxFreeBelow_nil 790))))
  have hok7 : Prov Δ (ok7 i) :=
    let headF := Form.and (slot 0 i (.num 7)) (.and (slot 1 i (.var 790)) (.and (slot 2 i (.var 791)) (slot 3 i (.var 792))))
    allI 790 (ctxFreeBelow_fresh hΔ (by omega)) (allI 791 (ctxFreeBelow_fresh hΔ (by omega))
    (allI 792 (ctxFreeBelow_fresh hΔ (by omega)) (impI (by
      have ex1 : Prov (headF :: Δ) (.eq x (.var 790)) := slot_unique (j := 1) (by omega) hi21 hx21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead))
      have ex2 : Prov (headF :: Δ) (.eq w (.var 791)) := slot_unique (j := 2) (by omega) hi21 hw21 (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (andEL (andER (andER assumeHead)))
      have ex3 : Prov (headF :: Δ) (.eq a (.var 792)) := slot_unique (j := 3) (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andER (andER (andER assumeHead)))
      exact andI (safeSubstO_congr (termBelow_mono (by omega) hx) (termBelow_mono (by omega) hw) (termBelow_mono (by omega) ha)
          (tbV8 790) (tbV8 791) (tbV8 792) ex1 ex2 ex3 (andEL (weakHead assumeHead)))
        (andI (isTermO_congr (termBelow_mono (by omega) hw) (tbV8 791) ex2 (andEL (andER (weakHead assumeHead))))
          (isFormO_congr (termBelow_mono (by omega) ha) (tbV8 792) ex3 (andER (andER (weakHead assumeHead)))))))))
  have hok7Γ : Prov Γ (ok7 i) :=
    cut h3 (cut (weakHead h2) (cut (weakHead (weakHead h1)) (cut (weakHead (weakHead (weakHead hP))) (weakSub (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hok7))))
  exact andI (lift1_slot0 h0 (ok1_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok2_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok3_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok4_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok5_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok6_vac hi hi21 (by omega)))
    (andI hok7Γ (lift1_slot0 h0 (ok8_vac hi hi21 (by omega)))))))))

private theorem mk_syntaxRowOk_8 {Γ : List Form} {i a : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars) (ha : TermBelow 790 a) (ha21 : 21 ∉ a.vars)
    (h0 : Prov Γ (slot 0 i (.num 8))) (h1 : Prov Γ (slot 1 i a)) (hF : Prov Γ (IsFormO a)) :
    Prov Γ (SyntaxRowOk i) := by
  have hok8 : Prov [IsFormO a, slot 1 i a] (ok8 i) :=
    allI 790 (ctxFreeBelow_fresh (ctxFreeBelow_cons (allFreeBelow_horn isFormOBody_valid ha)
      (ctxFreeBelow_cons (slot_freeBelow (by omega) (by omega) hi ha) (ctxFreeBelow_nil 790))) (by omega))
      (impI (isFormO_congr (termBelow_mono (by omega) ha) (tbV8 790)
        (slot_unique (by omega) hi21 ha21 (by simp [Term.vars]) (weakHead (weakHead assumeHead)) (andER assumeHead))
        (weakHead assumeHead)))
  exact andI (lift1_slot0 h0 (ok1_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok2_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok3_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok4_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok5_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok6_vac hi hi21 (by omega)))
    (andI (lift1_slot0 h0 (ok7_vac hi hi21 (by omega)))
      (cut h1 (cut (weakHead hF) (weakSub (by
        intro f hf; rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · cases List.mem_singleton.mp hm; exact List.mem_cons_of_mem _ List.mem_cons_self) hok8)))))))))

/-- General elimination of `SyntaxRowOk i` for any `TermBelow 800` arguments (with `21 ∉ vars`). -/
theorem use_syntaxRowOk_1 {Γ : List Form} {i a : Term}
    (hi : TermBelow 790 i) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hok : Prov Γ (SyntaxRowOk i)) (h0 : Prov Γ (slot 0 i (.num 1))) (h1 : Prov Γ (slot 1 i a)) :
    Prov Γ (IsTermO a) := by
  have hr : Prov [ok1 i] (.all 906 (.imp (.and (slot 0 i (.num 1)) (slot 1 i (.var 906))) (IsTermO (.var 906)))) := by
    refine allI 906 (freshInCtx_cons (ok1_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_
    have he := allE' (assumeHead : Prov [ok1 i] (ok1 i)) (.var 906) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
      safe_of_boundIn_above (isTermO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), ND.term_subst_num,
      isTermO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at he
    exact he
  have h1' := allE' (cut (andEL hok) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)) a ⟨⟨slot_safe ha21, slot_safe ha21⟩, safe_of_boundIn_below (isTermO_boundIn _) ha⟩
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), ND.term_subst_num,
    isTermO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 906 a (termBelow_not_mem hi (by omega))] at h1'
  exact impE h1' (andI h0 h1)

theorem use_syntaxRowOk_2 {Γ : List Form} {i a : Term}
    (hi : TermBelow 790 i) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hok : Prov Γ (SyntaxRowOk i)) (h0 : Prov Γ (slot 0 i (.num 2))) (h1 : Prov Γ (slot 1 i a)) :
    Prov Γ (IsFormO a) := by
  have hr : Prov [ok2 i] (.all 906 (.imp (.and (slot 0 i (.num 2)) (slot 1 i (.var 906))) (IsFormO (.var 906)))) := by
    refine allI 906 (freshInCtx_cons (ok2_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_
    have he := allE' (assumeHead : Prov [ok2 i] (ok2 i)) (.var 906) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
      safe_of_boundIn_above (isFormO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), ND.term_subst_num,
      isFormO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at he
    exact he
  have h1' := allE' (cut (andEL (andER hok)) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)) a ⟨⟨slot_safe ha21, slot_safe ha21⟩, safe_of_boundIn_below (isFormO_boundIn _) ha⟩
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 906 a (termBelow_not_mem hi (by omega))] at h1'
  exact impE h1' (andI h0 h1)

theorem use_syntaxRowOk_3 {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 790 i) (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 800 b) (hb21 : 21 ∉ b.vars)
    (hok : Prov Γ (SyntaxRowOk i))
    (h0 : Prov Γ (slot 0 i (.num 3))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b)) :
    Prov Γ (.and (SubstTO x w a b) (.and (IsTermO w) (.and (IsTermO a) (IsTermO b)))) := by
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  have hr : Prov [ok3 i] (.all 906 (.all 907 (.all 908 (.all 909
      (.imp (.and (slot 0 i (.num 3)) (.and (slot 1 i (.var 906)) (.and (slot 2 i (.var 907)) (.and (slot 3 i (.var 908)) (slot 4 i (.var 909))))))
        (.and (SubstTO (.var 906) (.var 907) (.var 908) (.var 909)) (.and (IsTermO (.var 907)) (.and (IsTermO (.var 908)) (IsTermO (.var 909)))))))))) := by
    refine allI 906 (freshInCtx_cons (ok3_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 907 (freshInCtx_cons (ok3_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 908 (freshInCtx_cons (ok3_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 909 (freshInCtx_cons (ok3_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_)))
    have e0 := allE' (assumeHead : Prov [ok3 i] (ok3 i)) (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 906 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _,
        hsfA 906 (by omega) _ (isTermO_boundIn _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), slot2_subst 790 (by omega) (by omega), slot3_subst 790 (by omega) (by omega), slot4_subst 790 (by omega) (by omega), ND.term_subst_num,
      substTO_subst (z := 790) (Or.inl (by omega)), isTermO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (791 : Nat) ≠ 790 by omega, show (792 : Nat) ≠ 790 by omega, show (793 : Nat) ≠ 790 by omega,
      term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at e0
    have e1 := allE' e0 (.var 907) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 907 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _,
        hsfA 907 (by omega) _ (isTermO_boundIn _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 791 (by omega) (by omega), slot1_subst 791 (by omega) (by omega), slot2_subst 791 (by omega) (by omega), slot3_subst 791 (by omega) (by omega), slot4_subst 791 (by omega) (by omega), ND.term_subst_num,
      substTO_subst (z := 791) (Or.inl (by omega)), isTermO_subst (x := 791) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (792 : Nat) ≠ 791 by omega, show (793 : Nat) ≠ 791 by omega, show (906 : Nat) ≠ 791 by omega,
      term_subst_of_not_free i 791 (.var 907) (termBelow_not_mem hi (by omega))] at e1
    have e2 := allE' e1 (.var 908) (Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 908 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _,
        hsfA 908 (by omega) _ (isTermO_boundIn _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 792 (by omega) (by omega), slot1_subst 792 (by omega) (by omega), slot2_subst 792 (by omega) (by omega), slot3_subst 792 (by omega) (by omega), slot4_subst 792 (by omega) (by omega), ND.term_subst_num,
      substTO_subst (z := 792) (Or.inl (by omega)), isTermO_subst (x := 792) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (793 : Nat) ≠ 792 by omega, show (906 : Nat) ≠ 792 by omega, show (907 : Nat) ≠ 792 by omega,
      term_subst_of_not_free i 792 (.var 908) (termBelow_not_mem hi (by omega))] at e2
    have e3 := allE' e2 (.var 909) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 909 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 909 (by omega) _ (isTermO_boundIn _) _,
        hsfA 909 (by omega) _ (isTermO_boundIn _) _, hsfA 909 (by omega) _ (isTermO_boundIn _) _⟩
    simp only [Form.subst, form_subst_and, slot0_subst 793 (by omega) (by omega), slot1_subst 793 (by omega) (by omega), slot2_subst 793 (by omega) (by omega), slot3_subst 793 (by omega) (by omega), slot4_subst 793 (by omega) (by omega), ND.term_subst_num,
      substTO_subst (z := 793) (Or.inl (by omega)), isTermO_subst (x := 793) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (906 : Nat) ≠ 793 by omega, show (907 : Nat) ≠ 793 by omega, show (908 : Nat) ≠ 793 by omega,
      term_subst_of_not_free i 793 (.var 909) (termBelow_not_mem hi (by omega))] at e3
    exact e3
  have q0 := cut (andEL (andER (andER hok))) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)
  have q1 := allE' q0 x (Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨⟨slot_safe hx21, slot_safe hx21, slot_safe hx21, slot_safe hx21, slot_safe hx21⟩,
      safe_of_boundIn_below (substTO_boundIn _ _ _ _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx,
      safe_of_boundIn_below (isTermO_boundIn _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), slot3_subst 906 (by omega) (by omega), slot4_subst 906 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    term_subst_of_not_free i 906 x (termBelow_not_mem hi (by omega))] at q1
  have q2 := allE' q1 w (Or.inr ⟨termBelow_not_mem hw (by omega), Or.inr ⟨termBelow_not_mem hw (by omega),
    ⟨⟨slot_safe hw21, slot_safe hw21, slot_safe hw21, slot_safe hw21, slot_safe hw21⟩,
      safe_of_boundIn_below (substTO_boundIn _ _ _ _) hw, safe_of_boundIn_below (isTermO_boundIn _) hw,
      safe_of_boundIn_below (isTermO_boundIn _) hw, safe_of_boundIn_below (isTermO_boundIn _) hw⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), slot3_subst 907 (by omega) (by omega), slot4_subst 907 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega,
    term_subst_of_not_free i 907 w (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 907 w (termBelow_not_mem hx (by omega))] at q2
  have q3 := allE' q2 a (Or.inr ⟨termBelow_not_mem ha (by omega),
    ⟨⟨slot_safe ha21, slot_safe ha21, slot_safe ha21, slot_safe ha21, slot_safe ha21⟩,
      safe_of_boundIn_below (substTO_boundIn _ _ _ _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha,
      safe_of_boundIn_below (isTermO_boundIn _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), slot3_subst 908 (by omega) (by omega), slot4_subst 908 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 908) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free i 908 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 908 a (termBelow_not_mem hw (by omega))] at q3
  have q4 := allE' q3 b
    ⟨⟨slot_safe hb21, slot_safe hb21, slot_safe hb21, slot_safe hb21, slot_safe hb21⟩,
      safe_of_boundIn_below (substTO_boundIn _ _ _ _) hb, safe_of_boundIn_below (isTermO_boundIn _) hb,
      safe_of_boundIn_below (isTermO_boundIn _) hb, safe_of_boundIn_below (isTermO_boundIn _) hb⟩
  simp only [Form.subst, form_subst_and, slot0_subst 909 (by omega) (by omega), slot1_subst 909 (by omega) (by omega), slot2_subst 909 (by omega) (by omega), slot3_subst 909 (by omega) (by omega), slot4_subst 909 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 909) (Or.inr (by omega)), isTermO_subst (x := 909) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 909 b (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 909 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 909 b (termBelow_not_mem hw (by omega)), term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega))] at q4
  exact impE q4 (andI h0 (andI h1 (andI h2 (andI h3 h4))))

theorem use_syntaxRowOk_4 {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 790 i) (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 800 b) (hb21 : 21 ∉ b.vars)
    (hok : Prov Γ (SyntaxRowOk i))
    (h0 : Prov Γ (slot 0 i (.num 4))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b)) :
    Prov Γ (.and (SubstFO x w a b) (.and (IsTermO w) (.and (IsFormO a) (IsFormO b)))) := by
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  have hr : Prov [ok4 i] (.all 906 (.all 907 (.all 908 (.all 909
      (.imp (.and (slot 0 i (.num 4)) (.and (slot 1 i (.var 906)) (.and (slot 2 i (.var 907)) (.and (slot 3 i (.var 908)) (slot 4 i (.var 909))))))
        (.and (SubstFO (.var 906) (.var 907) (.var 908) (.var 909)) (.and (IsTermO (.var 907)) (.and (IsFormO (.var 908)) (IsFormO (.var 909)))))))))) := by
    refine allI 906 (freshInCtx_cons (ok4_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 907 (freshInCtx_cons (ok4_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 908 (freshInCtx_cons (ok4_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 909 (freshInCtx_cons (ok4_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_)))
    have e0 := allE' (assumeHead : Prov [ok4 i] (ok4 i)) (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 906 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _,
        hsfA 906 (by omega) _ (isFormO_boundIn _) _, hsfA 906 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), slot2_subst 790 (by omega) (by omega), slot3_subst 790 (by omega) (by omega), slot4_subst 790 (by omega) (by omega), ND.term_subst_num,
      substFO_subst (z := 790) (Or.inl (by omega)), isTermO_subst (x := 790) (Or.inl (by omega)), isFormO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (791 : Nat) ≠ 790 by omega, show (792 : Nat) ≠ 790 by omega, show (793 : Nat) ≠ 790 by omega,
      term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at e0
    have e1 := allE' e0 (.var 907) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 907 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _,
        hsfA 907 (by omega) _ (isFormO_boundIn _) _, hsfA 907 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 791 (by omega) (by omega), slot1_subst 791 (by omega) (by omega), slot2_subst 791 (by omega) (by omega), slot3_subst 791 (by omega) (by omega), slot4_subst 791 (by omega) (by omega), ND.term_subst_num,
      substFO_subst (z := 791) (Or.inl (by omega)), isTermO_subst (x := 791) (Or.inl (by omega)), isFormO_subst (x := 791) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (792 : Nat) ≠ 791 by omega, show (793 : Nat) ≠ 791 by omega, show (906 : Nat) ≠ 791 by omega,
      term_subst_of_not_free i 791 (.var 907) (termBelow_not_mem hi (by omega))] at e1
    have e2 := allE' e1 (.var 908) (Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 908 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _,
        hsfA 908 (by omega) _ (isFormO_boundIn _) _, hsfA 908 (by omega) _ (isFormO_boundIn _) _⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 792 (by omega) (by omega), slot1_subst 792 (by omega) (by omega), slot2_subst 792 (by omega) (by omega), slot3_subst 792 (by omega) (by omega), slot4_subst 792 (by omega) (by omega), ND.term_subst_num,
      substFO_subst (z := 792) (Or.inl (by omega)), isTermO_subst (x := 792) (Or.inl (by omega)), isFormO_subst (x := 792) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (793 : Nat) ≠ 792 by omega, show (906 : Nat) ≠ 792 by omega, show (907 : Nat) ≠ 792 by omega,
      term_subst_of_not_free i 792 (.var 908) (termBelow_not_mem hi (by omega))] at e2
    have e3 := allE' e2 (.var 909) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 909 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 909 (by omega) _ (isTermO_boundIn _) _,
        hsfA 909 (by omega) _ (isFormO_boundIn _) _, hsfA 909 (by omega) _ (isFormO_boundIn _) _⟩
    simp only [Form.subst, form_subst_and, slot0_subst 793 (by omega) (by omega), slot1_subst 793 (by omega) (by omega), slot2_subst 793 (by omega) (by omega), slot3_subst 793 (by omega) (by omega), slot4_subst 793 (by omega) (by omega), ND.term_subst_num,
      substFO_subst (z := 793) (Or.inl (by omega)), isTermO_subst (x := 793) (Or.inl (by omega)), isFormO_subst (x := 793) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (906 : Nat) ≠ 793 by omega, show (907 : Nat) ≠ 793 by omega, show (908 : Nat) ≠ 793 by omega,
      term_subst_of_not_free i 793 (.var 909) (termBelow_not_mem hi (by omega))] at e3
    exact e3
  have q0 := cut (andEL (andER (andER (andER hok)))) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)
  have q1 := allE' q0 x (Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨⟨slot_safe hx21, slot_safe hx21, slot_safe hx21, slot_safe hx21, slot_safe hx21⟩,
      safe_of_boundIn_below (substFO_boundIn _ _ _ _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx,
      safe_of_boundIn_below (isFormO_boundIn _) hx, safe_of_boundIn_below (isFormO_boundIn _) hx⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), slot3_subst 906 (by omega) (by omega), slot4_subst 906 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    term_subst_of_not_free i 906 x (termBelow_not_mem hi (by omega))] at q1
  have q2 := allE' q1 w (Or.inr ⟨termBelow_not_mem hw (by omega), Or.inr ⟨termBelow_not_mem hw (by omega),
    ⟨⟨slot_safe hw21, slot_safe hw21, slot_safe hw21, slot_safe hw21, slot_safe hw21⟩,
      safe_of_boundIn_below (substFO_boundIn _ _ _ _) hw, safe_of_boundIn_below (isTermO_boundIn _) hw,
      safe_of_boundIn_below (isFormO_boundIn _) hw, safe_of_boundIn_below (isFormO_boundIn _) hw⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), slot3_subst 907 (by omega) (by omega), slot4_subst 907 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega,
    term_subst_of_not_free i 907 w (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 907 w (termBelow_not_mem hx (by omega))] at q2
  have q3 := allE' q2 a (Or.inr ⟨termBelow_not_mem ha (by omega),
    ⟨⟨slot_safe ha21, slot_safe ha21, slot_safe ha21, slot_safe ha21, slot_safe ha21⟩,
      safe_of_boundIn_below (substFO_boundIn _ _ _ _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha,
      safe_of_boundIn_below (isFormO_boundIn _) ha, safe_of_boundIn_below (isFormO_boundIn _) ha⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), slot3_subst 908 (by omega) (by omega), slot4_subst 908 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 908) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free i 908 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 908 a (termBelow_not_mem hw (by omega))] at q3
  have q4 := allE' q3 b
    ⟨⟨slot_safe hb21, slot_safe hb21, slot_safe hb21, slot_safe hb21, slot_safe hb21⟩,
      safe_of_boundIn_below (substFO_boundIn _ _ _ _) hb, safe_of_boundIn_below (isTermO_boundIn _) hb,
      safe_of_boundIn_below (isFormO_boundIn _) hb, safe_of_boundIn_below (isFormO_boundIn _) hb⟩
  simp only [Form.subst, form_subst_and, slot0_subst 909 (by omega) (by omega), slot1_subst 909 (by omega) (by omega), slot2_subst 909 (by omega) (by omega), slot3_subst 909 (by omega) (by omega), slot4_subst 909 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 909) (Or.inr (by omega)), isTermO_subst (x := 909) (Or.inr (by omega)), isFormO_subst (x := 909) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 909 b (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 909 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 909 b (termBelow_not_mem hw (by omega)), term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega))] at q4
  exact impE q4 (andI h0 (andI h1 (andI h2 (andI h3 h4))))

theorem use_syntaxRowOk_5 {Γ : List Form} {i x a : Term}
    (hi : TermBelow 790 i) (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hok : Prov Γ (SyntaxRowOk i)) (h0 : Prov Γ (slot 0 i (.num 5))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a)) :
    Prov Γ (.and (NotFreeTO x a) (IsTermO a)) := by
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  have hr : Prov [ok5 i] (.all 906 (.all 907 (.imp (.and (slot 0 i (.num 5)) (.and (slot 1 i (.var 906)) (slot 2 i (.var 907))))
      (.and (NotFreeTO (.var 906) (.var 907)) (IsTermO (.var 907)))))) := by
    refine allI 906 (freshInCtx_cons (ok5_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 907 (freshInCtx_cons (ok5_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_)
    have e0 := allE' (assumeHead : Prov [ok5 i] (ok5 i)) (.var 906) (Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 906 (by omega) _ (notFreeTO_boundIn _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), slot2_subst 790 (by omega) (by omega), ND.term_subst_num,
      notFreeTO_subst (z := 790) (Or.inl (by omega)), isTermO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (791 : Nat) ≠ 790 by omega, term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at e0
    have e1 := allE' e0 (.var 907) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 907 (by omega) _ (notFreeTO_boundIn _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _⟩
    simp only [Form.subst, form_subst_and, slot0_subst 791 (by omega) (by omega), slot1_subst 791 (by omega) (by omega), slot2_subst 791 (by omega) (by omega), ND.term_subst_num,
      notFreeTO_subst (z := 791) (Or.inl (by omega)), isTermO_subst (x := 791) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (906 : Nat) ≠ 791 by omega, term_subst_of_not_free i 791 (.var 907) (termBelow_not_mem hi (by omega))] at e1
    exact e1
  have q0 := cut (andEL (andER (andER (andER (andER hok))))) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)
  have q1 := allE' q0 x (Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨⟨slot_safe hx21, slot_safe hx21, slot_safe hx21⟩, safe_of_boundIn_below (notFreeTO_boundIn _ _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, term_subst_of_not_free i 906 x (termBelow_not_mem hi (by omega))] at q1
  have q2 := allE' q1 a ⟨⟨slot_safe ha21, slot_safe ha21, slot_safe ha21⟩, safe_of_boundIn_below (notFreeTO_boundIn _ _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha⟩
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 907 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 907 a (termBelow_not_mem hx (by omega))] at q2
  exact impE q2 (andI h0 (andI h1 h2))

theorem use_syntaxRowOk_6 {Γ : List Form} {i x a : Term}
    (hi : TermBelow 790 i) (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hok : Prov Γ (SyntaxRowOk i)) (h0 : Prov Γ (slot 0 i (.num 6))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a)) :
    Prov Γ (.and (NotFreeFO x a) (IsFormO a)) := by
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  have hr : Prov [ok6 i] (.all 906 (.all 907 (.imp (.and (slot 0 i (.num 6)) (.and (slot 1 i (.var 906)) (slot 2 i (.var 907))))
      (.and (NotFreeFO (.var 906) (.var 907)) (IsFormO (.var 907)))))) := by
    refine allI 906 (freshInCtx_cons (ok6_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 907 (freshInCtx_cons (ok6_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_)
    have e0 := allE' (assumeHead : Prov [ok6 i] (ok6 i)) (.var 906) (Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 906 (by omega) _ (notFreeFO_boundIn _ _) _, hsfA 906 (by omega) _ (isFormO_boundIn _) _⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), slot2_subst 790 (by omega) (by omega), ND.term_subst_num,
      notFreeFO_subst (z := 790) (Or.inl (by omega)), isFormO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (791 : Nat) ≠ 790 by omega, term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at e0
    have e1 := allE' e0 (.var 907) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 907 (by omega) _ (notFreeFO_boundIn _ _) _, hsfA 907 (by omega) _ (isFormO_boundIn _) _⟩
    simp only [Form.subst, form_subst_and, slot0_subst 791 (by omega) (by omega), slot1_subst 791 (by omega) (by omega), slot2_subst 791 (by omega) (by omega), ND.term_subst_num,
      notFreeFO_subst (z := 791) (Or.inl (by omega)), isFormO_subst (x := 791) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (906 : Nat) ≠ 791 by omega, term_subst_of_not_free i 791 (.var 907) (termBelow_not_mem hi (by omega))] at e1
    exact e1
  have q0 := cut (andEL (andER (andER (andER (andER (andER hok)))))) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)
  have q1 := allE' q0 x (Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨⟨slot_safe hx21, slot_safe hx21, slot_safe hx21⟩, safe_of_boundIn_below (notFreeFO_boundIn _ _) hx, safe_of_boundIn_below (isFormO_boundIn _) hx⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 906) (Or.inr (by omega)), isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, term_subst_of_not_free i 906 x (termBelow_not_mem hi (by omega))] at q1
  have q2 := allE' q1 a ⟨⟨slot_safe ha21, slot_safe ha21, slot_safe ha21⟩, safe_of_boundIn_below (notFreeFO_boundIn _ _) ha, safe_of_boundIn_below (isFormO_boundIn _) ha⟩
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 907) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 907 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 907 a (termBelow_not_mem hx (by omega))] at q2
  exact impE q2 (andI h0 (andI h1 h2))

theorem use_syntaxRowOk_7 {Γ : List Form} {i x w a : Term}
    (hi : TermBelow 790 i) (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hok : Prov Γ (SyntaxRowOk i))
    (h0 : Prov Γ (slot 0 i (.num 7))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w)) (h3 : Prov Γ (slot 3 i a)) :
    Prov Γ (.and (SafeSubstO x w a) (.and (IsTermO w) (IsFormO a))) := by
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  have hr : Prov [ok7 i] (.all 906 (.all 907 (.all 908
      (.imp (.and (slot 0 i (.num 7)) (.and (slot 1 i (.var 906)) (.and (slot 2 i (.var 907)) (slot 3 i (.var 908)))))
        (.and (SafeSubstO (.var 906) (.var 907) (.var 908)) (.and (IsTermO (.var 907)) (IsFormO (.var 908)))))))) := by
    refine allI 906 (freshInCtx_cons (ok7_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 907 (freshInCtx_cons (ok7_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _))
      (allI 908 (freshInCtx_cons (ok7_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_))
    have e0 := allE' (assumeHead : Prov [ok7 i] (ok7 i)) (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 906 (by omega) _ (safeSubstO_boundIn _ _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _, hsfA 906 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), slot2_subst 790 (by omega) (by omega), slot3_subst 790 (by omega) (by omega), ND.term_subst_num,
      safeSubstO_subst (z := 790) (Or.inl (by omega)), isTermO_subst (x := 790) (Or.inl (by omega)), isFormO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (791 : Nat) ≠ 790 by omega, show (792 : Nat) ≠ 790 by omega, term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at e0
    have e1 := allE' e0 (.var 907) (Or.inr ⟨by simp [Term.vars],
      ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 907 (by omega) _ (safeSubstO_boundIn _ _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _, hsfA 907 (by omega) _ (isFormO_boundIn _) _⟩⟩)
    simp only [Form.subst, form_subst_and, slot0_subst 791 (by omega) (by omega), slot1_subst 791 (by omega) (by omega), slot2_subst 791 (by omega) (by omega), slot3_subst 791 (by omega) (by omega), ND.term_subst_num,
      safeSubstO_subst (z := 791) (Or.inl (by omega)), isTermO_subst (x := 791) (Or.inl (by omega)), isFormO_subst (x := 791) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (792 : Nat) ≠ 791 by omega, show (906 : Nat) ≠ 791 by omega, term_subst_of_not_free i 791 (.var 907) (termBelow_not_mem hi (by omega))] at e1
    have e2 := allE' e1 (.var 908) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
        hsfA 908 (by omega) _ (safeSubstO_boundIn _ _ _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _, hsfA 908 (by omega) _ (isFormO_boundIn _) _⟩
    simp only [Form.subst, form_subst_and, slot0_subst 792 (by omega) (by omega), slot1_subst 792 (by omega) (by omega), slot2_subst 792 (by omega) (by omega), slot3_subst 792 (by omega) (by omega), ND.term_subst_num,
      safeSubstO_subst (z := 792) (Or.inl (by omega)), isTermO_subst (x := 792) (Or.inl (by omega)), isFormO_subst (x := 792) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (906 : Nat) ≠ 792 by omega, show (907 : Nat) ≠ 792 by omega, term_subst_of_not_free i 792 (.var 908) (termBelow_not_mem hi (by omega))] at e2
    exact e2
  have q0 := cut (andEL (andER (andER (andER (andER (andER (andER hok))))))) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)
  have q1 := allE' q0 x (Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨⟨slot_safe hx21, slot_safe hx21, slot_safe hx21, slot_safe hx21⟩, safe_of_boundIn_below (safeSubstO_boundIn _ _ _) hx,
      safe_of_boundIn_below (isTermO_boundIn _) hx, safe_of_boundIn_below (isFormO_boundIn _) hx⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), slot3_subst 906 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, term_subst_of_not_free i 906 x (termBelow_not_mem hi (by omega))] at q1
  have q2 := allE' q1 w (Or.inr ⟨termBelow_not_mem hw (by omega),
    ⟨⟨slot_safe hw21, slot_safe hw21, slot_safe hw21, slot_safe hw21⟩, safe_of_boundIn_below (safeSubstO_boundIn _ _ _) hw,
      safe_of_boundIn_below (isTermO_boundIn _) hw, safe_of_boundIn_below (isFormO_boundIn _) hw⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), slot3_subst 907 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (908 : Nat) ≠ 907 by omega, term_subst_of_not_free i 907 w (termBelow_not_mem hi (by omega)),
    term_subst_of_not_free x 907 w (termBelow_not_mem hx (by omega))] at q2
  have q3 := allE' q2 a ⟨⟨slot_safe ha21, slot_safe ha21, slot_safe ha21, slot_safe ha21⟩, safe_of_boundIn_below (safeSubstO_boundIn _ _ _) ha,
      safe_of_boundIn_below (isTermO_boundIn _) ha, safe_of_boundIn_below (isFormO_boundIn _) ha⟩
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), slot3_subst 908 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 908) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 908 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 908 a (termBelow_not_mem hw (by omega))] at q3
  exact impE q3 (andI h0 (andI h1 (andI h2 h3)))

theorem use_syntaxRowOk_8 {Γ : List Form} {i a : Term}
    (hi : TermBelow 790 i) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hok : Prov Γ (SyntaxRowOk i)) (h0 : Prov Γ (slot 0 i (.num 8))) (h1 : Prov Γ (slot 1 i a)) :
    Prov Γ (IsFormO a) := by
  have hr : Prov [ok8 i] (.all 906 (.imp (.and (slot 0 i (.num 8)) (slot 1 i (.var 906))) (IsFormO (.var 906)))) := by
    refine allI 906 (freshInCtx_cons (ok8_not_free (by omega) (termBelow_not_mem hi (by omega))) (freshInCtx_nil _)) ?_
    have he := allE' (assumeHead : Prov [ok8 i] (ok8 i)) (.var 906) ⟨⟨slot_safe (by simp [Term.vars]), slot_safe (by simp [Term.vars])⟩,
      safe_of_boundIn_above (isFormO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩
    simp only [Form.subst, form_subst_and, slot0_subst 790 (by omega) (by omega), slot1_subst 790 (by omega) (by omega), ND.term_subst_num,
      isFormO_subst (x := 790) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free i 790 (.var 906) (termBelow_not_mem hi (by omega))] at he
    exact he
  have h1' := allE' (cut (andER (andER (andER (andER (andER (andER (andER hok))))))) (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hr)) a ⟨⟨slot_safe ha21, slot_safe ha21⟩, safe_of_boundIn_below (isFormO_boundIn _) ha⟩
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free i 906 a (termBelow_not_mem hi (by omega))] at h1'
  exact impE h1' (andI h0 h1)

theorem tbV790 (k : Nat) (hk : k < 790) : TermBelow 790 (.var k) := termBelow_var hk

/-! ### Premise-Extraction Helpers under Strong IH `∀ 22 < v11, SyntaxRowOk 22` -/

private abbrev strongIH : Form := Form.bAll 22 (.var 11) (SyntaxRowOk (.var 22))

private theorem ih_premise_core {Γ : List Form} {g : Goal} {q : Form}
    (hq20 : 20 ∉ q.freeVars)
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise g))
    (huse : Prov [row (.var 20) g, SyntaxRowOk (.var 20)] q) : Prov Γ q := by
  have hcore : Prov [premise g, strongIH] q := by
    refine bExE 20 (.var 11)
      (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl))
        (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], syntaxRowOk_not_free (by omega) (by simp [Term.vars])⟩))
          (freshInCtx_nil _)))
      hq20 assumeHead ?_
    have hok20 : Prov [.lt (.var 20) (.var 11), row (.var 20) g, premise g, strongIH] (SyntaxRowOk (.var 20)) := by
      have h1 : Prov [.lt (.var 20) (.var 11), row (.var 20) g, premise g, strongIH] _ := bAllE 22 (.var 11) (.var 20) (SyntaxRowOk (.var 22)) (by simp [Term.vars])
        (syntaxRowOk_safe (termBelow_var (x := 20) (by omega)) (by simp [Term.vars]))
        (weakHead (weakHead (weakHead assumeHead))) assumeHead
      rw [syntaxRowOk_subst (by omega) (by omega) (by omega)] at h1
      simpa [Term.subst] using h1
    exact cut hok20 (weakSub (by
      intro f hf; rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · cases List.mem_singleton.mp hm; exact List.mem_cons_self) huse)
  exact cut hIH (cut (weakHead hPrem) (weakSub (by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · cases List.mem_singleton.mp hm; exact List.mem_cons_of_mem _ List.mem_cons_self) hcore))

private theorem tb20_of_below20 {t : Term} (h : TermBelow 20 t) : TermBelow 800 t := termBelow_mono (by omega) h
private theorem n20_of_below20 {t : Term} (h : TermBelow 20 t) : 20 ∉ t.vars := termBelow_not_mem h (by omega)
private theorem n21_of_below20 {t : Term} (h : TermBelow 20 t) : 21 ∉ t.vars := termBelow_not_mem h (by omega)

private theorem termBelow_shift12 {a : CExpr} (h : StairCore.ObjectCon.termOK a = true) :
    TermBelow 20 (shift 12 a) :=
  StairCore.ObjectCon.shiftIn fun k hk => Nat.add_lt_add_left (StairCore.ObjectCon.termOK_exact h k hk) 12

private theorem ih_gT {Γ : List Form} {a : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gT a)))
    (hok : StairCore.ObjectCon.termOK a = true := by decide) : Prov Γ (IsTermO (shift 12 a)) :=
  have ha := termBelow_shift12 hok
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_horn isTermOBody_valid ha) (by omega)) hIH hPrem
    (use_syntaxRowOk_1 (tbV790 20 (by omega)) (tb20_of_below20 ha) (n21_of_below20 ha) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)))

private theorem ih_gF {Γ : List Form} {a : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gF a)))
    (hok : StairCore.ObjectCon.termOK a = true := by decide) : Prov Γ (IsFormO (shift 12 a)) :=
  have ha := termBelow_shift12 hok
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_horn isFormOBody_valid ha) (by omega)) hIH hPrem
    (use_syntaxRowOk_2 (tbV790 20 (by omega)) (tb20_of_below20 ha) (n21_of_below20 ha) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)))

private theorem ih_gST {Γ : List Form} {x w a b : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gST x w a b)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide) (hwk : StairCore.ObjectCon.termOK w = true := by decide)
    (hak : StairCore.ObjectCon.termOK a = true := by decide) (hbk : StairCore.ObjectCon.termOK b = true := by decide) :
    Prov Γ (.and (SubstTO (shift 12 x) (shift 12 w) (shift 12 a) (shift 12 b))
      (.and (IsTermO (shift 12 w)) (.and (IsTermO (shift 12 a)) (IsTermO (shift 12 b))))) :=
  have hx := termBelow_shift12 hxk; have hw := termBelow_shift12 hwk
  have ha := termBelow_shift12 hak; have hb := termBelow_shift12 hbk
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_and (allFreeBelow_horn substTOBody_valid (termBelow_pair4T hx hw ha hb))
      (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid hw) (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid ha) (allFreeBelow_horn isTermOBody_valid hb)))) (by omega))
    hIH hPrem
    (use_syntaxRowOk_3 (tbV790 20 (by omega)) (tb20_of_below20 hx) (n21_of_below20 hx) (tb20_of_below20 hw) (n21_of_below20 hw)
      (tb20_of_below20 ha) (n21_of_below20 ha) (tb20_of_below20 hb) (n21_of_below20 hb) (weakHead assumeHead)
      (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead)))
      (andEL (andER (andER (andER assumeHead)))) (andER (andER (andER (andER assumeHead)))))

private theorem ih_gSF {Γ : List Form} {x w a b : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gSF x w a b)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide) (hwk : StairCore.ObjectCon.termOK w = true := by decide)
    (hak : StairCore.ObjectCon.termOK a = true := by decide) (hbk : StairCore.ObjectCon.termOK b = true := by decide) :
    Prov Γ (.and (SubstFO (shift 12 x) (shift 12 w) (shift 12 a) (shift 12 b))
      (.and (IsTermO (shift 12 w)) (.and (IsFormO (shift 12 a)) (IsFormO (shift 12 b))))) :=
  have hx := termBelow_shift12 hxk; have hw := termBelow_shift12 hwk
  have ha := termBelow_shift12 hak; have hb := termBelow_shift12 hbk
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_and (allFreeBelow_horn substFOBody_valid (termBelow_pair4T hx hw ha hb))
      (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid hw) (allFreeBelow_and (allFreeBelow_horn isFormOBody_valid ha) (allFreeBelow_horn isFormOBody_valid hb)))) (by omega))
    hIH hPrem
    (use_syntaxRowOk_4 (tbV790 20 (by omega)) (tb20_of_below20 hx) (n21_of_below20 hx) (tb20_of_below20 hw) (n21_of_below20 hw)
      (tb20_of_below20 ha) (n21_of_below20 ha) (tb20_of_below20 hb) (n21_of_below20 hb) (weakHead assumeHead)
      (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead)))
      (andEL (andER (andER (andER assumeHead)))) (andER (andER (andER (andER assumeHead)))))

private theorem ih_gNT {Γ : List Form} {x a : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gNT x a)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide) (hak : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (.and (NotFreeTO (shift 12 x) (shift 12 a)) (IsTermO (shift 12 a))) :=
  have hx := termBelow_shift12 hxk; have ha := termBelow_shift12 hak
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_and (allFreeBelow_horn notFreeTOBody_valid (termBelow_pairT hx ha))
      (allFreeBelow_horn isTermOBody_valid ha)) (by omega))
    hIH hPrem
    (use_syntaxRowOk_5 (tbV790 20 (by omega)) (tb20_of_below20 hx) (n21_of_below20 hx) (tb20_of_below20 ha) (n21_of_below20 ha)
      (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))))

private theorem ih_gNF {Γ : List Form} {x a : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gNF x a)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide) (hak : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (.and (NotFreeFO (shift 12 x) (shift 12 a)) (IsFormO (shift 12 a))) :=
  have hx := termBelow_shift12 hxk; have ha := termBelow_shift12 hak
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_and (allFreeBelow_horn notFreeFOBody_valid (termBelow_pairT hx ha))
      (allFreeBelow_horn isFormOBody_valid ha)) (by omega))
    hIH hPrem
    (use_syntaxRowOk_6 (tbV790 20 (by omega)) (tb20_of_below20 hx) (n21_of_below20 hx) (tb20_of_below20 ha) (n21_of_below20 ha)
      (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))))

private theorem ih_gS {Γ : List Form} {x w a : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gS x w a)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide) (hwk : StairCore.ObjectCon.termOK w = true := by decide)
    (hak : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (.and (SafeSubstO (shift 12 x) (shift 12 w) (shift 12 a)) (.and (IsTermO (shift 12 w)) (IsFormO (shift 12 a)))) :=
  have hx := termBelow_shift12 hxk; have hw := termBelow_shift12 hwk; have ha := termBelow_shift12 hak
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_and (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T hx hw ha))
      (allFreeBelow_and (allFreeBelow_horn isTermOBody_valid hw) (allFreeBelow_horn isFormOBody_valid ha))) (by omega))
    hIH hPrem
    (use_syntaxRowOk_7 (tbV790 20 (by omega)) (tb20_of_below20 hx) (n21_of_below20 hx) (tb20_of_below20 hw) (n21_of_below20 hw)
      (tb20_of_below20 ha) (n21_of_below20 ha) (weakHead assumeHead)
      (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))) (andEL (andER (andER (andER assumeHead)))))

private theorem ih_gP {Γ : List Form} {a : CExpr}
    (hIH : Prov Γ strongIH) (hPrem : Prov Γ (premise (gP a)))
    (hok : StairCore.ObjectCon.termOK a = true := by decide) : Prov Γ (IsFormO (shift 12 a)) :=
  have ha := termBelow_shift12 hok
  ih_premise_core (allFreeBelow_not_mem (allFreeBelow_horn isFormOBody_valid ha) (by omega)) hIH hPrem
    (use_syntaxRowOk_8 (tbV790 20 (by omega)) (tb20_of_below20 ha) (n21_of_below20 ha) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)))


private theorem unpack_clause {c : Clause}
    (hbody : Prov [conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)), strongIH]
               (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))) →
             Prov [conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)), strongIH] strongIH →
             Prov [conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)), strongIH]
               (SyntaxRowOk (.var 11))) :
    Prov [clauseAt c, strongIH] (SyntaxRowOk (.var 11)) :=
  exE_range8
    (fun j hj => freshInCtx_cons (exE_foldr_free (List.mem_range.mpr hj))
      (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, syntaxRowOk_not_free (by omega) (by simp [Term.vars]; omega)⟩))
        (freshInCtx_nil _)))
    (fun j hj => syntaxRowOk_not_free (by omega) (by simp [Term.vars]; omega))
    assumeHead
    (weakSub (by
      intro f hf; rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · cases List.mem_singleton.mp hm; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (hbody assumeHead (weakHead assumeHead)))

/-! ### Clause Dispatch (4 Batches Covering All 58 Clauses) -/

private theorem syntaxRowOk_batch1 (c : Clause) (hc : c ∈ syntaxClauses.take 10) :
    Prov [clauseAt c, strongIH] (SyntaxRowOk (.var 11)) := by
  have hi := tbV790 11 (by omega)
  have hi21 : (21 : Nat) ∉ (Term.var 11).vars := by simp [Term.vars]
  simp only [syntaxClauses, List.take, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. gT (tv v)
    refine unpack_clause (fun hH _hIH => mk_syntaxRowOk_1 hi hi21 (termBelow_tvO (tbV790 12 (by omega)))
      (by simp [tagT_vars, Term.vars]) (andEL hH) (andEL (andER hH)) (isTermO_tv (tbV8 12)))
  · -- 2. gT tz
    refine unpack_clause (fun hH _hIH => mk_syntaxRowOk_1 hi hi21 (termBelow_tzO 790)
      (by simp [tagT_vars, Term.vars]) (andEL hH) (andEL (andER hH)) isTermO_tz)
  · -- 3. gT (ts v)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_1 hi hi21 (termBelow_tsO (tbV790 12 (by omega)))
      (by simp [tagT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isTermO_ts (tbV8 12) (ih_gT hIH (andER hH))))
  · -- 4. gT (ta v w)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_1 hi hi21 (termBelow_taO (tbV790 12 (by omega)) (tbV790 13 (by omega)))
      (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isTermO_ta (tbV8 12) (tbV8 13)
        (ih_gT hIH (andEL (andER hH)))
        (ih_gT hIH (andER (andER hH)))))
  · -- 5. gT (tm v w)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_1 hi hi21 (termBelow_tmO (tbV790 12 (by omega)) (tbV790 13 (by omega)))
      (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isTermO_tm (tbV8 12) (tbV8 13)
        (ih_gT hIH (andEL (andER hH)))
        (ih_gT hIH (andER (andER hH)))))
  · -- 6. gF (eqn v w)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_2 hi hi21 (termBelow_eqnO (tbV790 12 (by omega)) (tbV790 13 (by omega)))
      (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isFormO_eqn (tbV8 12) (tbV8 13)
        (ih_gT hIH (andEL (andER hH)))
        (ih_gT hIH (andER (andER hH)))))
  · -- 7. gF (ltn v w)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_2 hi hi21 (termBelow_ltnO (tbV790 12 (by omega)) (tbV790 13 (by omega)))
      (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isFormO_ltn (tbV8 12) (tbV8 13)
        (ih_gT hIH (andEL (andER hH)))
        (ih_gT hIH (andER (andER hH)))))
  · -- 8. gF (imp v w)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_2 hi hi21 (termBelow_impO (tbV790 12 (by omega)) (tbV790 13 (by omega)))
      (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isFormO_imp (tbV8 12) (tbV8 13)
        (ih_gF hIH (andEL (andER hH)))
        (ih_gF hIH (andER (andER hH)))))
  · -- 9. gF (neg v)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_2 hi hi21 (termBelow_negO (tbV790 12 (by omega)))
      (by simp [tagT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isFormO_neg (tbV8 12) (ih_gF hIH (andER hH))))
  · -- 10. gF (all v w)
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_2 hi hi21 (termBelow_allO (tbV790 12 (by omega)) (tbV790 13 (by omega)))
      (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isFormO_all (tbV8 12) (tbV8 13) (ih_gF hIH (andER hH))))

private theorem syntaxRowOk_batch2 (c : Clause) (hc : c ∈ (syntaxClauses.drop 10).take 12) :
    Prov [clauseAt c, strongIH] (SyntaxRowOk (.var 11)) := by
  have hi := tbV790 11 (by omega)
  have hi21 : (21 : Nat) ∉ (Term.var 11).vars := by simp [Term.vars]
  simp only [syntaxClauses, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 11. gST x w (tv x) w
    refine unpack_clause (fun hH hIH => by
      have htw := ih_gT hIH (andER hH)
      exact mk_syntaxRowOk_3 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_tvO (tbV790 14 (by omega))) (by simp [tagT_vars, Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substTO_tv_eq (tbV8 14) (tbV8 13) htw) (andI htw (andI (isTermO_tv (tbV8 14)) htw))))
  · -- 12. gST x w (tv v) (tv v) [nz v x]
    refine unpack_clause (fun hH hIH => by
      have htw := ih_gT hIH (andER (andER hH))
      exact mk_syntaxRowOk_3 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_tvO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars]) (termBelow_tvO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substTO_tv_ne (tbV8 14) (tbV8 13) (tbV8 12) htw (andEL (andER hH)))
          (andI htw (andI (isTermO_tv (tbV8 12)) (isTermO_tv (tbV8 12))))))
  · -- 13. gST x w tz tz
    refine unpack_clause (fun hH hIH => by
      have htw := ih_gT hIH (andER hH)
      exact mk_syntaxRowOk_3 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_tzO 790) (by simp [tagT_vars, Term.vars]) (termBelow_tzO 790) (by simp [tagT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substTO_tz (tbV8 14) (tbV8 13) htw) (andI htw (andI isTermO_tz isTermO_tz))))
  · -- 14. gST x w (ts v) (ts z)
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gST hIH (andER hH)
      exact mk_syntaxRowOk_3 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_tsO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars]) (termBelow_tsO (tbV790 16 (by omega))) (by simp [tagT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substTO_ts (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 16) (andEL hp))
          (andI (andEL (andER hp)) (andI (isTermO_ts (tbV8 12) (andEL (andER (andER hp)))) (isTermO_ts (tbV8 16) (andER (andER (andER hp))))))))
  · -- 15. gST x w (ta v y) (ta z p)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gST hIH (andEL (andER hH))
      have hp2 := ih_gST hIH (andER (andER hH))
      exact mk_syntaxRowOk_3 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_taO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (termBelow_taO (tbV790 16 (by omega)) (tbV790 17 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substTO_ta (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) (tbV8 16) (tbV8 17) (andEL hp1) (andEL hp2))
          (andI (andEL (andER hp1))
            (andI (isTermO_ta (tbV8 12) (tbV8 15) (andEL (andER (andER hp1))) (andEL (andER (andER hp2))))
              (isTermO_ta (tbV8 16) (tbV8 17) (andER (andER (andER hp1))) (andER (andER (andER hp2))))))))
  · -- 16. gST x w (tm v y) (tm z p)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gST hIH (andEL (andER hH))
      have hp2 := ih_gST hIH (andER (andER hH))
      exact mk_syntaxRowOk_3 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_tmO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (termBelow_tmO (tbV790 16 (by omega)) (tbV790 17 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substTO_tm (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) (tbV8 16) (tbV8 17) (andEL hp1) (andEL hp2))
          (andI (andEL (andER hp1))
            (andI (isTermO_tm (tbV8 12) (tbV8 15) (andEL (andER (andER hp1))) (andEL (andER (andER hp2))))
              (isTermO_tm (tbV8 16) (tbV8 17) (andER (andER (andER hp1))) (andER (andER (andER hp2))))))))
  · -- 17. gSF x w (eqn v y) (eqn z p)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gST hIH (andEL (andER hH))
      have hp2 := ih_gST hIH (andER (andER hH))
      exact mk_syntaxRowOk_4 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_eqnO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (termBelow_eqnO (tbV790 16 (by omega)) (tbV790 17 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substFO_eqn (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) (tbV8 16) (tbV8 17) (andEL hp1) (andEL hp2))
          (andI (andEL (andER hp1))
            (andI (isFormO_eqn (tbV8 12) (tbV8 15) (andEL (andER (andER hp1))) (andEL (andER (andER hp2))))
              (isFormO_eqn (tbV8 16) (tbV8 17) (andER (andER (andER hp1))) (andER (andER (andER hp2))))))))
  · -- 18. gSF x w (ltn v y) (ltn z p)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gST hIH (andEL (andER hH))
      have hp2 := ih_gST hIH (andER (andER hH))
      exact mk_syntaxRowOk_4 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_ltnO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (termBelow_ltnO (tbV790 16 (by omega)) (tbV790 17 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substFO_ltn (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) (tbV8 16) (tbV8 17) (andEL hp1) (andEL hp2))
          (andI (andEL (andER hp1))
            (andI (isFormO_ltn (tbV8 12) (tbV8 15) (andEL (andER (andER hp1))) (andEL (andER (andER hp2))))
              (isFormO_ltn (tbV8 16) (tbV8 17) (andER (andER (andER hp1))) (andER (andER (andER hp2))))))))
  · -- 19. gSF x w (imp v y) (imp z p)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gSF hIH (andEL (andER hH))
      have hp2 := ih_gSF hIH (andER (andER hH))
      exact mk_syntaxRowOk_4 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_impO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (termBelow_impO (tbV790 16 (by omega)) (tbV790 17 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substFO_imp (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) (tbV8 16) (tbV8 17) (andEL hp1) (andEL hp2))
          (andI (andEL (andER hp1))
            (andI (isFormO_imp (tbV8 12) (tbV8 15) (andEL (andER (andER hp1))) (andEL (andER (andER hp2))))
              (isFormO_imp (tbV8 16) (tbV8 17) (andER (andER (andER hp1))) (andER (andER (andER hp2))))))))
  · -- 20. gSF x w (neg v) (neg z)
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gSF hIH (andER hH)
      exact mk_syntaxRowOk_4 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_negO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars]) (termBelow_negO (tbV790 16 (by omega))) (by simp [tagT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substFO_neg (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 16) (andEL hp))
          (andI (andEL (andER hp)) (andI (isFormO_neg (tbV8 12) (andEL (andER (andER hp)))) (isFormO_neg (tbV8 16) (andER (andER (andER hp))))))))
  · -- 21. gSF x w (all x v) (all x v)
    refine unpack_clause (fun hH hIH => by
      have htw := ih_gT hIH (andEL (andER hH))
      have hfv := ih_gF hIH (andER (andER hH))
      exact mk_syntaxRowOk_4 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_allO (tbV790 14 (by omega)) (tbV790 12 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (termBelow_allO (tbV790 14 (by omega)) (tbV790 12 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substFO_all_eq (tbV8 14) (tbV8 13) (tbV8 12) htw hfv)
          (andI htw (andI (isFormO_all (tbV8 14) (tbV8 12) hfv) (isFormO_all (tbV8 14) (tbV8 12) hfv)))))
  · -- 22. gSF x w (all y v) (all y z) [nz y x]
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gSF hIH (andER (andER hH))
      exact mk_syntaxRowOk_4 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_allO (tbV790 15 (by omega)) (tbV790 12 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (termBelow_allO (tbV790 15 (by omega)) (tbV790 16 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andEL (andER (andER (andER (andEL hH))))) (andER (andER (andER (andER (andEL hH)))))
        (andI (substFO_all_ne (tbV8 14) (tbV8 13) (tbV8 15) (tbV8 12) (tbV8 16) (andEL (andER hH)) (andEL hp))
          (andI (andEL (andER hp)) (andI (isFormO_all (tbV8 15) (tbV8 12) (andEL (andER (andER hp)))) (isFormO_all (tbV8 15) (tbV8 16) (andER (andER (andER hp))))))))

private theorem syntaxRowOk_batch3 (c : Clause) (hc : c ∈ syntaxClauses.drop 22) :
    Prov [clauseAt c, strongIH] (SyntaxRowOk (.var 11)) := by
  have hi := tbV790 11 (by omega)
  have hi21 : (21 : Nat) ∉ (Term.var 11).vars := by simp [Term.vars]
  simp only [syntaxClauses, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 23. gNT x (tv v) [nz v x]
    refine unpack_clause (fun hH _hIH => mk_syntaxRowOk_5 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
      (termBelow_tvO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars])
      (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
      (andI (notFreeTO_tv (tbV8 14) (tbV8 12) (andER hH)) (isTermO_tv (tbV8 12))))
  · -- 24. gNT x tz
    refine unpack_clause (fun hH _hIH => mk_syntaxRowOk_5 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
      (termBelow_tzO 790) (by simp [tagT_vars, Term.vars])
      (andEL hH) (andEL (andER hH)) (andEL (andER (andER hH)))
      (andI (notFreeTO_tz (tbV8 14)) isTermO_tz))
  · -- 25. gNT x (ts v)
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gNT hIH (andER hH)
      exact mk_syntaxRowOk_5 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_tsO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeTO_ts (tbV8 14) (tbV8 12) (andEL hp)) (isTermO_ts (tbV8 12) (andER hp))))
  · -- 26. gNT x (ta v w)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gNT hIH (andEL (andER hH))
      have hp2 := ih_gNT hIH (andER (andER hH))
      exact mk_syntaxRowOk_5 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_taO (tbV790 12 (by omega)) (tbV790 13 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeTO_ta (tbV8 14) (tbV8 12) (tbV8 13) (andEL hp1) (andEL hp2))
          (isTermO_ta (tbV8 12) (tbV8 13) (andER hp1) (andER hp2))))
  · -- 27. gNT x (tm v w)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gNT hIH (andEL (andER hH))
      have hp2 := ih_gNT hIH (andER (andER hH))
      exact mk_syntaxRowOk_5 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_tmO (tbV790 12 (by omega)) (tbV790 13 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeTO_tm (tbV8 14) (tbV8 12) (tbV8 13) (andEL hp1) (andEL hp2))
          (isTermO_tm (tbV8 12) (tbV8 13) (andER hp1) (andER hp2))))
  · -- 28. gNF x (eqn v w)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gNT hIH (andEL (andER hH))
      have hp2 := ih_gNT hIH (andER (andER hH))
      exact mk_syntaxRowOk_6 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_eqnO (tbV790 12 (by omega)) (tbV790 13 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeFO_eqn (tbV8 14) (tbV8 12) (tbV8 13) (andEL hp1) (andEL hp2))
          (isFormO_eqn (tbV8 12) (tbV8 13) (andER hp1) (andER hp2))))
  · -- 29. gNF x (ltn v w)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gNT hIH (andEL (andER hH))
      have hp2 := ih_gNT hIH (andER (andER hH))
      exact mk_syntaxRowOk_6 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_ltnO (tbV790 12 (by omega)) (tbV790 13 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeFO_ltn (tbV8 14) (tbV8 12) (tbV8 13) (andEL hp1) (andEL hp2))
          (isFormO_ltn (tbV8 12) (tbV8 13) (andER hp1) (andER hp2))))
  · -- 30. gNF x (imp v w)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gNF hIH (andEL (andER hH))
      have hp2 := ih_gNF hIH (andER (andER hH))
      exact mk_syntaxRowOk_6 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_impO (tbV790 12 (by omega)) (tbV790 13 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeFO_imp (tbV8 14) (tbV8 12) (tbV8 13) (andEL hp1) (andEL hp2))
          (isFormO_imp (tbV8 12) (tbV8 13) (andER hp1) (andER hp2))))
  · -- 31. gNF x (neg v)
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gNF hIH (andER hH)
      exact mk_syntaxRowOk_6 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_negO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeFO_neg (tbV8 14) (tbV8 12) (andEL hp)) (isFormO_neg (tbV8 12) (andER hp))))
  · -- 32. gNF x (all x w)
    refine unpack_clause (fun hH hIH => by
      have hfw := ih_gF hIH (andER hH)
      exact mk_syntaxRowOk_6 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_allO (tbV790 14 (by omega)) (tbV790 13 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeFO_all_eq (tbV8 14) (tbV8 13) hfw) (isFormO_all (tbV8 14) (tbV8 13) hfw)))
  · -- 33. gNF x (all v w) [nz v x]
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gNF hIH (andER (andER hH))
      exact mk_syntaxRowOk_6 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars])
        (termBelow_allO (tbV790 12 (by omega)) (tbV790 13 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH))))
        (andI (notFreeFO_all_ne (tbV8 14) (tbV8 12) (tbV8 13) (andEL (andER hH)) (andEL hp))
          (isFormO_all (tbV8 12) (tbV8 13) (andER hp))))
  · -- 34. gS x w (eqn v y)
    refine unpack_clause (fun hH hIH => by
      have htw := ih_gT hIH (andEL (andER hH))
      have htv := ih_gT hIH (andEL (andER (andER hH)))
      have hty := ih_gT hIH (andER (andER (andER hH)))
      exact mk_syntaxRowOk_7 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_eqnO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH)))) (andEL (andER (andER (andER (andEL hH)))))
        (andI (safeSubstO_eqn (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) htw htv hty) (andI htw (isFormO_eqn (tbV8 12) (tbV8 15) htv hty))))
  · -- 35. gS x w (ltn v y)
    refine unpack_clause (fun hH hIH => by
      have htw := ih_gT hIH (andEL (andER hH))
      have htv := ih_gT hIH (andEL (andER (andER hH)))
      have hty := ih_gT hIH (andER (andER (andER hH)))
      exact mk_syntaxRowOk_7 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_ltnO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH)))) (andEL (andER (andER (andER (andEL hH)))))
        (andI (safeSubstO_ltn (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) htw htv hty) (andI htw (isFormO_ltn (tbV8 12) (tbV8 15) htv hty))))
  · -- 36. gS x w (imp v y)
    refine unpack_clause (fun hH hIH => by
      have hp1 := ih_gS hIH (andEL (andER hH))
      have hp2 := ih_gS hIH (andER (andER hH))
      exact mk_syntaxRowOk_7 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_impO (tbV790 12 (by omega)) (tbV790 15 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH)))) (andEL (andER (andER (andER (andEL hH)))))
        (andI (safeSubstO_imp (tbV8 14) (tbV8 13) (tbV8 12) (tbV8 15) (andEL hp1) (andEL hp2))
          (andI (andEL (andER hp1)) (isFormO_imp (tbV8 12) (tbV8 15) (andER (andER hp1)) (andER (andER hp2))))))
  · -- 37. gS x w (neg v)
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gS hIH (andER hH)
      exact mk_syntaxRowOk_7 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_negO (tbV790 12 (by omega))) (by simp [tagT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH)))) (andEL (andER (andER (andER (andEL hH)))))
        (andI (safeSubstO_neg (tbV8 14) (tbV8 13) (tbV8 12) (andEL hp))
          (andI (andEL (andER hp)) (isFormO_neg (tbV8 12) (andER (andER hp))))))
  · -- 38. gS x w (all x v)
    refine unpack_clause (fun hH hIH => by
      have htw := ih_gT hIH (andEL (andER hH))
      have hfv := ih_gF hIH (andER (andER hH))
      exact mk_syntaxRowOk_7 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_allO (tbV790 14 (by omega)) (tbV790 12 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH)))) (andEL (andER (andER (andER (andEL hH)))))
        (andI (safeSubstO_all_eq (tbV8 14) (tbV8 13) (tbV8 12) htw hfv) (andI htw (isFormO_all (tbV8 14) (tbV8 12) hfv))))
  · -- 39. gS x w (all y v) [nz y x]
    refine unpack_clause (fun hH hIH => by
      have hnt := ih_gNT hIH (andEL (andER (andER hH)))
      have hs := ih_gS hIH (andER (andER (andER hH)))
      exact mk_syntaxRowOk_7 hi hi21 (tbV790 14 (by omega)) (by simp [Term.vars]) (tbV790 13 (by omega)) (by simp [Term.vars])
        (termBelow_allO (tbV790 15 (by omega)) (tbV790 12 (by omega))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (andEL (andER (andER (andEL hH)))) (andEL (andER (andER (andER (andEL hH)))))
        (andI (safeSubstO_all_ne (tbV8 14) (tbV8 13) (tbV8 15) (tbV8 12) (andEL (andER hH)) (andEL hnt) (andEL hs))
          (andI (andEL (andER hs)) (isFormO_all (tbV8 15) (tbV8 12) (andER (andER hs))))))

private theorem syntaxRowOk_hilbert (c : Clause) (hc : c ∈ hilbertClauses) :
    Prov [clauseAt c, strongIH] (SyntaxRowOk (.var 11)) := by
  have hi := tbV790 11 (by omega)
  have hi21 : (21 : Nat) ∉ (Term.var 11).vars := by simp [Term.vars]
  have t12 : TermBelow 790 (.var 12) := tbV790 12 (by omega)
  have t13 : TermBelow 790 (.var 13) := tbV790 13 (by omega)
  have t14 : TermBelow 790 (.var 14) := tbV790 14 (by omega)
  have t17 : TermBelow 790 (.var 17) := tbV790 17 (by omega)
  have t18 : TermBelow 790 (.var 18) := tbV790 18 (by omega)
  have t19 : TermBelow 790 (.var 19) := tbV790 19 (by omega)
  simp only [hilbertClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. MP: gP q from gP (imp p q), gP p
    refine unpack_clause (fun hH hIH => by
      have h1 := ih_gP hIH (andEL (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 t18 (by simp [Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (andER (isFormO_imp_inv (tbV8 17) (tbV8 18) h1)))
  · -- 2. Gen: gP (all x p) from gP p
    refine unpack_clause (fun hH hIH => mk_syntaxRowOk_8 hi hi21 (termBelow_allO t14 t17) (by simp [tagT_vars, pairT_vars, Term.vars])
      (andEL (andEL hH)) (andEL (andER (andEL hH)))
      (isFormO_all (tbV8 14) (tbV8 17) (ih_gP hIH (andER hH))))
  · -- 3. K: imp p (imp q p)
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gF hIH (andEL (andER hH))
      have hq := ih_gF hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_impO t17 (termBelow_impO t18 t17)) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (tbV8 17) (termBelow_impO (tbV8 18) (tbV8 17)) hp (isFormO_imp (tbV8 18) (tbV8 17) hq hp)))
  · -- 4. S: imp (imp p (imp q r)) (imp (imp p q) (imp p r))
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gF hIH (andEL (andER hH))
      have hq := ih_gF hIH (andEL (andER (andER hH)))
      have hr := ih_gF hIH (andER (andER (andER hH)))
      exact mk_syntaxRowOk_8 hi hi21
        (termBelow_impO (termBelow_impO t17 (termBelow_impO t18 t19)) (termBelow_impO (termBelow_impO t17 t18) (termBelow_impO t17 t19)))
        (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (termBelow_impO (tbV8 17) (termBelow_impO (tbV8 18) (tbV8 19)))
          (termBelow_impO (termBelow_impO (tbV8 17) (tbV8 18)) (termBelow_impO (tbV8 17) (tbV8 19)))
          (isFormO_imp (tbV8 17) (termBelow_impO (tbV8 18) (tbV8 19)) hp (isFormO_imp (tbV8 18) (tbV8 19) hq hr))
          (isFormO_imp (termBelow_impO (tbV8 17) (tbV8 18)) (termBelow_impO (tbV8 17) (tbV8 19))
            (isFormO_imp (tbV8 17) (tbV8 18) hp hq) (isFormO_imp (tbV8 17) (tbV8 19) hp hr))))
  · -- 5. Contra: imp (imp (neg q) (neg p)) (imp p q)
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gF hIH (andEL (andER hH))
      have hq := ih_gF hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21
        (termBelow_impO (termBelow_impO (termBelow_negO t18) (termBelow_negO t17)) (termBelow_impO t17 t18))
        (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (termBelow_impO (termBelow_negO (tbV8 18)) (termBelow_negO (tbV8 17))) (termBelow_impO (tbV8 17) (tbV8 18))
          (isFormO_imp (termBelow_negO (tbV8 18)) (termBelow_negO (tbV8 17)) (isFormO_neg (tbV8 18) hq) (isFormO_neg (tbV8 17) hp))
          (isFormO_imp (tbV8 17) (tbV8 18) hp hq)))
  · -- 6. AllDist: imp (all x (imp p q)) (imp (all x p) (all x q))
    refine unpack_clause (fun hH hIH => by
      have hp := ih_gF hIH (andEL (andER hH))
      have hq := ih_gF hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21
        (termBelow_impO (termBelow_allO t14 (termBelow_impO t17 t18)) (termBelow_impO (termBelow_allO t14 t17) (termBelow_allO t14 t18)))
        (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (termBelow_allO (tbV8 14) (termBelow_impO (tbV8 17) (tbV8 18)))
          (termBelow_impO (termBelow_allO (tbV8 14) (tbV8 17)) (termBelow_allO (tbV8 14) (tbV8 18)))
          (isFormO_all (tbV8 14) (termBelow_impO (tbV8 17) (tbV8 18)) (isFormO_imp (tbV8 17) (tbV8 18) hp hq))
          (isFormO_imp (termBelow_allO (tbV8 14) (tbV8 17)) (termBelow_allO (tbV8 14) (tbV8 18))
            (isFormO_all (tbV8 14) (tbV8 17) hp) (isFormO_all (tbV8 14) (tbV8 18) hq))))
  · -- 7. AllVac: imp p (all x p) from gNF x p
    refine unpack_clause (fun hH hIH => by
      have hp := andER (ih_gNF hIH (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_impO t17 (termBelow_allO t14 t17)) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (tbV8 17) (termBelow_allO (tbV8 14) (tbV8 17)) hp (isFormO_all (tbV8 14) (tbV8 17) hp)))
  · -- 8. UI: imp (all x p) q from gS x w p, gSF x w p q
    refine unpack_clause (fun hH hIH => by
      have hsf := ih_gSF hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_impO (termBelow_allO t14 t17) t18) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (termBelow_allO (tbV8 14) (tbV8 17)) (tbV8 18)
          (isFormO_all (tbV8 14) (tbV8 17) (andEL (andER (andER hsf)))) (andER (andER (andER hsf)))))
  · -- 9. EqRefl: eqn v v
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andER hH)
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_eqnO t12 t12) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH))) (isFormO_eqn (tbV8 12) (tbV8 12) hv hv))
  · -- 10. EqSubst: imp (eqn v w) (imp q r) from gS x v p, gS x w p, gSF x v p q, gSF x w p r
    refine unpack_clause (fun hH hIH => by
      have hsf1 := ih_gSF hIH (andEL (andER (andER (andER hH))))
      have hsf2 := ih_gSF hIH (andER (andER (andER (andER hH))))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_impO (termBelow_eqnO t12 t13) (termBelow_impO t18 t19)) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (termBelow_eqnO (tbV8 12) (tbV8 13)) (termBelow_impO (tbV8 18) (tbV8 19))
          (isFormO_eqn (tbV8 12) (tbV8 13) (andEL (andER hsf1)) (andEL (andER hsf2)))
          (isFormO_imp (tbV8 18) (tbV8 19) (andER (andER (andER hsf1))) (andER (andER (andER hsf2))))))
  · -- 11. SuccNeZero: neg (eqn (ts v) tz)
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andER hH)
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_negO (termBelow_eqnO (termBelow_tsO t12) (termBelow_tzO 790))) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_neg (termBelow_eqnO (termBelow_tsO (tbV8 12)) (termBelow_tzO 800))
          (isFormO_eqn (termBelow_tsO (tbV8 12)) (termBelow_tzO 800) (isTermO_ts (tbV8 12) hv) isTermO_tz)))
  · -- 12. SuccInj: imp (eqn (ts v) (ts w)) (eqn v w)
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andEL (andER hH))
      have hw := ih_gT hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_impO (termBelow_eqnO (termBelow_tsO t12) (termBelow_tsO t13)) (termBelow_eqnO t12 t13))
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (termBelow_eqnO (termBelow_tsO (tbV8 12)) (termBelow_tsO (tbV8 13))) (termBelow_eqnO (tbV8 12) (tbV8 13))
          (isFormO_eqn (termBelow_tsO (tbV8 12)) (termBelow_tsO (tbV8 13)) (isTermO_ts (tbV8 12) hv) (isTermO_ts (tbV8 13) hw))
          (isFormO_eqn (tbV8 12) (tbV8 13) hv hw)))
  · -- 13. AddZero: eqn (ta v tz) v
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andER hH)
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_eqnO (termBelow_taO t12 (termBelow_tzO 790)) t12)
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_eqn (termBelow_taO (tbV8 12) (termBelow_tzO 800)) (tbV8 12) (isTermO_ta (tbV8 12) (termBelow_tzO 800) hv isTermO_tz) hv))
  · -- 14. AddSucc: eqn (ta v (ts w)) (ts (ta v w))
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andEL (andER hH))
      have hw := ih_gT hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_eqnO (termBelow_taO t12 (termBelow_tsO t13)) (termBelow_tsO (termBelow_taO t12 t13)))
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_eqn (termBelow_taO (tbV8 12) (termBelow_tsO (tbV8 13))) (termBelow_tsO (termBelow_taO (tbV8 12) (tbV8 13)))
          (isTermO_ta (tbV8 12) (termBelow_tsO (tbV8 13)) hv (isTermO_ts (tbV8 13) hw))
          (isTermO_ts (termBelow_taO (tbV8 12) (tbV8 13)) (isTermO_ta (tbV8 12) (tbV8 13) hv hw))))
  · -- 15. MulZero: eqn (tm v tz) tz
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andER hH)
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_eqnO (termBelow_tmO t12 (termBelow_tzO 790)) (termBelow_tzO 790))
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_eqn (termBelow_tmO (tbV8 12) (termBelow_tzO 800)) (termBelow_tzO 800)
          (isTermO_tm (tbV8 12) (termBelow_tzO 800) hv isTermO_tz) isTermO_tz))
  · -- 16. MulSucc: eqn (tm v (ts w)) (ta (tm v w) v)
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andEL (andER hH))
      have hw := ih_gT hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_eqnO (termBelow_tmO t12 (termBelow_tsO t13)) (termBelow_taO (termBelow_tmO t12 t13) t12))
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_eqn (termBelow_tmO (tbV8 12) (termBelow_tsO (tbV8 13))) (termBelow_taO (termBelow_tmO (tbV8 12) (tbV8 13)) (tbV8 12))
          (isTermO_tm (tbV8 12) (termBelow_tsO (tbV8 13)) hv (isTermO_ts (tbV8 13) hw))
          (isTermO_ta (termBelow_tmO (tbV8 12) (tbV8 13)) (tbV8 12) (isTermO_tm (tbV8 12) (tbV8 13) hv hw) hv)))
  · -- 17. LtZero: neg (ltn v tz)
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andER hH)
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_negO (termBelow_ltnO t12 (termBelow_tzO 790)))
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_neg (termBelow_ltnO (tbV8 12) (termBelow_tzO 800)) (isFormO_ltn (tbV8 12) (termBelow_tzO 800) hv isTermO_tz)))
  · -- 18. LtSucc: iffN (ltn v (ts w)) (orN (ltn v w) (eqn v w))
    refine unpack_clause (fun hH hIH => by
      have hv := ih_gT hIH (andEL (andER hH))
      have hw := ih_gT hIH (andER (andER hH))
      exact mk_syntaxRowOk_8 hi hi21 (termBelow_iffO (termBelow_ltnO t12 (termBelow_tsO t13)) (termBelow_orO (termBelow_ltnO t12 t13) (termBelow_eqnO t12 t13)))
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_iff (termBelow_ltnO (tbV8 12) (termBelow_tsO (tbV8 13))) (termBelow_orO (termBelow_ltnO (tbV8 12) (tbV8 13)) (termBelow_eqnO (tbV8 12) (tbV8 13)))
          (isFormO_ltn (tbV8 12) (termBelow_tsO (tbV8 13)) hv (isTermO_ts (tbV8 13) hw))
          (isFormO_or (termBelow_ltnO (tbV8 12) (tbV8 13)) (termBelow_eqnO (tbV8 12) (tbV8 13))
            (isFormO_ltn (tbV8 12) (tbV8 13) hv hw) (isFormO_eqn (tbV8 12) (tbV8 13) hv hw))))
  · -- 19. Ind: imp q (imp (all x (imp p r)) (all x p)) from gS x tz p, gS x (ts (tv x)) p, gSF x tz p q, gSF x (ts (tv x)) p r
    refine unpack_clause (fun hH hIH => by
      have hsf1 := ih_gSF hIH (andEL (andER (andER (andER hH))))
      have hsf2 := ih_gSF hIH (andER (andER (andER (andER hH))))
      have hp := andEL (andER (andER hsf1))
      have hq := andER (andER (andER hsf1))
      have hr := andER (andER (andER hsf2))
      exact mk_syntaxRowOk_8 hi hi21
        (termBelow_impO t18 (termBelow_impO (termBelow_allO t14 (termBelow_impO t17 t19)) (termBelow_allO t14 t17)))
        (by simp [tagT_vars, pairT_vars, Term.vars]) (andEL (andEL hH)) (andEL (andER (andEL hH)))
        (isFormO_imp (tbV8 18) (termBelow_impO (termBelow_allO (tbV8 14) (termBelow_impO (tbV8 17) (tbV8 19))) (termBelow_allO (tbV8 14) (tbV8 17)))
          hq (isFormO_imp (termBelow_allO (tbV8 14) (termBelow_impO (tbV8 17) (tbV8 19))) (termBelow_allO (tbV8 14) (tbV8 17))
            (isFormO_all (tbV8 14) (termBelow_impO (tbV8 17) (tbV8 19)) (isFormO_imp (tbV8 17) (tbV8 19) hp hr))
            (isFormO_all (tbV8 14) (tbV8 17) hp))))

private theorem syntaxRowOk_any_clause (c : Clause) (hc : c ∈ clauses) :
    Prov [clauseAt c, strongIH] (SyntaxRowOk (.var 11)) := by
  have hsplit : clauses = syntaxClauses.take 10 ++ (syntaxClauses.drop 10).take 12 ++ syntaxClauses.drop 22 ++ hilbertClauses := rfl
  rw [hsplit] at hc
  simp only [List.mem_append] at hc
  rcases hc with ((h1 | h2) | h3) | h4
  · exact syntaxRowOk_batch1 c h1
  · exact syntaxRowOk_batch2 c h2
  · exact syntaxRowOk_batch3 c h3
  · exact syntaxRowOk_hilbert c h4

/-- Master row-induction theorem: under `StairCore.ObjectCon.allRows`, every row `i < S v0`
    satisfies `SyntaxRowOk i` (all 7 syntax tags + tag 8 `IsFormO`). -/
theorem allRows_syntaxRowOk : Prov [allRows] (.bAll 11 (.succ (.var 0)) (SyntaxRowOk (.var 11))) := by
  refine strongIndOn 11 22 (.imp (.lt (.var 11) (.succ (.var 0))) (SyntaxRowOk (.var 11))) (by omega)
    (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    ⟨trivial, syntaxRowOk_safe (termBelow_var (x := 22) (by omega)) (by simp [Term.vars])⟩ ?_
  simp only [Form.subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ 11 by omega, syntaxRowOk_subst (z := 11) (by omega) (by omega) (by omega)]
  refine impI ?_
  have hIH : Prov [.lt (.var 11) (.succ (.var 0)), .bAll 22 (.var 11) (.imp (.lt (.var 22) (.succ (.var 0))) (SyntaxRowOk (.var 22))), allRows] strongIH := by
    refine bAllI 22 (.var 11)
      (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (not_mem_freeVars_bAll (Or.inl rfl))
          (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)))) ?_
    exact impE (bAllE_self 22 (.var 11) _ (weakHead (weakHead assumeHead)) assumeHead)
      (ltTransCtx (b := .var 11) assumeHead (weakHead assumeHead))
  have hDisj : Prov [.lt (.var 11) (.succ (.var 0)), .bAll 22 (.var 11) (.imp (.lt (.var 22) (.succ (.var 0))) (SyntaxRowOk (.var 22))), allRows]
      (disjList (clauses.map clauseAt)) :=
    bAllE_self 11 (.succ (.var 0)) (disjList (clauses.map clauseAt)) (weakHead (weakHead assumeHead)) assumeHead
  refine disjList_elim hDisj (fun f hf => ?_)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
  exact cut (weakHead hIH) (weakSub (by
    intro g hg; rcases List.mem_cons.mp hg with rfl | hm
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · cases List.mem_singleton.mp hm; exact List.mem_cons_self) (syntaxRowOk_any_clause c hc))

end PAKit.Buchholz
