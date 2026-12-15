import PAKit.BuchholzSyntax

/-!
# Pair-Coded Lists & Single-Environment Algebra Inside `BeeperPA.Spec.PA`

Builds on `PAKit.BuchholzSyntax` with:
1. Higher-arity Horn induction/elimination helpers (`orE7..12_head`, `exE6..7_high_head`,
   `exE6..7_700_head`, `allI_rename`, `hornDerivable_not_bound`, `P3`/`horn_ind3_closed`,
   `P4`/`horn_ind4_closed`).
2. Pair-coded list membership and subset algebra (`memL_not_nil`, `memL_lt`, `memL_cons_inv`,
   `SubL`, `subL_intro/mem/congr/refl/trans/nil/cons/cons_right/cons_mono/swap/dup`).
3. Single-environment lookup (`bindVar`, `bindVal`, `resBound`, `resVal`, `LookupEnv`,
   `lookupEnv_*_inv`, `lookupEnv_unique/bound_lt/res_cases`, `EnvBound`, `lookupEnv_total`,
   `envBound_lookup_le`, `EnvOk`, `EnvEq`, `EnvAgreeExcept`, and all shadowing/commutation laws).
-/
namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 1. Higher-Arity Disjunction, Existential, Renaming, and Horn Induction Helpers -/

theorem orE7_head {Γ : List Form} {a b c d e f g q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q)
    (hd : Prov (d :: Γ) q) (he : Prov (e :: Γ) q) (hf : Prov (f :: Γ) q) (hg : Prov (g :: Γ) q) :
    Prov (.or a (.or b (.or c (.or d (.or e (.or f g))))) :: Γ) q :=
  orE2_head ha (orE6_head hb hc hd he hf hg)

theorem orE8_head {Γ : List Form} {a b c d e f g h q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) (hd : Prov (d :: Γ) q)
    (he : Prov (e :: Γ) q) (hf : Prov (f :: Γ) q) (hg : Prov (g :: Γ) q) (hh : Prov (h :: Γ) q) :
    Prov (.or a (.or b (.or c (.or d (.or e (.or f (.or g h)))))) :: Γ) q :=
  orE2_head ha (orE7_head hb hc hd he hf hg hh)

theorem orE10_head {Γ : List Form} {a b c d e f g h i j q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) (hd : Prov (d :: Γ) q)
    (he : Prov (e :: Γ) q) (hf : Prov (f :: Γ) q) (hg : Prov (g :: Γ) q) (hh : Prov (h :: Γ) q)
    (hi : Prov (i :: Γ) q) (hj : Prov (j :: Γ) q) :
    Prov (.or a (.or b (.or c (.or d (.or e (.or f (.or g (.or h (.or i j)))))))) :: Γ) q :=
  orE2_head ha (orE2_head hb (orE8_head hc hd he hf hg hh hi hj))

theorem orE12_head {Γ : List Form} {a b c d e f g h i j k l q : Form}
    (ha : Prov (a :: Γ) q) (hb : Prov (b :: Γ) q) (hc : Prov (c :: Γ) q) (hd : Prov (d :: Γ) q)
    (he : Prov (e :: Γ) q) (hf : Prov (f :: Γ) q) (hg : Prov (g :: Γ) q) (hh : Prov (h :: Γ) q)
    (hi : Prov (i :: Γ) q) (hj : Prov (j :: Γ) q) (hk : Prov (k :: Γ) q) (hl : Prov (l :: Γ) q) :
    Prov (.or a (.or b (.or c (.or d (.or e (.or f (.or g (.or h (.or i (.or j (.or k l)))))))))) :: Γ) q :=
  orE2_head ha (orE2_head hb (orE10_head hc hd he hf hg hh hi hj hk hl))

theorem exE6_high_head {Γ : List Form} (y1 y2 y3 y4 y5 y6 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hy3 : 800 ≤ y3) (hy4 : 800 ≤ y4) (hy5 : 800 ≤ y5) (hy6 : 800 ≤ y6)
    (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hbody : Prov (p :: Γ) q) : Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p))))) :: Γ) q :=
  exE1_high_head y1 hy1 hΓ hq (exE5_high_head y2 y3 y4 y5 y6 hy2 hy3 hy4 hy5 hy6 hΓ hq hbody)

theorem exE7_high_head {Γ : List Form} (y1 y2 y3 y4 y5 y6 y7 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2) (hy3 : 800 ≤ y3) (hy4 : 800 ≤ y4) (hy5 : 800 ≤ y5) (hy6 : 800 ≤ y6) (hy7 : 800 ≤ y7)
    (hΓ : CtxFreeBelow 800 Γ) (hq : AllFreeBelow 800 q)
    (hbody : Prov (p :: Γ) q) : Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 (.ex y7 p)))))) :: Γ) q :=
  exE1_high_head y1 hy1 hΓ hq (exE6_high_head y2 y3 y4 y5 y6 y7 hy2 hy3 hy4 hy5 hy6 hy7 hΓ hq hbody)

theorem exE6_700_head {Γ : List Form} {N : Nat} (y1 y2 y3 y4 y5 y6 v1 v2 v3 v4 v5 v6 : Nat) {p q : Form}
    (hy1 : 700 ≤ y1) (hy2 : 700 ≤ y2 ∧ y2 < 906) (hy3 : 700 ≤ y3 ∧ y3 < 906)
    (hy4 : 700 ≤ y4 ∧ y4 < 906) (hy5 : 700 ≤ y5 ∧ y5 < 906) (hy6 : 700 ≤ y6 ∧ y6 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4 ∧ y4 < y5 ∧ y5 < y6)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < v5 ∧ v5 < v6 ∧ v6 < 700) (hBp : AllBoundIn 700 906 p)
    (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q) (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p)))))))
    (hbody : CtxFreeBelow (v6 + 1) ((((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5)).subst y6 (.var v6) :: Γ) →
      Prov ((((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5)).subst y6 (.var v6) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p))))) :: Γ) q := by
  refine exE1_700_head y1 v1 hy1 ⟨hv.1, by omega⟩
    (allBoundIn_ex hy2.1 hy2.2 (allBoundIn_ex hy3.1 hy3.2 (allBoundIn_ex hy4.1 hy4.2 (allBoundIn_ex hy5.1 hy5.2 (allBoundIn_ex hy6.1 hy6.2 hBp))))) hΓ hq hp fun _ => ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 (p.subst y1 (.var v1))))))) := by
    rw [← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE5_700_head y2 y3 y4 y5 y6 v2 v3 v4 v5 v6 hy2.1 hy3 hy4 hy5 hy6 ⟨hylt.2.1, hylt.2.2.1, hylt.2.2.2.1, hylt.2.2.2.2⟩ ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

theorem exE7_700_head {Γ : List Form} {N : Nat} (y1 y2 y3 y4 y5 y6 y7 v1 v2 v3 v4 v5 v6 v7 : Nat) {p q : Form}
    (hy1 : 700 ≤ y1) (hy2 : 700 ≤ y2 ∧ y2 < 906) (hy3 : 700 ≤ y3 ∧ y3 < 906)
    (hy4 : 700 ≤ y4 ∧ y4 < 906) (hy5 : 700 ≤ y5 ∧ y5 < 906) (hy6 : 700 ≤ y6 ∧ y6 < 906) (hy7 : 700 ≤ y7 ∧ y7 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4 ∧ y4 < y5 ∧ y5 < y6 ∧ y6 < y7)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < v5 ∧ v5 < v6 ∧ v6 < v7 ∧ v7 < 700) (hBp : AllBoundIn 700 906 p)
    (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q) (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 (.ex y7 p))))))))
    (hbody : CtxFreeBelow (v7 + 1) (((((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5)).subst y6 (.var v6)).subst y7 (.var v7) :: Γ) →
      Prov (((((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5)).subst y6 (.var v6)).subst y7 (.var v7) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 (.ex y7 p)))))) :: Γ) q := by
  refine exE1_700_head y1 v1 hy1 ⟨hv.1, by omega⟩
    (allBoundIn_ex hy2.1 hy2.2 (allBoundIn_ex hy3.1 hy3.2 (allBoundIn_ex hy4.1 hy4.2 (allBoundIn_ex hy5.1 hy5.2 (allBoundIn_ex hy6.1 hy6.2 (allBoundIn_ex hy7.1 hy7.2 hBp)))))) hΓ hq hp fun _ => ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 (.ex y7 (p.subst y1 (.var v1)))))))) := by
    rw [← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE6_700_head y2 y3 y4 y5 y6 y7 v2 v3 v4 v5 v6 v7 hy2.1 hy3 hy4 hy5 hy6 hy7 ⟨hylt.2.1, hylt.2.2.1, hylt.2.2.2.1, hylt.2.2.2.2.1, hylt.2.2.2.2.2⟩ ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

/-- Introduce `∀ y, p` by proving `p[y := v]` for a fresh low variable `v` (`y, v ∉ boundVars p`). -/
theorem allI_rename {Γ : List Form} (y v : Nat) (p : Form)
    (hyΓ : FreshInCtx y Γ) (hvΓ : FreshInCtx v Γ)
    (hvp : v ∉ p.freeVars) (hvb : v ∉ boundVars p) (hyb : y ∉ boundVars p)
    (hbody : Prov Γ (p.subst y (.var v))) : Prov Γ (.all y p) := by
  have hallV := allI v hvΓ hbody
  have hInst := allE v (.var y) (p.subst y (.var v))
    (safe_of_not_bound fun z hz hm => by simp [Term.vars] at hm; subst hm; rw [boundVars_subst] at hz; exact hyb hz) hallV
  rw [form_subst_comp_not_mem p y v (.var y) hvp hvb, form_subst_self] at hInst
  exact allI y hyΓ hInst

/-- Shorthand `TermBelow 800 (.var x)` and `TermBelow 700 (.var x)` with explicit variable index. -/
abbrev tbV8 (x : Nat) (h : x < 800 := by omega) : TermBelow 800 (.var x) := termBelow_var h
abbrev tbV7 (x : Nat) (h : x < 700 := by omega) : TermBelow 700 (.var x) := termBelow_var h

/-- Variable `z` does not appear bound inside `body`. -/
def hornBodyNotBound (z : Nat) : HornBody → Prop
  | .pure f => z ∉ boundVars f
  | .req _ => True
  | .and a b => hornBodyNotBound z a ∧ hornBodyNotBound z b
  | .or a b => hornBodyNotBound z a ∧ hornBodyNotBound z b
  | .ex x a => x ≠ z ∧ hornBodyNotBound z a

theorem hornDerivable_not_bound {body : HornBody} {z : Nat} (hz : z < 899) (hnb : hornBodyNotBound z body) (t : Term) :
    z ∉ boundVars (hornDerivable body t) := by
  have hBeta : ∀ (q : Nat) (b c i u : Term), q ≠ z → z ∉ boundVars (betaAt q b c i u) := fun q b c i u hq => by
    change z ∉ boundVars (.and (.lt u _) (.bEx q _ (.eq b _)))
    simp only [Form.and, Form.bEx, Form.ex, boundVars, List.mem_append, List.mem_cons, List.not_mem_nil, not_or]
    exact ⟨not_false, Ne.symm hq, not_false, not_false⟩
  have hEval : ∀ (b : HornBody), hornBodyNotBound z b → z ∉ boundVars (b.eval (hasBefore (.var hornB) (.var hornC) (.var hornI))) := by
    intro b; induction b with
    | pure f => intro h; exact h
    | req u =>
      intro _
      change z ∉ boundVars (.bEx hornJ (.var hornI) (betaAt hornQ (.var hornB) (.var hornC) (.var hornJ) u))
      simp only [Form.bEx, Form.ex, Form.and, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil, not_or]
      exact ⟨by omega, not_false, hBeta hornQ _ _ _ _ (by omega)⟩
    | and a b iha ihb =>
      intro h; simp only [HornBody.eval, Form.and, boundVars, List.mem_append, not_or]
      exact ⟨iha h.1, ihb h.2⟩
    | or a b iha ihb =>
      intro h; simp only [HornBody.eval, Form.or, boundVars, List.mem_append, not_or]
      exact ⟨iha h.1, ihb h.2⟩
    | ex x a iha =>
      intro h; simp only [HornBody.eval, Form.ex, boundVars, List.mem_cons, not_or]
      exact ⟨Ne.symm h.1, iha h.2⟩
  simp only [hornDerivable, hornLedger, Form.ex, Form.and, Form.bAll, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil, not_or]
  exact ⟨by omega, by omega, by omega, ⟨by omega, not_false, by omega, hBeta hornQ _ _ _ _ (by omega), hEval body hnb⟩,
    hBeta hornQ _ _ _ _ (by omega)⟩

/-- Commuting disjoint variable-for-variable substitutions (used by `horn_ind3_closed` / `horn_ind4_closed`). -/
theorem form_subst_comm_var (f : Form) {x1 y1 x2 y2 : Nat}
    (hne1 : x1 ≠ x2) (hne2 : x1 ≠ y2) (hne3 : y1 ≠ x2)
    (hb1 : x1 ∉ boundVars f) (hb2 : x2 ∉ boundVars f) :
    (f.subst x1 (.var y1)).subst x2 (.var y2) = (f.subst x2 (.var y2)).subst x1 (.var y1) := by
  have ht : ∀ t : Term, (t.subst x1 (.var y1)).subst x2 (.var y2) = (t.subst x2 (.var y2)).subst x1 (.var y1) := fun t => by
    induction t with
    | zero => rfl
    | var z => by_cases h1 : z = x1 <;> by_cases h2 : z = x2 <;> simp [Term.subst, h1, h2, hne1, hne3, Ne.symm hne1, Ne.symm hne2]
    | succ a ih => simp [Term.subst, ih]
    | add a b iha ihb => simp [Term.subst, iha, ihb]
    | mul a b iha ihb => simp [Term.subst, iha, ihb]
  induction f with
  | eq a b => simp [Form.subst, ht]
  | lt a b => simp [Form.subst, ht]
  | imp a b iha ihb =>
    simp only [boundVars, List.mem_append, not_or] at hb1 hb2
    simp [Form.subst, iha hb1.1 hb2.1, ihb hb1.2 hb2.2]
  | neg a ih => simp [Form.subst, ih hb1 hb2]
  | all z a ih =>
    simp only [boundVars, List.mem_cons, not_or] at hb1 hb2
    simp [Form.subst, Ne.symm hb1.1, Ne.symm hb2.1, ih hb1.2 hb2.2]

/-- Ternary-predicate wrapper for `horn_ind_closed` on `pair3T a b c` predicates. -/
def P3 (Q : Form) : Form :=
  .all 700 (.all 701 (.all 702 (.imp (.eq (.var 0) (pair3T (.var 700) (.var 701) (.var 702)))
    (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)))))

abbrev Q3At (Q : Form) (a b c : Term) : Form :=
  ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 700 a).subst 701 b).subst 702 c)

theorem p3_boundIn {Q : Form} (hBQ : AllBoundIn 703 906 Q) : AllBoundIn 700 906 (P3 Q) :=
  allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_eq _ _ _ _)
      (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hBQ z hz))))

theorem p3_not_795 {Q : Form} (hQ795 : 795 ∉ boundVars Q) : 795 ∉ boundVars (P3 Q) := by
  simp only [P3, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil, boundVars_subst, not_or]
  exact ⟨by omega, by omega, by omega, not_false, hQ795⟩

theorem p3_freeBelow1 {Q : Form} (hQ3 : AllFreeBelow 3 Q) : AllFreeBelow 1 (P3 Q) :=
  allFreeBelow_all fun w hw => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
      List.mem_append, pair3T_vars, Term.vars, List.mem_singleton] at hw
    rcases hw.1.1 with (rfl | (rfl | rfl | rfl)) | hq
    · exact Or.inr (by omega)
    · exact Or.inl rfl
    · exact absurd rfl hw.2
    · exact absurd rfl hw.1.2
    · rcases form_freeVars_subst_sub _ 2 (.var 702) hq with h1 | h2
      · rcases form_freeVars_subst_sub _ 1 (.var 701) h1.1 with h3 | h4
        · rcases form_freeVars_subst_sub Q 0 (.var 700) h3.1 with h5 | h6
          · have := hQ3 w h5.1; omega
          · simp [Term.vars] at h6; exact Or.inl h6
        · simp [Term.vars] at h4; exact absurd h4 hw.2
      · simp [Term.vars] at h2; exact absurd h2 hw.1.2

theorem p3_subst0 (Q : Form) (t : Term) :
    (P3 Q).subst 0 t =
    .all 700 (.all 701 (.all 702 (.imp (.eq t (pair3T (.var 700) (.var 701) (.var 702)))
      (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702))))) := by
  have hQ0 : 0 ∉ (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ 2 (.var 702) hm with h1 | h2
    · rcases form_freeVars_subst_sub _ 1 (.var 701) h1.1 with h3 | h4
      · rcases form_freeVars_subst_sub Q 0 (.var 700) h3.1 with h5 | h6
        · exact h5.2 rfl
        · simp [Term.vars] at h6
      · simp [Term.vars] at h4
    · simp [Term.vars] at h2
  simp only [P3, Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
    Horn.form_subst_of_not_free _ 0 t hQ0]

theorem p3_mk {Γ : List Form} {Q : Form} {a b c : Term}
    (hBQ : AllBoundIn 703 906 Q) (hΓ : CtxFreeBelow 700 Γ)
    (ha : TermBelow 700 a) (hb : TermBelow 700 b) (hc : TermBelow 700 c)
    (heq : Prov Γ (.eq (.var 1) (pair3T a b c))) (hq : Prov Γ (Q3At Q a b c)) :
    Prov Γ ((P3 Q).subst 0 (.var 1)) := by
  rw [p3_subst0]
  refine allI 700 (ctxFreeBelow_fresh hΓ (by omega))
    (allI 701 (ctxFreeBelow_fresh hΓ (by omega)) (allI 702 (ctxFreeBelow_fresh hΓ (by omega)) (impI ?_)))
  have hpeq : Prov _ (.and (.and (.eq a (.var 700)) (.eq b (.var 701))) (.eq c (.var 702))) :=
    pair3_inj (eqTrans (eqSymm (weakHead heq)) assumeHead)
  have h700 : Prov _ (.eq a (.var 700)) := andEL (andEL hpeq)
  have h701 : Prov _ (.eq b (.var 701)) := andER (andEL hpeq)
  have h702 : Prov _ (.eq c (.var 702)) := andER hpeq
  have hBQ0 : AllBoundIn 703 906 (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have hBQ1 : AllBoundIn 703 906 ((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 700 a) :=
    fun z hz => by rw [boundVars_subst] at hz; exact hBQ0 z hz
  have hBQ2 : AllBoundIn 703 906 (((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 700 a).subst 701 b) :=
    fun z hz => by rw [boundVars_subst] at hz; exact hBQ1 z hz
  have h1 := eqSubstCtx 702 c (.var 702) _ (safe_of_boundIn_below hBQ2 (termBelow_mono (by omega) hc))
    (safe_of_boundIn_below hBQ2 (termBelow_var (by omega))) h702 (weakHead hq)
  rw [form_subst_self] at h1
  have h2 := eqSubstCtx 701 b (.var 701) _ (safe_of_boundIn_below hBQ1 (termBelow_mono (by omega) hb))
    (safe_of_boundIn_below hBQ1 (termBelow_var (by omega))) h701 h1
  rw [form_subst_self] at h2
  have h3 := eqSubstCtx 700 a (.var 700) _ (safe_of_boundIn_below hBQ0 (termBelow_mono (by omega) ha))
    (safe_of_boundIn_below hBQ0 (termBelow_var (by omega))) h700 h2
  rw [form_subst_self] at h3
  exact h3

theorem p3_use {Γ : List Form} {Q : Form} {a b c : Term}
    (hBQ : AllBoundIn 703 906 Q) (ha : TermBelow 700 a) (hb : TermBelow 700 b) (hc : TermBelow 700 c)
    (hp : Prov Γ ((P3 Q).subst 0 (pair3T a b c))) : Prov Γ (Q3At Q a b c) := by
  rw [p3_subst0] at hp
  have hBQ0 : AllBoundIn 703 906 (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have h1 := allE 700 a _ (safe_of_boundIn_below (allBoundIn_all (lo := 701) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 701) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hBQ0)))) (termBelow_mono (by omega) ha)) hp
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
    term_subst_of_not_free a 700 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 700 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 700 a (termBelow_not_mem hc (by omega))] at h1
  have h2 := allE 701 b _ (safe_of_boundIn_below (allBoundIn_all (lo := 702) (hi := 906) (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hBQ0 z hz)))
    (termBelow_mono (by omega) hb)) h1
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega,
    term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 701 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 701 b (termBelow_not_mem hc (by omega))] at h2
  have h3 := allE 702 c _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_eq _ _ _ _)
    (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact hBQ0 z hz)) (termBelow_mono (by omega) hc)) h2
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a 702 c (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 702 c (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 702 c (termBelow_not_mem hc (by omega))] at h3
  exact impE h3 (eqRefl _)

theorem pAt3_use {Γ : List Form} {Q : Form} {a b c : Term}
    (hBQ : AllBoundIn 703 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ3 : AllFreeBelow 3 Q)
    (ha : TermBelow 700 a) (hb : TermBelow 700 b) (hc : TermBelow 700 c) (hΓ : CtxFreeBelow 700 Γ)
    (hp : Prov Γ (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T a b c))) : Prov Γ (Q3At Q a b c) :=
  p3_use hBQ ha hb hc (pAtE_795 (P3 Q) (pair3T a b c) (p3_boundIn hBQ) (p3_not_795 hQ795) (p3_freeBelow1 hQ3) (termBelow_pair3T ha hb hc) hΓ hp)

theorem horn_ind3_closed {body : HornBody} (hv : body.Valid []) (Q : Form)
    (hBQ : AllBoundIn 703 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ3 : AllFreeBelow 3 Q)
    (hStep : Prov [((body.eval (fun u => .and (hornDerivable body u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1))]
      ((P3 Q).subst 0 (.var 1))) :
    Derives (.all 0 (.all 1 (.all 2 (.imp (hornDerivable body (pair3T (.var 0) (.var 1) (.var 2))) Q)))) := by
  have hInd := horn_ind_closed hv (P3 Q) (p3_boundIn hBQ) (p3_not_795 hQ795) (p3_freeBelow1 hQ3) hStep
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  have hInst := allE (Γ := [hornDerivable body (pair3T (.var 0) (.var 1) (.var 2))]) 0 (pair3T (.var 0) (.var 1) (.var 2))
    (.imp (hornDerivable body (.var 0)) (P3 Q))
    (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn hv _)) (p3_boundIn hBQ))
      (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))) (ofDerives hInd)
  simp only [Form.subst, horn_subst hv (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hInst
  have hQ012 := p3_use hBQ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (impE hInst assumeHead)
  have h700b : 700 ∉ boundVars Q := fun hm => by have := hBQ 700 hm; omega
  have h701b : 701 ∉ boundVars Q := fun hm => by have := hBQ 701 hm; omega
  have h702b : 702 ∉ boundVars Q := fun hm => by have := hBQ 702 hm; omega
  have h700f : 700 ∉ Q.freeVars := allFreeBelow_not_mem hQ3 (by omega)
  have h701f : 701 ∉ Q.freeVars := allFreeBelow_not_mem hQ3 (by omega)
  have h702f : 702 ∉ Q.freeVars := allFreeBelow_not_mem hQ3 (by omega)
  have h701f' : 701 ∉ (Q.subst 0 (.var 700)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub Q 0 (.var 700) hm with h1 | h2; exact h701f h1.1; simp [Term.vars] at h2
  have h702f' : 702 ∉ ((Q.subst 0 (.var 700)).subst 1 (.var 701)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ 1 (.var 701) hm with h1 | h2
    · rcases form_freeVars_subst_sub Q 0 (.var 700) h1.1 with ha | hb; exact h702f ha.1; simp [Term.vars] at hb
    · simp [Term.vars] at h2
  have hEqQ : Q3At Q (.var 0) (.var 1) (.var 2) = Q := by
    dsimp only [Q3At]
    rw [form_subst_comm_var _ (x1 := 701) (y1 := 1) (x2 := 702) (y2 := 2) (by omega) (by omega) (by omega)
          (by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst]; exact h701b)
          (by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst]; exact h702b),
        form_subst_comm_var _ (x1 := 700) (y1 := 0) (x2 := 702) (y2 := 2) (by omega) (by omega) (by omega)
          (by rw [boundVars_subst, boundVars_subst, boundVars_subst]; exact h700b)
          (by rw [boundVars_subst, boundVars_subst, boundVars_subst]; exact h702b),
        form_subst_comp_not_mem _ 2 702 (.var 2) h702f' (by rw [boundVars_subst, boundVars_subst]; exact h702b),
        form_subst_self,
        form_subst_comm_var _ (x1 := 700) (y1 := 0) (x2 := 701) (y2 := 1) (by omega) (by omega) (by omega)
          (by rw [boundVars_subst, boundVars_subst]; exact h700b)
          (by rw [boundVars_subst, boundVars_subst]; exact h701b),
        form_subst_comp_not_mem _ 1 701 (.var 1) h701f' (by rw [boundVars_subst]; exact h701b),
        form_subst_self,
        form_subst_comp_not_mem _ 0 700 (.var 0) h700f h700b,
        form_subst_self]
  rw [hEqQ] at hQ012
  exact hQ012

/-- Quaternary-predicate wrapper for `horn_ind_closed` on `pair4T a b c d` predicates. -/
def P4 (Q : Form) : Form :=
  .all 700 (.all 701 (.all 702 (.all 703 (.imp (.eq (.var 0) (pair4T (.var 700) (.var 701) (.var 702) (.var 703)))
    ((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703))))))

abbrev Q4At (Q : Form) (a b c d : Term) : Form :=
  ((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 700 a).subst 701 b).subst 702 c).subst 703 d)

theorem p4_boundIn {Q : Form} (hBQ : AllBoundIn 704 906 Q) : AllBoundIn 700 906 (P4 Q) :=
  allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_eq _ _ _ _)
        (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hBQ z hz)))))

theorem p4_not_795 {Q : Form} (hQ795 : 795 ∉ boundVars Q) : 795 ∉ boundVars (P4 Q) := by
  simp only [P4, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil, boundVars_subst, not_or]
  exact ⟨by omega, by omega, by omega, by omega, not_false, hQ795⟩

theorem p4_freeBelow1 {Q : Form} (hQ4 : AllFreeBelow 4 Q) : AllFreeBelow 1 (P4 Q) :=
  allFreeBelow_all fun w hw => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
      List.mem_append, pair4T_vars, Term.vars, List.mem_singleton] at hw
    rcases hw.1.1.1 with (rfl | (rfl | rfl | rfl | rfl)) | hq
    · exact Or.inr (by omega)
    · exact Or.inl rfl
    · exact absurd rfl hw.2
    · exact absurd rfl hw.1.2
    · exact absurd rfl hw.1.1.2
    · rcases form_freeVars_subst_sub _ 3 (.var 703) hq with h1 | h2
      · rcases form_freeVars_subst_sub _ 2 (.var 702) h1.1 with h3 | h4
        · rcases form_freeVars_subst_sub _ 1 (.var 701) h3.1 with h5 | h6
          · rcases form_freeVars_subst_sub Q 0 (.var 700) h5.1 with h7 | h8
            · have := hQ4 w h7.1; omega
            · simp [Term.vars] at h8; exact Or.inl h8
          · simp [Term.vars] at h6; exact absurd h6 hw.2
        · simp [Term.vars] at h4; exact absurd h4 hw.1.2
      · simp [Term.vars] at h2; exact absurd h2 hw.1.1.2

theorem p4_subst0 (Q : Form) (t : Term) :
    (P4 Q).subst 0 t =
    .all 700 (.all 701 (.all 702 (.all 703 (.imp (.eq t (pair4T (.var 700) (.var 701) (.var 702) (.var 703)))
      ((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)))))) := by
  have hQ0 : 0 ∉ ((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ 3 (.var 703) hm with h1 | h2
    · rcases form_freeVars_subst_sub _ 2 (.var 702) h1.1 with h3 | h4
      · rcases form_freeVars_subst_sub _ 1 (.var 701) h3.1 with h5 | h6
        · rcases form_freeVars_subst_sub Q 0 (.var 700) h5.1 with h7 | h8
          · exact h7.2 rfl
          · simp [Term.vars] at h8
        · simp [Term.vars] at h6
      · simp [Term.vars] at h4
    · simp [Term.vars] at h2
  simp only [P4, Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega, show (703 : Nat) ≠ 0 by omega,
    Horn.form_subst_of_not_free _ 0 t hQ0]

theorem p4_mk {Γ : List Form} {Q : Form} {a b c d : Term}
    (hBQ : AllBoundIn 704 906 Q) (hΓ : CtxFreeBelow 700 Γ)
    (ha : TermBelow 700 a) (hb : TermBelow 700 b) (hc : TermBelow 700 c) (hd : TermBelow 700 d)
    (heq : Prov Γ (.eq (.var 1) (pair4T a b c d))) (hq : Prov Γ (Q4At Q a b c d)) :
    Prov Γ ((P4 Q).subst 0 (.var 1)) := by
  rw [p4_subst0]
  refine allI 700 (ctxFreeBelow_fresh hΓ (by omega)) (allI 701 (ctxFreeBelow_fresh hΓ (by omega))
    (allI 702 (ctxFreeBelow_fresh hΓ (by omega)) (allI 703 (ctxFreeBelow_fresh hΓ (by omega)) (impI ?_))))
  have hpeq : Prov _ (.and (.and (.and (.eq a (.var 700)) (.eq b (.var 701))) (.eq c (.var 702))) (.eq d (.var 703))) :=
    pair4_inj (eqTrans (eqSymm (weakHead heq)) assumeHead)
  have h700 : Prov _ (.eq a (.var 700)) := andEL (andEL (andEL hpeq))
  have h701 : Prov _ (.eq b (.var 701)) := andER (andEL (andEL hpeq))
  have h702 : Prov _ (.eq c (.var 702)) := andER (andEL hpeq)
  have h703 : Prov _ (.eq d (.var 703)) := andER hpeq
  have hBQ0 : AllBoundIn 704 906 ((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have hBQ1 : AllBoundIn 704 906 (((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 700 a) :=
    fun z hz => by rw [boundVars_subst] at hz; exact hBQ0 z hz
  have hBQ2 : AllBoundIn 704 906 ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 700 a).subst 701 b) :=
    fun z hz => by rw [boundVars_subst] at hz; exact hBQ1 z hz
  have hBQ3 : AllBoundIn 704 906 (((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 700 a).subst 701 b).subst 702 c) :=
    fun z hz => by rw [boundVars_subst] at hz; exact hBQ2 z hz
  have h1 := eqSubstCtx 703 d (.var 703) _ (safe_of_boundIn_below hBQ3 (termBelow_mono (by omega) hd))
    (safe_of_boundIn_below hBQ3 (termBelow_var (by omega))) h703 (weakHead hq)
  rw [form_subst_self] at h1
  have h2 := eqSubstCtx 702 c (.var 702) _ (safe_of_boundIn_below hBQ2 (termBelow_mono (by omega) hc))
    (safe_of_boundIn_below hBQ2 (termBelow_var (by omega))) h702 h1
  rw [form_subst_self] at h2
  have h3 := eqSubstCtx 701 b (.var 701) _ (safe_of_boundIn_below hBQ1 (termBelow_mono (by omega) hb))
    (safe_of_boundIn_below hBQ1 (termBelow_var (by omega))) h701 h2
  rw [form_subst_self] at h3
  have h4 := eqSubstCtx 700 a (.var 700) _ (safe_of_boundIn_below hBQ0 (termBelow_mono (by omega) ha))
    (safe_of_boundIn_below hBQ0 (termBelow_var (by omega))) h700 h3
  rw [form_subst_self] at h4
  exact h4

theorem p4_use {Γ : List Form} {Q : Form} {a b c d : Term}
    (hBQ : AllBoundIn 704 906 Q) (ha : TermBelow 700 a) (hb : TermBelow 700 b) (hc : TermBelow 700 c) (hd : TermBelow 700 d)
    (hp : Prov Γ ((P4 Q).subst 0 (pair4T a b c d))) : Prov Γ (Q4At Q a b c d) := by
  rw [p4_subst0] at hp
  have hBQ0 : AllBoundIn 704 906 ((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have h1 := allE 700 a _ (safe_of_boundIn_below (allBoundIn_all (lo := 701) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 701) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 701) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hBQ0))))) (termBelow_mono (by omega) ha)) hp
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
    term_subst_of_not_free a 700 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 700 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 700 a (termBelow_not_mem hc (by omega)), term_subst_of_not_free d 700 a (termBelow_not_mem hd (by omega))] at h1
  have h2 := allE 701 b _ (safe_of_boundIn_below (allBoundIn_all (lo := 702) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 702) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hBQ0 z hz))))
    (termBelow_mono (by omega) hb)) h1
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
    term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 701 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 701 b (termBelow_not_mem hc (by omega)), term_subst_of_not_free d 701 b (termBelow_not_mem hd (by omega))] at h2
  have h3 := allE 702 c _ (safe_of_boundIn_below (allBoundIn_all (lo := 703) (hi := 906) (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hBQ0 z hz)))
    (termBelow_mono (by omega) hc)) h2
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (703 : Nat) ≠ 702 by omega,
    term_subst_of_not_free a 702 c (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 702 c (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 702 c (termBelow_not_mem hc (by omega)), term_subst_of_not_free d 702 c (termBelow_not_mem hd (by omega))] at h3
  have h4 := allE 703 d _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_eq _ _ _ _)
    (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hBQ0 z hz)) (termBelow_mono (by omega) hd)) h3
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a 703 d (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 703 d (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 703 d (termBelow_not_mem hc (by omega)), term_subst_of_not_free d 703 d (termBelow_not_mem hd (by omega))] at h4
  exact impE h4 (eqRefl _)

theorem pAt4_use {Γ : List Form} {Q : Form} {a b c d : Term}
    (hBQ : AllBoundIn 704 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ4 : AllFreeBelow 4 Q)
    (ha : TermBelow 700 a) (hb : TermBelow 700 b) (hc : TermBelow 700 c) (hd : TermBelow 700 d) (hΓ : CtxFreeBelow 700 Γ)
    (hp : Prov Γ (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T a b c d))) : Prov Γ (Q4At Q a b c d) :=
  p4_use hBQ ha hb hc hd (pAtE_795 (P4 Q) (pair4T a b c d) (p4_boundIn hBQ) (p4_not_795 hQ795) (p4_freeBelow1 hQ4) (termBelow_pair4T ha hb hc hd) hΓ hp)

theorem horn_ind4_closed {body : HornBody} (hv : body.Valid []) (Q : Form)
    (hBQ : AllBoundIn 704 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ4 : AllFreeBelow 4 Q)
    (hStep : Prov [((body.eval (fun u => .and (hornDerivable body u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1))]
      ((P4 Q).subst 0 (.var 1))) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (hornDerivable body (pair4T (.var 0) (.var 1) (.var 2) (.var 3))) Q))))) := by
  have hInd := horn_ind_closed hv (P4 Q) (p4_boundIn hBQ) (p4_not_795 hQ795) (p4_freeBelow1 hQ4) hStep
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  have hInst := allE (Γ := [hornDerivable body (pair4T (.var 0) (.var 1) (.var 2) (.var 3))]) 0 (pair4T (.var 0) (.var 1) (.var 2) (.var 3))
    (.imp (hornDerivable body (.var 0)) (P4 Q))
    (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn hv _)) (p4_boundIn hBQ))
      (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))) (ofDerives hInd)
  simp only [Form.subst, horn_subst hv (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hInst
  have hQ0123 := p4_use hBQ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (impE hInst assumeHead)
  have h700b : 700 ∉ boundVars Q := fun hm => by have := hBQ 700 hm; omega
  have h701b : 701 ∉ boundVars Q := fun hm => by have := hBQ 701 hm; omega
  have h702b : 702 ∉ boundVars Q := fun hm => by have := hBQ 702 hm; omega
  have h703b : 703 ∉ boundVars Q := fun hm => by have := hBQ 703 hm; omega
  have h700f : 700 ∉ Q.freeVars := allFreeBelow_not_mem hQ4 (by omega)
  have h701f : 701 ∉ Q.freeVars := allFreeBelow_not_mem hQ4 (by omega)
  have h702f : 702 ∉ Q.freeVars := allFreeBelow_not_mem hQ4 (by omega)
  have h703f : 703 ∉ Q.freeVars := allFreeBelow_not_mem hQ4 (by omega)
  have h701f' : 701 ∉ (Q.subst 0 (.var 700)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub Q 0 (.var 700) hm with h1 | h2; exact h701f h1.1; simp [Term.vars] at h2
  have h702f' : 702 ∉ ((Q.subst 0 (.var 700)).subst 1 (.var 701)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ 1 (.var 701) hm with h1 | h2
    · rcases form_freeVars_subst_sub Q 0 (.var 700) h1.1 with ha | hb; exact h702f ha.1; simp [Term.vars] at hb
    · simp [Term.vars] at h2
  have h703f' : 703 ∉ (((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub _ 2 (.var 702) hm with h1 | h2
    · rcases form_freeVars_subst_sub _ 1 (.var 701) h1.1 with h3 | h4
      · rcases form_freeVars_subst_sub Q 0 (.var 700) h3.1 with h5 | h6; exact h703f h5.1; simp [Term.vars] at h6
      · simp [Term.vars] at h4
    · simp [Term.vars] at h2
  have hEqQ : Q4At Q (.var 0) (.var 1) (.var 2) (.var 3) = Q := by
    dsimp only [Q4At]
    rw [form_subst_comm_var _ (x1 := 702) (y1 := 2) (x2 := 703) (y2 := 3) (by omega) (by omega) (by omega) (by simp [boundVars_subst, h702b]) (by simp [boundVars_subst, h703b]),
        form_subst_comm_var _ (x1 := 701) (y1 := 1) (x2 := 703) (y2 := 3) (by omega) (by omega) (by omega) (by simp [boundVars_subst, h701b]) (by simp [boundVars_subst, h703b]),
        form_subst_comm_var _ (x1 := 700) (y1 := 0) (x2 := 703) (y2 := 3) (by omega) (by omega) (by omega) (by simp [boundVars_subst, h700b]) (by simp [boundVars_subst, h703b]),
        form_subst_comp_not_mem _ 3 703 (.var 3) h703f' (by simp [boundVars_subst, h703b]), form_subst_self,
        form_subst_comm_var _ (x1 := 701) (y1 := 1) (x2 := 702) (y2 := 2) (by omega) (by omega) (by omega) (by simp [boundVars_subst, h701b]) (by simp [boundVars_subst, h702b]),
        form_subst_comm_var _ (x1 := 700) (y1 := 0) (x2 := 702) (y2 := 2) (by omega) (by omega) (by omega) (by simp [boundVars_subst, h700b]) (by simp [boundVars_subst, h702b]),
        form_subst_comp_not_mem _ 2 702 (.var 2) h702f' (by simp [boundVars_subst, h702b]), form_subst_self,
        form_subst_comm_var _ (x1 := 700) (y1 := 0) (x2 := 701) (y2 := 1) (by omega) (by omega) (by omega) (by simp [boundVars_subst, h700b]) (by simp [boundVars_subst, h701b]),
        form_subst_comp_not_mem _ 1 701 (.var 1) h701f' (by simp [boundVars_subst, h701b]), form_subst_self,
        form_subst_comp_not_mem _ 0 700 (.var 0) h700f h700b, form_subst_self]
  rw [hEqQ] at hQ0123
  exact hQ0123

/-! ## 2. Pair-Coded List Algebra (`MemL`, `SubL`) -/

theorem memL_not_bound {z : Nat} (hz1 : 803 ≤ z) (hz2 : z < 899) (a xs : Term) :
    z ∉ boundVars (MemL a xs) :=
  hornDerivable_not_bound (body := memLBody) hz2 (by simp [memLBody, hornBodyNotBound, boundVars]; omega) _

theorem memL_not_nil_closed : Derives (.all 0 (.neg (MemL (.var 0) nilL))) := by
  refine allI 0 (freshInCtx_nil _) (negI ?_)
  have hQ800 : AllFreeBelow 800 Form.bot := by simp [AllFreeBelow, Form.bot, Form.freeVars, Term.vars]
  refine horn_elim_head memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_zero 800)) ?_
  rw [memL_eval_subst]
  refine orE2_head ?_ ?_
  · refine exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ800 ?_
    exact negE (cons_ne_zero (.var hv0) (.var hv1)) (eqSymm (pair_injR assumeHead))
  · refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ800 ?_
    exact negE (cons_ne_zero (.var hv1) (.var hv2)) (eqSymm (pair_injR (andEL assumeHead)))

theorem memL_not_nil {Γ : List Form} {a : Term} (ha : TermBelow 800 a) : Prov Γ (.neg (MemL a nilL)) := by
  have hi := inst0 (Γ := Γ) memL_not_nil_closed (allBoundIn_neg (memL_boundIn _ _)) ha
  simp only [Form.subst, memL_subst (z := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact hi

theorem memL_lt_closed : Derives (.all 0 (.all 1 (.imp (MemL (.var 0) (.var 1)) (.lt (.var 0) (.var 1))))) := by
  let Q : Form := .lt (.var 0) (.var 1)
  have hBQ : AllBoundIn 702 906 Q := allBoundIn_lt _ _ _ _
  have hQ795 : 795 ∉ boundVars Q := by simp [Q, boundVars]
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_lt (termBelow_var (by omega)) (termBelow_var (by omega))
  refine horn_ind2_closed memLBody_valid Q hBQ hQ795 hQ2 ?_
  have hEv2 := allFreeBelow_horn_ind_eval memLBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
      (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
        · have := p2_freeBelow1 hQ2 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  have hEvEq : ((memLBody.eval (fun u => .and (hornDerivable memLBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (.var hv0) (consL (.var hv0) (.var hv1))))))
          (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (consL (.var hv1) (.var hv2))))
            (.and (MemL (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))) := by
    conv => lhs; arg 1; arg 2; unfold memLBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
      Form.subst, Code.pairT_subst, consT_subst, horn_subst memLBody_valid (x := hornV) (Or.inl (by omega)),
      MemL, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
  have hQ2AtEq : ∀ a b, TermBelow 700 a → TermBelow 700 b → Q2At Q a b = .lt a b := fun a b ha hb => by
    simp only [Q2At, Q, Form.subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega,
      show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega))]
  rw [hEvEq] at hEv2 ⊢
  refine orE2_head ?_ ?_
  · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
    simp only [Form.subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (termBelow_var (by omega))
      (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega))) assumeHead ?_
    rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))]
    exact cons_head_lt (.var 10) (.var 11)
  · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (memL_boundIn _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right hEv2) fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, consT_subst,
      memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
    rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_var (by omega))
      (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))]
    exact ltTransCtx hIH (cons_tail_lt (.var 11) (.var 12))

theorem memL_lt {Γ : List Form} {a xs : Term} (ha : TermBelow 800 a) (hxs : TermBelow 800 xs)
    (h : Prov Γ (MemL a xs)) : Prov Γ (.lt a xs) := by
  have hi := inst01 (Γ := Γ) memL_lt_closed (allBoundIn_imp (memL_boundIn _ _) (allBoundIn_lt _ _ _ _)) ha hxs
  simp only [Form.subst, memL_subst (z := 0) (Or.inl (by omega)), memL_subst (z := 1) (Or.inl (by omega)),
    memL_subst (z := 906) (Or.inr (by omega)), memL_subst (z := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 xs (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem memL_cons_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (MemL (.var 0) (consL (.var 1) (.var 2))) (.or (.eq (.var 0) (.var 1)) (MemL (.var 0) (.var 2))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  let Q := Form.or (.eq (.var 0) (.var 1)) (MemL (.var 0) (.var 2))
  have hQ3 : AllFreeBelow 3 Q :=
    allFreeBelow_or (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))
      (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
  have hEv3 : AllFreeBelow 3 ((memLBody.eval (hornDerivable memLBody)).subst hornV (pairT (.var 0) (consL (.var 1) (.var 2)))) :=
    allFreeBelow_horn_eval memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega))))
  refine horn_elim_head memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [memL_eval_subst] at hEv3 ⊢
  refine orE2_head ?_ ?_
  · refine exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) (allFreeBelow_mono (by omega) hQ3) ?_
    exact orIL (eqTrans (pair_injL assumeHead) (eqSymm (cons_injL (pair_injR assumeHead))))
  · refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (memL_boundIn _ _)) (ctxFreeBelow_nil 3) hQ3 (allFreeBelow_or_right hEv3) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, consT_subst,
      memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    exact orIR (memL_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm (pair_injL (andEL assumeHead))) (eqSymm (cons_injR (pair_injR (andEL assumeHead)))) (andER assumeHead))

theorem memL_cons_inv {Γ : List Form} {a b xs : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hxs : TermBelow 800 xs)
    (h : Prov Γ (MemL a (consL b xs))) : Prov Γ (.or (.eq a b) (MemL a xs)) := by
  have hi := inst012 (Γ := Γ) memL_cons_inv_closed
    (allBoundIn_imp (memL_boundIn _ _) (allBoundIn_or (allBoundIn_eq _ _ _ _) (memL_boundIn _ _))) ha hb hxs
  simp only [Form.subst, form_subst_or, consT_subst,
    memL_subst (z := 0) (Or.inl (by omega)), memL_subst (z := 1) (Or.inl (by omega)), memL_subst (z := 2) (Or.inl (by omega)),
    memL_subst (z := 906) (Or.inr (by omega)), memL_subst (z := 907) (Or.inr (by omega)), memL_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 xs (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 xs (termBelow_not_mem hb (by omega))] at hi
  exact impE hi h

/-- Subset relation on pair-coded lists: `∀ z < xs, MemL z xs → MemL z ys`. -/
def SubL (xs ys : Term) : Form :=
  .bAll fb0 xs (.imp (MemL (.var fb0) xs) (MemL (.var fb0) ys))

theorem subL_boundIn (xs ys : Term) : AllBoundIn 800 906 (SubL xs ys) :=
  allBoundIn_bAll (by omega) (by omega) (allBoundIn_imp (memL_boundIn _ _) (memL_boundIn _ _))

theorem subL_subst {z : Nat} (hz1 : z ≠ fb0) (hz2 : z < 900 ∨ 906 ≤ z) (xs ys s : Term) :
    (SubL xs ys).subst z s = SubL (xs.subst z s) (ys.subst z s) := by
  simp only [SubL, Form.bAll, Form.subst, memL_subst hz2, Term.subst, Ne.symm hz1, ↓reduceIte]

theorem subL_freeVars (xs ys : Term) (z : Nat) (hz : z ∈ (SubL xs ys).freeVars) :
    z ∈ xs.vars ∨ z ∈ ys.vars := by
  simp only [SubL, Form.bAll, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
  rcases hz.1 with (rfl | hxs) | (hm1 | hm2)
  · exact absurd rfl hz.2
  · exact Or.inl hxs
  · rcases (pairT_vars (.var fb0) xs z).mp (hornDerivable_freeVars memLBody_valid _ z hm1) with h1 | h2
    · simp [Term.vars] at h1; exact absurd h1 hz.2
    · exact Or.inl h2
  · rcases (pairT_vars (.var fb0) ys z).mp (hornDerivable_freeVars memLBody_valid _ z hm2) with h1 | h2
    · simp [Term.vars] at h1; exact absurd h1 hz.2
    · exact Or.inr h2

theorem allFreeBelow_subL {N : Nat} {xs ys : Term} (hxs : TermBelow N xs) (hys : TermBelow N ys) :
    AllFreeBelow N (SubL xs ys) := fun z hz => by
  rcases subL_freeVars xs ys z hz with h | h; exact hxs z h; exact hys z h

theorem valid_pure_subL {bound : List Nat} {xs ys : Term}
    (hxs : ∀ z ∈ xs.vars, z = hornV ∨ z ∈ bound) (hys : ∀ z ∈ ys.vars, z = hornV ∨ z ∈ bound) :
    HornBody.Valid bound (.pure (SubL xs ys)) :=
  ⟨subL_boundIn xs ys, fun z hz => by rcases subL_freeVars xs ys z hz with h | h; exact hxs z h; exact hys z h⟩

theorem subL_intro {Γ : List Form} (v : Nat) {xs ys : Term}
    (hv800 : v < 800) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hfbΓ : FreshInCtx fb0 Γ) (hvΓ : FreshInCtx v Γ) (hvxs : v ∉ xs.vars) (hvys : v ∉ ys.vars)
    (h : Prov (MemL (.var v) xs :: .lt (.var v) xs :: Γ) (MemL (.var v) ys)) : Prov Γ (SubL xs ys) := by
  refine allI_rename fb0 v (.imp (.lt (.var fb0) xs) (.imp (MemL (.var fb0) xs) (MemL (.var fb0) ys)))
    hfbΓ hvΓ
    (not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars, hvxs]; omega)
      (not_mem_freeVars_imp (hornDerivable_not_free memLBody_valid (by simp [pairT_vars, Term.vars, hvxs]; omega))
        (hornDerivable_not_free memLBody_valid (by simp [pairT_vars, Term.vars, hvys]; omega))))
    (fun hm => by
      have := allBoundIn_imp (lo := 800) (hi := 906) (allBoundIn_lt _ _ _ _)
        (allBoundIn_imp (memL_boundIn (.var fb0) xs) (memL_boundIn (.var fb0) ys)) v hm
      omega)
    (fun hm => by
      simp only [boundVars, List.mem_append, List.not_mem_nil] at hm
      rcases hm with h1 | (h2 | h3)
      · exact h1
      · exact memL_not_bound (by omega) (by omega) _ _ h2
      · exact memL_not_bound (by omega) (by omega) _ _ h3) ?_
  simp only [Form.subst, memL_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs fb0 (.var v) (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys fb0 (.var v) (termBelow_not_mem hys (by omega))]
  exact impI (impI h)

theorem subL_mem {Γ : List Form} {a xs ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hsub : Prov Γ (SubL xs ys)) (hmem : Prov Γ (MemL a xs)) : Prov Γ (MemL a ys) := by
  have hlt := memL_lt ha hxs hmem
  have hi := allE fb0 a _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (memL_boundIn _ _) (memL_boundIn _ _))) ha) hsub
  simp only [Form.subst, memL_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs fb0 a (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys fb0 a (termBelow_not_mem hys (by omega))] at hi
  exact impE (impE hi hlt) hmem

theorem subL_congr_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) (.imp (SubL (.var 0) (.var 1)) (SubL (.var 2) (.var 3))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
  have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))
    (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 4)))
  refine subL_intro 10 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
    (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]) ?_
  exact memL_congr (tbV8 10) (tbV8 1) (tbV8 10) (tbV8 3) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
    (subL_mem (tbV8 10) (tbV8 0) (tbV8 1) (weakHead (weakHead assumeHead))
      (memL_congr (tbV8 10) (tbV8 2) (tbV8 10) (tbV8 0)
        (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead))

theorem subL_congr {Γ : List Form} {xs1 ys1 xs2 ys2 : Term}
    (hx1 : TermBelow 800 xs1) (hy1 : TermBelow 800 ys1) (hx2 : TermBelow 800 xs2) (hy2 : TermBelow 800 ys2)
    (he1 : Prov Γ (.eq xs1 xs2)) (he2 : Prov Γ (.eq ys1 ys2)) (h : Prov Γ (SubL xs1 ys1)) : Prov Γ (SubL xs2 ys2) := by
  have hi := inst0123 (Γ := Γ) subL_congr_closed
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (subL_boundIn _ _) (subL_boundIn _ _))))
    hx1 hy1 hx2 hy2
  simp only [Form.subst, subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
    subL_subst (z := 2) (by omega) (Or.inl (by omega)), subL_subst (z := 3) (by omega) (Or.inl (by omega)),
    subL_subst (z := 906) (by omega) (Or.inr (by omega)), subL_subst (z := 907) (by omega) (Or.inr (by omega)),
    subL_subst (z := 908) (by omega) (Or.inr (by omega)), subL_subst (z := 909) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free xs1 907 ys1 (termBelow_not_mem hx1 (by omega)),
    term_subst_of_not_free xs1 908 xs2 (termBelow_not_mem hx1 (by omega)),
    term_subst_of_not_free xs1 909 ys2 (termBelow_not_mem hx1 (by omega)),
    term_subst_of_not_free ys1 908 xs2 (termBelow_not_mem hy1 (by omega)),
    term_subst_of_not_free ys1 909 ys2 (termBelow_not_mem hy1 (by omega)),
    term_subst_of_not_free xs2 909 ys2 (termBelow_not_mem hx2 (by omega))] at hi
  exact impE (impE (impE hi he1) he2) h

theorem subL_refl {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs) : Prov Γ (SubL xs xs) := by
  have hClosed : Derives (.all 0 (SubL (.var 0) (.var 0))) :=
    allI 0 (freshInCtx_nil _) (subL_intro 10 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
      (freshInCtx_nil _) (freshInCtx_nil _) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead)
  have hi := inst0 (Γ := Γ) hClosed (subL_boundIn _ _) hxs
  simp only [subL_subst (z := 0) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact hi

theorem subL_trans {Γ : List Form} {xs ys zs : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hzs : TermBelow 800 zs)
    (h1 : Prov Γ (SubL xs ys)) (h2 : Prov Γ (SubL ys zs)) : Prov Γ (SubL xs zs) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (SubL (.var 0) (.var 1)) (.imp (SubL (.var 1) (.var 2)) (SubL (.var 0) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 3))
    refine subL_intro 10 (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]) ?_
    exact subL_mem (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead (weakHead assumeHead))
      (subL_mem (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead (weakHead (weakHead assumeHead))) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (subL_boundIn _ _) (subL_boundIn _ _))) hxs hys hzs
  simp only [Form.subst, subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
    subL_subst (z := 2) (by omega) (Or.inl (by omega)), subL_subst (z := 906) (by omega) (Or.inr (by omega)),
    subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free xs 907 ys (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 908 zs (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 908 zs (termBelow_not_mem hys (by omega))] at hi
  exact impE (impE hi h1) h2

theorem subL_nil {Γ : List Form} {ys : Term} (hys : TermBelow 800 ys) : Prov Γ (SubL nilL ys) := by
  have hClosed : Derives (.all 0 (SubL nilL (.var 0))) :=
    allI 0 (freshInCtx_nil _) (subL_intro 10 (by omega) (termBelow_zero 800) (termBelow_var (by omega))
      (freshInCtx_nil _) (freshInCtx_nil _) (by simp [Term.vars]) (by simp [Term.vars])
      (botE (negE (ltZeroCtx (.var 10)) (weakHead assumeHead))))
  have hi := inst0 (Γ := Γ) hClosed (subL_boundIn _ _) hys
  simp only [subL_subst (z := 0) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact hi

theorem subL_cons {Γ : List Form} {a xs ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hm : Prov Γ (MemL a ys)) (hs : Prov Γ (SubL xs ys)) : Prov Γ (SubL (consL a xs) ys) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (MemL (.var 0) (.var 2)) (.imp (SubL (.var 1) (.var 2)) (SubL (consL (.var 0) (.var 1)) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)))) (ctxFreeBelow_nil 3))
    refine subL_intro 10 (by omega) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (by simp [consT, pairT_vars, Term.vars]) (by simp [Term.vars]) ?_
    refine orE (memL_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead) ?_ ?_
    · exact memL_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    · exact subL_mem (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (weakHead (weakHead (weakHead assumeHead))) assumeHead
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (memL_boundIn _ _) (allBoundIn_imp (subL_boundIn _ _) (subL_boundIn _ _))) ha hxs hys
  simp only [Form.subst, consT_subst,
    memL_subst (z := 0) (Or.inl (by omega)), memL_subst (z := 1) (Or.inl (by omega)), memL_subst (z := 2) (Or.inl (by omega)),
    memL_subst (z := 906) (Or.inr (by omega)), memL_subst (z := 907) (Or.inr (by omega)), memL_subst (z := 908) (Or.inr (by omega)),
    subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
    subL_subst (z := 2) (by omega) (Or.inl (by omega)), subL_subst (z := 906) (by omega) (Or.inr (by omega)),
    subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 xs (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 ys (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free xs 908 ys (termBelow_not_mem hxs (by omega))] at hi
  exact impE (impE hi hm) hs

theorem subL_cons_right {Γ : List Form} {a xs ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hs : Prov Γ (SubL xs ys)) : Prov Γ (SubL xs (consL a ys)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (SubL (.var 1) (.var 2)) (SubL (.var 1) (consL (.var 0) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 3)
    refine subL_intro 10 (by omega) (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (by simp [Term.vars]) (by simp [consT, pairT_vars, Term.vars]) ?_
    exact memL_tail (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (subL_mem (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead (weakHead assumeHead)) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (subL_boundIn _ _) (subL_boundIn _ _)) ha hxs hys
  simp only [Form.subst, consT_subst,
    subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
    subL_subst (z := 2) (by omega) (Or.inl (by omega)), subL_subst (z := 906) (by omega) (Or.inr (by omega)),
    subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 xs (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 ys (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free xs 908 ys (termBelow_not_mem hxs (by omega))] at hi
  exact impE hi hs

theorem subL_cons_mono {Γ : List Form} {a xs ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hs : Prov Γ (SubL xs ys)) : Prov Γ (SubL (consL a xs) (consL a ys)) :=
  subL_cons ha hxs (termBelow_consL ha hys) (memL_head ha hys) (subL_cons_right ha hxs hys hs)

theorem subL_swap {Γ : List Form} {a b xs : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hxs : TermBelow 800 xs) :
    Prov Γ (SubL (consL a (consL b xs)) (consL b (consL a xs))) :=
  subL_cons ha (termBelow_consL hb hxs) (termBelow_consL hb (termBelow_consL ha hxs))
    (memL_tail ha hb (termBelow_consL ha hxs) (memL_head ha hxs))
    (subL_cons hb hxs (termBelow_consL hb (termBelow_consL ha hxs))
      (memL_head hb (termBelow_consL ha hxs))
      (subL_cons_right hb hxs (termBelow_consL ha hxs) (subL_cons_right ha hxs hxs (subL_refl hxs))))

theorem subL_dup {Γ : List Form} {a xs : Term} (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) :
    Prov Γ (SubL (consL a (consL a xs)) (consL a xs)) :=
  subL_cons ha (termBelow_consL ha hxs) (termBelow_consL ha hxs) (memL_head ha hxs) (subL_refl (termBelow_consL ha hxs))

/-! ## 3. Single-Environment Lookup (`LookupEnv`, `EnvBound`, `EnvOk`, `EnvEq`, `EnvAgreeExcept`) -/

abbrev bindVar (x : Term) : Term := tagT 0 x
abbrev bindVal (x v : Term) : Term := tagT 1 (pairT x v)
abbrev resBound : Term := tagT 0 .zero
abbrev resVal (n : Term) : Term := tagT 1 n

theorem termBelow_bindVar {N : Nat} {x : Term} (h : TermBelow N x) : TermBelow N (bindVar x) := termBelow_tagT 0 h
theorem termBelow_bindVal {N : Nat} {x v : Term} (hx : TermBelow N x) (hv : TermBelow N v) : TermBelow N (bindVal x v) :=
  termBelow_tagT 1 (termBelow_pairT hx hv)
theorem termBelow_resBound (N : Nat) : TermBelow N resBound := termBelow_tagT 0 (termBelow_zero N)
theorem termBelow_resVal {N : Nat} {n : Term} (h : TermBelow N n) : TermBelow N (resVal n) := termBelow_tagT 1 h

/-- `LookupEnv env x res`: lookup variable `x` in single environment `env` (default `resVal 0`). -/
def lookupEnvBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pair3T nilL (.var hv0) (resVal .zero)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv0) resBound)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2) (.var hv3))))
        (.and (.pure (.neg (.eq (.var hv0) (.var hv2)))) (.req (pair3T (.var hv1) (.var hv2) (.var hv3)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.pure (.eq (.var hornV) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv0) (resVal (.var hv1))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3) (.var hv4))))
        (.and (.pure (.neg (.eq (.var hv0) (.var hv3)))) (.req (pair3T (.var hv2) (.var hv3) (.var hv4)))))))))))))

theorem lookupEnvBody_valid : lookupEnvBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 valid_term_zero (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 valid_term_zero))⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_cons (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 valid_term_zero))⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl))
        (valid_term_pair3 (valid_term_cons (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp))))
          (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
        valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_cons (valid_term_tag 1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 (valid_term_var (Or.inr (by simp)))))⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl))
        (valid_term_pair3 (valid_term_cons (valid_term_tag 1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_var (Or.inr (by simp))))
          (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
        valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def LookupEnv (env x res : Term) : Form := hornDerivable lookupEnvBody (pair3T env x res)

theorem lookupEnv_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (env x res s : Term) :
    (LookupEnv env x res).subst z s = LookupEnv (env.subst z s) (x.subst z s) (res.subst z s) := by
  simp only [LookupEnv, horn_subst lookupEnvBody_valid hz, Code.pairT_subst]
theorem lookupEnv_boundIn (env x res : Term) : AllBoundIn 800 906 (LookupEnv env x res) :=
  hornDerivable_boundIn lookupEnvBody_valid _
theorem lookupEnv_not_bound {z : Nat} (hz1 : 805 ≤ z) (hz2 : z < 899) (env x res : Term) :
    z ∉ boundVars (LookupEnv env x res) :=
  hornDerivable_not_bound (body := lookupEnvBody) hz2 (by simp [lookupEnvBody, hornBodyNotBound, boundVars]; omega) _
theorem lookupEnv_congr {Γ : List Form} {e1 x1 r1 e2 x2 r2 : Term}
    (he1 : TermBelow 800 e1) (hx1 : TermBelow 800 x1) (hr1 : TermBelow 800 r1)
    (he2 : TermBelow 800 e2) (hx2 : TermBelow 800 x2) (hr2 : TermBelow 800 r2)
    (h1 : Prov Γ (.eq e1 e2)) (h2 : Prov Γ (.eq x1 x2)) (h3 : Prov Γ (.eq r1 r2))
    (h : Prov Γ (LookupEnv e1 x1 r1)) : Prov Γ (LookupEnv e2 x2 r2) :=
  hornDerivable_congr lookupEnvBody_valid (termBelow_pair3T he1 hx1 hr1) (termBelow_pair3T he2 hx2 hr2) (pair3_congr h1 h2 h3) h

theorem lookupEnv_eval_subst (u : Term) :
    (lookupEnvBody.eval (hornDerivable lookupEnvBody)).subst hornV u =
    .or (.ex hv0 (.eq u (pair3T nilL (.var hv0) (resVal .zero))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv0) resBound))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2) (.var hv3)))
          (.and (.neg (.eq (.var hv0) (.var hv2))) (LookupEnv (.var hv1) (.var hv2) (.var hv3))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq u (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv0) (resVal (.var hv1)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3) (.var hv4)))
          (.and (.neg (.eq (.var hv0) (.var hv3))) (LookupEnv (.var hv2) (.var hv3) (.var hv4)))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold lookupEnvBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    horn_subst lookupEnvBody_valid (x := hornV) (Or.inl (by omega)), LookupEnv, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]

theorem lookupEnv_nil {Γ : List Form} {x : Term} (hx : TermBelow 800 x) :
    Prov Γ (LookupEnv nilL x (resVal .zero)) := by
  refine horn_intro lookupEnvBody_valid (termBelow_pair3T (termBelow_zero 800) hx (termBelow_resVal (termBelow_zero 800))) ?_
  rw [lookupEnv_eval_subst]; refine orIL (exI_b hv0 x _ (allBoundIn_eq _ _ _ _) hx ?_)
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega))]
  exact eqRefl _

theorem lookupEnv_bindVar_eq {Γ : List Form} {x env : Term} (hx : TermBelow 800 x) (henv : TermBelow 800 env) :
    Prov Γ (LookupEnv (consL (bindVar x) env) x resBound) := by
  refine horn_intro lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar hx) henv) hx (termBelow_resBound 800)) ?_
  rw [lookupEnv_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hx ?_
  simp only [Form.subst, form_subst_ex_ne (show hv1 ≠ hv0 by omega), tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free env hv0 x (termBelow_not_mem henv (by omega))]
  refine exI_b hv1 env _ (allBoundIn_eq _ _ _ _) henv ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv1 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free env hv1 env (termBelow_not_mem henv (by omega))]
  exact eqRefl _

theorem lookupEnv_bindVar_ne {Γ : List Form} {y env x res : Term}
    (hy : TermBelow 800 y) (henv : TermBelow 800 env) (hx : TermBelow 800 x) (hres : TermBelow 800 res)
    (hne : Prov Γ (.neg (.eq y x))) (h : Prov Γ (LookupEnv env x res)) :
    Prov Γ (LookupEnv (consL (bindVar y) env) x res) := by
  refine horn_intro lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar hy) henv) hx hres) ?_
  rw [lookupEnv_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_b hv0 y _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _)))))) hy ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), tagT_subst, Code.pairT_subst, consT_subst,
    lookupEnv_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free y hv0 y (termBelow_not_mem hy (by omega)), term_subst_of_not_free env hv0 y (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x hv0 y (termBelow_not_mem hx (by omega)), term_subst_of_not_free res hv0 y (termBelow_not_mem hres (by omega))]
  refine exI_b hv1 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _))))) henv ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, lookupEnv_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free y hv1 env (termBelow_not_mem hy (by omega)), term_subst_of_not_free env hv1 env (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x hv1 env (termBelow_not_mem hx (by omega)), term_subst_of_not_free res hv1 env (termBelow_not_mem hres (by omega))]
  refine exI_b hv2 x _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _)))) hx ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, lookupEnv_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega,
    term_subst_of_not_free y hv2 x (termBelow_not_mem hy (by omega)), term_subst_of_not_free env hv2 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x hv2 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free res hv2 x (termBelow_not_mem hres (by omega))]
  refine exI_b hv3 res _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _))) hres ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst, lookupEnv_subst (z := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free y hv3 res (termBelow_not_mem hy (by omega)), term_subst_of_not_free env hv3 res (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x hv3 res (termBelow_not_mem hx (by omega)), term_subst_of_not_free res hv3 res (termBelow_not_mem hres (by omega))]
  exact andI (eqRefl _) (andI hne h)

theorem lookupEnv_bindVal_eq {Γ : List Form} {x v env : Term}
    (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env) :
    Prov Γ (LookupEnv (consL (bindVal x v) env) x (resVal v)) := by
  refine horn_intro lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal hx hv) henv) hx (termBelow_resVal hv)) ?_
  rw [lookupEnv_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))) hx ?_
  simp only [Form.subst, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free v hv0 x (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv0 x (termBelow_not_mem henv (by omega))]
  refine exI_b hv1 v _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hv ?_
  simp only [Form.subst, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst, consT_subst,
    Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 v (termBelow_not_mem hx (by omega)), term_subst_of_not_free v hv1 v (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv1 v (termBelow_not_mem henv (by omega))]
  refine exI_b hv2 env _ (allBoundIn_eq _ _ _ _) henv ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv2 env (termBelow_not_mem hx (by omega)), term_subst_of_not_free v hv2 env (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv2 env (termBelow_not_mem henv (by omega))]
  exact eqRefl _

theorem lookupEnv_bindVal_ne {Γ : List Form} {y v env x res : Term}
    (hy : TermBelow 800 y) (hv : TermBelow 800 v) (henv : TermBelow 800 env) (hx : TermBelow 800 x) (hres : TermBelow 800 res)
    (hne : Prov Γ (.neg (.eq y x))) (h : Prov Γ (LookupEnv env x res)) :
    Prov Γ (LookupEnv (consL (bindVal y v) env) x res) := by
  refine horn_intro lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal hy hv) henv) hx hres) ?_
  rw [lookupEnv_eval_subst]; refine orIR (orIR (orIR (orIR ?_)))
  refine exI_b hv0 y _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _))))))) hy ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free y hv0 y (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv0 y (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv0 y (termBelow_not_mem henv (by omega)), term_subst_of_not_free x hv0 y (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free res hv0 y (termBelow_not_mem hres (by omega))]
  refine exI_b hv1 v _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _)))))) hv ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), tagT_subst, Code.pairT_subst, consT_subst,
    lookupEnv_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free y hv1 v (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv1 v (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv1 v (termBelow_not_mem henv (by omega)), term_subst_of_not_free x hv1 v (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free res hv1 v (termBelow_not_mem hres (by omega))]
  refine exI_b hv2 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _))))) henv ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, lookupEnv_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free y hv2 env (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv2 env (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv2 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free x hv2 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free res hv2 env (termBelow_not_mem hres (by omega))]
  refine exI_b hv3 x _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _)))) hx ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv4 ≠ hv3 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, lookupEnv_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv4 ≠ hv3 by omega,
    term_subst_of_not_free y hv3 x (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv3 x (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv3 x (termBelow_not_mem henv (by omega)), term_subst_of_not_free x hv3 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free res hv3 x (termBelow_not_mem hres (by omega))]
  refine exI_b hv4 res _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _))) hres ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    lookupEnv_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free y hv4 res (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv4 res (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv4 res (termBelow_not_mem henv (by omega)), term_subst_of_not_free x hv4 res (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free res hv4 res (termBelow_not_mem hres (by omega))]
  exact andI (eqRefl _) (andI hne h)

/-! ### `LookupEnv` Inversion Lemmas -/

theorem lookupEnv_nil_inv_closed :
    Derives (.all 0 (.all 1 (.imp (LookupEnv nilL (.var 0) (.var 1)) (.eq (.var 1) (resVal .zero))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  have hQ : AllFreeBelow 800 (.eq (.var 1) (resVal .zero)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_resVal (termBelow_zero 800))
  refine horn_elim_head lookupEnvBody_valid (termBelow_pair3T (termBelow_zero 800) (termBelow_var (by omega)) (termBelow_var (by omega))) ?_
  rw [lookupEnv_eval_subst]; refine orE5_head ?_ ?_ ?_ ?_ ?_
  · exact exE1_high_head hv0 (by omega) (ctxFreeBelow_nil 800) hQ (pair_injR assumeHead)
  · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (botE (negE (cons_ne_zero _ _) (eqSymm (andEL (andEL (pair3_inj assumeHead))))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (botE (negE (cons_ne_zero _ _) (eqSymm (andEL (andEL (pair3_inj (andEL assumeHead)))))))
  · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (botE (negE (cons_ne_zero _ _) (eqSymm (andEL (andEL (pair3_inj assumeHead))))))
  · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (botE (negE (cons_ne_zero _ _) (eqSymm (andEL (andEL (pair3_inj (andEL assumeHead)))))))

theorem lookupEnv_nil_inv {Γ : List Form} {x res : Term} (hx : TermBelow 800 x) (hres : TermBelow 800 res)
    (h : Prov Γ (LookupEnv nilL x res)) : Prov Γ (.eq res (resVal .zero)) := by
  have hi := inst01 (Γ := Γ) lookupEnv_nil_inv_closed (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) hx hres
  simp only [Form.subst, tagT_subst,
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free x 907 res (termBelow_not_mem hx (by omega))] at hi
  exact impE hi h

theorem lookupEnv_bindVar_eq_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (LookupEnv (consL (bindVar (.var 0)) (.var 1)) (.var 0) (.var 2)) (.eq (.var 2) resBound))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  have hQ : AllFreeBelow 800 (.eq (.var 2) resBound) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_resBound 800)
  refine horn_elim_head lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))) ?_
  rw [lookupEnv_eval_subst]; refine orE5_head ?_ ?_ ?_ ?_ ?_
  · exact exE1_high_head hv0 (by omega) (ctxFreeBelow_nil 800) hQ (botE (negE (cons_ne_zero _ _) (andEL (andEL (pair3_inj assumeHead)))))
  · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (pair_injR assumeHead)
  · refine exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ ?_
    exact botE (negE (andEL (andER assumeHead))
      (eqTrans (eqSymm (tag_inj (cons_injL (andEL (andEL (pair3_inj (andEL assumeHead)))))))
        (andER (andEL (pair3_inj (andEL assumeHead))))))
  · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj assumeHead)))))
  · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj (andEL assumeHead))))))

theorem lookupEnv_bindVar_eq_inv {Γ : List Form} {x env res : Term}
    (hx : TermBelow 800 x) (henv : TermBelow 800 env) (hres : TermBelow 800 res)
    (h : Prov Γ (LookupEnv (consL (bindVar x) env) x res)) : Prov Γ (.eq res resBound) := by
  have hi := inst012 (Γ := Γ) lookupEnv_bindVar_eq_inv_closed (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) hx henv hres
  simp only [Form.subst, tagT_subst, consT_subst,
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)), lookupEnv_subst (z := 2) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)), lookupEnv_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 res (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free env 908 res (termBelow_not_mem henv (by omega))] at hi
  exact impE hi h

theorem lookupEnv_bindVar_ne_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.neg (.eq (.var 0) (.var 2)))
      (.imp (LookupEnv (consL (bindVar (.var 0)) (.var 1)) (.var 2) (.var 3)) (LookupEnv (.var 1) (.var 2) (.var 3)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have hΓ4 : CtxFreeBelow 4 [Form.neg (.eq (.var 0) (.var 2))] :=
    ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))) (ctxFreeBelow_nil 4)
  have hΓ800 := ctxFreeBelow_mono (N := 800) (by omega) hΓ4
  have hQ4 : AllFreeBelow 4 (LookupEnv (.var 1) (.var 2) (.var 3)) :=
    allFreeBelow_horn lookupEnvBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
  have hQ800 := allFreeBelow_mono (N := 800) (by omega) hQ4
  have hEv4 : AllFreeBelow 4 ((lookupEnvBody.eval (hornDerivable lookupEnvBody)).subst hornV (pair3T (consL (bindVar (.var 0)) (.var 1)) (.var 2) (.var 3))) :=
    allFreeBelow_horn_eval lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega)))
  refine horn_elim_head lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))) ?_
  rw [lookupEnv_eval_subst] at hEv4 ⊢; refine orE5_head ?_ ?_ ?_ ?_ ?_
  · exact exE1_high_head hv0 (by omega) hΓ800 hQ800 (botE (negE (cons_ne_zero _ _) (andEL (andEL (pair3_inj assumeHead)))))
  · refine exE2_high_head hv0 hv1 (by omega) (by omega) hΓ800 hQ800 ?_
    exact botE (negE (weakHead assumeHead)
      (eqTrans (tag_inj (cons_injL (andEL (andEL (pair3_inj assumeHead))))) (eqSymm (andER (andEL (pair3_inj assumeHead))))))
  · refine exE4_low_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _)))
      hΓ4 hQ4 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv4))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
      lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega,
      show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega]
    exact lookupEnv_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm (cons_injR (andEL (andEL (pair3_inj (andEL assumeHead))))))
      (eqSymm (andER (andEL (pair3_inj (andEL assumeHead)))))
      (eqSymm (andER (pair3_inj (andEL assumeHead)))) (andER (andER assumeHead))
  · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ800 hQ800
      (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj assumeHead)))))
  · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800
      (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj (andEL assumeHead))))))

theorem lookupEnv_bindVar_ne_inv {Γ : List Form} {y env x res : Term}
    (hy : TermBelow 800 y) (henv : TermBelow 800 env) (hx : TermBelow 800 x) (hres : TermBelow 800 res)
    (hne : Prov Γ (.neg (.eq y x))) (h : Prov Γ (LookupEnv (consL (bindVar y) env) x res)) :
    Prov Γ (LookupEnv env x res) := by
  have hi := inst0123 (Γ := Γ) lookupEnv_bindVar_ne_inv_closed
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _)))
    hy henv hx hres
  simp only [Form.subst, tagT_subst, consT_subst,
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
    lookupEnv_subst (z := 2) (Or.inl (by omega)), lookupEnv_subst (z := 3) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)),
    lookupEnv_subst (z := 908) (Or.inr (by omega)), lookupEnv_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free y 907 env (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 908 x (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 909 res (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free env 908 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 res (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x 909 res (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE hi hne) h

theorem lookupEnv_bindVal_eq_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (LookupEnv (consL (bindVal (.var 0) (.var 1)) (.var 2)) (.var 0) (.var 3)) (.eq (.var 3) (resVal (.var 1)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  have hQ : AllFreeBelow 800 (.eq (.var 3) (resVal (.var 1))) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega)))
  refine horn_elim_head lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))) ?_
  rw [lookupEnv_eval_subst]; refine orE5_head ?_ ?_ ?_ ?_ ?_
  · exact exE1_high_head hv0 (by omega) (ctxFreeBelow_nil 800) hQ (botE (negE (cons_ne_zero _ _) (andEL (andEL (pair3_inj assumeHead)))))
  · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj assumeHead)))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ
      (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj (andEL assumeHead))))))
  · refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ ?_
    exact eqTrans (pair_injR assumeHead) (tag_congr 1 (eqSymm (pair_injR (tag_inj (cons_injL (andEL (andEL (pair3_inj assumeHead))))))))
  · refine exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ ?_
    exact botE (negE (andEL (andER assumeHead))
      (eqTrans (eqSymm (pair_injL (tag_inj (cons_injL (andEL (andEL (pair3_inj (andEL assumeHead))))))))
        (andER (andEL (pair3_inj (andEL assumeHead))))))

theorem lookupEnv_bindVal_eq_inv {Γ : List Form} {x v env res : Term}
    (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env) (hres : TermBelow 800 res)
    (h : Prov Γ (LookupEnv (consL (bindVal x v) env) x res)) : Prov Γ (.eq res (resVal v)) := by
  have hi := inst0123 (Γ := Γ) lookupEnv_bindVal_eq_inv_closed (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) hx hv henv hres
  simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
    lookupEnv_subst (z := 2) (Or.inl (by omega)), lookupEnv_subst (z := 3) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)),
    lookupEnv_subst (z := 908) (Or.inr (by omega)), lookupEnv_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 v (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 res (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free v 908 env (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 909 res (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env 909 res (termBelow_not_mem henv (by omega))] at hi
  exact impE hi h

theorem lookupEnv_bindVal_ne_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (.neg (.eq (.var 0) (.var 3)))
      (.imp (LookupEnv (consL (bindVal (.var 0) (.var 1)) (.var 2)) (.var 3) (.var 4)) (LookupEnv (.var 2) (.var 3) (.var 4))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have hΓ5 : CtxFreeBelow 5 [Form.neg (.eq (.var 0) (.var 3))] :=
    ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))) (ctxFreeBelow_nil 5)
  have hΓ800 := ctxFreeBelow_mono (N := 800) (by omega) hΓ5
  have hQ5 : AllFreeBelow 5 (LookupEnv (.var 2) (.var 3) (.var 4)) :=
    allFreeBelow_horn lookupEnvBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
  have hQ800 := allFreeBelow_mono (N := 800) (by omega) hQ5
  have hEv5 : AllFreeBelow 5 ((lookupEnvBody.eval (hornDerivable lookupEnvBody)).subst hornV (pair3T (consL (bindVal (.var 0) (.var 1)) (.var 2)) (.var 3) (.var 4))) :=
    allFreeBelow_horn_eval lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega)))
  refine horn_elim_head lookupEnvBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))) ?_
  rw [lookupEnv_eval_subst] at hEv5 ⊢; refine orE5_head ?_ ?_ ?_ ?_ ?_
  · exact exE1_high_head hv0 (by omega) hΓ800 hQ800 (botE (negE (cons_ne_zero _ _) (andEL (andEL (pair3_inj assumeHead)))))
  · exact exE2_high_head hv0 hv1 (by omega) (by omega) hΓ800 hQ800 (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj assumeHead)))))
  · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ800 hQ800
      (tag_contra (by omega) (cons_injL (andEL (andEL (pair3_inj (andEL assumeHead))))))
  · refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ800 hQ800 ?_
    exact botE (negE (weakHead assumeHead)
      (eqTrans (pair_injL (tag_inj (cons_injL (andEL (andEL (pair3_inj assumeHead)))))) (eqSymm (andER (andEL (pair3_inj assumeHead))))))
  · refine exE5_low_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (lookupEnv_boundIn _ _ _)))
      hΓ5 hQ5 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv5)))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
      lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)),
      lookupEnv_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
      show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega,
      show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv4 by omega,
      show (4 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv1 by omega, show (4 : Nat) ≠ hv2 by omega, show (4 : Nat) ≠ hv3 by omega, show (4 : Nat) ≠ hv4 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
      show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
      show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega]
    exact lookupEnv_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm (cons_injR (andEL (andEL (pair3_inj (andEL assumeHead))))))
      (eqSymm (andER (andEL (pair3_inj (andEL assumeHead)))))
      (eqSymm (andER (pair3_inj (andEL assumeHead)))) (andER (andER assumeHead))

theorem lookupEnv_bindVal_ne_inv {Γ : List Form} {y v env x res : Term}
    (hy : TermBelow 800 y) (hv : TermBelow 800 v) (henv : TermBelow 800 env) (hx : TermBelow 800 x) (hres : TermBelow 800 res)
    (hne : Prov Γ (.neg (.eq y x))) (h : Prov Γ (LookupEnv (consL (bindVal y v) env) x res)) :
    Prov Γ (LookupEnv env x res) := by
  have hi := inst01234 (Γ := Γ) lookupEnv_bindVal_ne_inv_closed
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _)))
    hy hv henv hx hres
  simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
    lookupEnv_subst (z := 2) (Or.inl (by omega)), lookupEnv_subst (z := 3) (Or.inl (by omega)), lookupEnv_subst (z := 4) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)),
    lookupEnv_subst (z := 908) (Or.inr (by omega)), lookupEnv_subst (z := 909) (Or.inr (by omega)), lookupEnv_subst (z := 910) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free y 907 v (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 908 env (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 909 x (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 910 res (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free v 908 env (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 909 x (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 910 res (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env 909 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 910 res (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x 910 res (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE hi hne) h

/-- `LookupEnv` is functional (`LookupEnv env x r1 → LookupEnv env x r2 → r1 = r2`). -/
theorem lookupEnv_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (LookupEnv (.var 0) (.var 1) (.var 2)) (.imp (LookupEnv (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
  let Q : Form := .all 705 (.imp (LookupEnv (.var 0) (.var 1) (.var 705)) (.eq (.var 2) (.var 705)))
  have hBQ : AllBoundIn 703 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h
    · omega
    · have := lookupEnv_boundIn (.var 0) (.var 1) (.var 705) 795 h; omega
    · exact h
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with h1 | (rfl | rfl)
    · have h1' := (pair3T_vars (.var 0) (.var 1) (.var 705) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h1'
      rcases h1' with rfl | rfl | rfl
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ3AtEq : ∀ e x r, TermBelow 700 e → TermBelow 700 x → TermBelow 700 r →
      Q3At Q e x r = .all 705 (.imp (LookupEnv e x (.var 705)) (.eq r (.var 705))) := fun e x r he hx hr => by
    simp only [Q3At, Q, Form.subst,
      lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)), lookupEnv_subst (z := 2) (Or.inl (by omega)),
      lookupEnv_subst (z := 700) (Or.inl (by omega)), lookupEnv_subst (z := 701) (Or.inl (by omega)), lookupEnv_subst (z := 702) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 2 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      term_subst_of_not_free e 701 x (termBelow_not_mem he (by omega)),
      term_subst_of_not_free e 702 r (termBelow_not_mem he (by omega)),
      term_subst_of_not_free x 702 r (termBelow_not_mem hx (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.imp (LookupEnv (.var 0) (.var 1) (.var 2)) Q)))) := by
    refine horn_ind3_closed lookupEnvBody_valid Q hBQ hQ795 hQ3 ?_
    have hEv2 := allFreeBelow_horn_ind_eval lookupEnvBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb
          · have := p3_freeBelow1 hQ3 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((lookupEnvBody.eval (fun u => .and (hornDerivable lookupEnvBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (pair3T nilL (.var hv0) (resVal .zero))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv0) resBound))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2) (.var hv3)))
              (.and (.neg (.eq (.var hv0) (.var hv2))) (.and (LookupEnv (.var hv1) (.var hv2) (.var hv3))
                (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv1) (.var hv2) (.var hv3))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv0) (resVal (.var hv1)))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3) (.var hv4)))
              (.and (.neg (.eq (.var hv0) (.var hv3))) (.and (LookupEnv (.var hv2) (.var hv3) (.var hv4))
                (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv2) (.var hv3) (.var hv4)))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold lookupEnvBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        horn_subst lookupEnvBody_valid (x := hornV) (Or.inl (by omega)), LookupEnv,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_ ?_ ?_
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (termBelow_zero 700) (termBelow_var (by omega)) (termBelow_resVal (termBelow_zero 700)) assumeHead ?_
      rw [hQ3AtEq _ _ _ (termBelow_zero 700) (termBelow_var (by omega)) (termBelow_resVal (termBelow_zero 700))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_)
      exact eqSymm (lookupEnv_nil_inv (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
        (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_resBound 700) assumeHead ?_
      rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_resBound 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      exact eqSymm (lookupEnv_bindVar_eq_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
        lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt3_use hBQ hQ795 hQ3 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ3AtEq _ _ _ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
        (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      exact impE (allE_self 705 _ (weakHead hIH))
        (lookupEnv_bindVar_ne_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705)
          (andEL (andER (weakHead assumeHead))) assumeHead)
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
        (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega))) assumeHead ?_
      rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact eqSymm (lookupEnv_bindVal_eq_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
    · refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
        lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)),
        lookupEnv_subst (z := hv4) (Or.inl (by omega)),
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
      have hIH := pAt3_use hBQ hQ795 hQ3 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ3AtEq _ _ _ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15)
        (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      exact impE (allE_self 705 _ (weakHead hIH))
        (lookupEnv_bindVal_ne_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 705)
          (andEL (andER (weakHead assumeHead))) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have h0 := allE (Γ := [LookupEnv (.var 0) (.var 1) (.var 3), LookupEnv (.var 0) (.var 1) (.var 2)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have hQ := impE h2 (weakHead assumeHead)
  have h3 := allE 705 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (termBelow_var (by omega))) hQ
  simp only [Form.subst, lookupEnv_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega, show (2 : Nat) ≠ 705 by omega] at h3
  exact impE h3 assumeHead

theorem lookupEnv_unique {Γ : List Form} {env x r1 r2 : Term}
    (henv : TermBelow 800 env) (hx : TermBelow 800 x) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (h1 : Prov Γ (LookupEnv env x r1)) (h2 : Prov Γ (LookupEnv env x r2)) : Prov Γ (.eq r1 r2) := by
  have hi := inst0123 (Γ := Γ) lookupEnv_unique_closed
    (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) henv hx hr1 hr2
  simp only [Form.subst,
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
    lookupEnv_subst (z := 2) (Or.inl (by omega)), lookupEnv_subst (z := 3) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)),
    lookupEnv_subst (z := 908) (Or.inr (by omega)), lookupEnv_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 908 r1 (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 r2 (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x 908 r1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 r2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free r1 909 r2 (termBelow_not_mem hr1 (by omega))] at hi
  exact impE (impE hi h1) h2

/-- If `LookupEnv env x resBound`, then `x < env`. -/
theorem lookupEnv_bound_lt_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (LookupEnv (.var 0) (.var 1) (.var 2)) (.imp (.eq (.var 2) resBound) (.lt (.var 1) (.var 0))))))) := by
  let Q : Form := .imp (.eq (.var 2) resBound) (.lt (.var 1) (.var 0))
  have hBQ : AllBoundIn 703 906 Q := allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)
  have hQ795 : 795 ∉ boundVars Q := by simp [Q, boundVars]
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_imp (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_resBound 3))
    (allFreeBelow_lt (termBelow_var (by omega)) (termBelow_var (by omega)))
  have hQ3AtEq : ∀ e x r, TermBelow 700 e → TermBelow 700 x → TermBelow 700 r →
      Q3At Q e x r = .imp (.eq r resBound) (.lt x e) := fun e x r he hx hr => by
    simp only [Q3At, Q, Form.subst, tagT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 2 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      term_subst_of_not_free e 701 x (termBelow_not_mem he (by omega)),
      term_subst_of_not_free e 702 r (termBelow_not_mem he (by omega)),
      term_subst_of_not_free x 702 r (termBelow_not_mem hx (by omega))]
  refine horn_ind3_closed lookupEnvBody_valid Q hBQ hQ795 hQ3 ?_
  have hEv2 := allFreeBelow_horn_ind_eval lookupEnvBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
      (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb
        · have := p3_freeBelow1 hQ3 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  have hEvEq : ((lookupEnvBody.eval (fun u => .and (hornDerivable lookupEnvBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.eq (.var 1) (pair3T nilL (.var hv0) (resVal .zero))))
      (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv0) resBound))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2) (.var hv3)))
            (.and (.neg (.eq (.var hv0) (.var hv2))) (.and (LookupEnv (.var hv1) (.var hv2) (.var hv3))
              (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv1) (.var hv2) (.var hv3))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv0) (resVal (.var hv1)))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3) (.var hv4)))
            (.and (.neg (.eq (.var hv0) (.var hv3))) (.and (LookupEnv (.var hv2) (.var hv3) (.var hv4))
              (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv2) (.var hv3) (.var hv4)))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold lookupEnvBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
      form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
      form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      horn_subst lookupEnvBody_valid (x := hornV) (Or.inl (by omega)), LookupEnv,
      hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
      show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
  rw [hEvEq] at hEv2 ⊢
  refine orE5_head ?_ ?_ ?_ ?_ ?_
  · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (termBelow_zero 700) (termBelow_var (by omega)) (termBelow_resVal (termBelow_zero 700)) assumeHead ?_
    rw [hQ3AtEq _ _ _ (termBelow_zero 700) (termBelow_var (by omega)) (termBelow_resVal (termBelow_zero 700))]
    exact impI (tag_contra (by omega) assumeHead)
  · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_resBound 700) assumeHead ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_resBound 700)]
    exact impI (ltTransCtx (tag_arg_lt 0 (.var 10)) (cons_head_lt _ _))
  · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx14 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
      lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
      hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
    have hIH := pAt3_use hBQ hQ795 hQ3 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
    rw [hQ3AtEq _ _ _ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))]
    exact impI (ltTransCtx (impE (weakHead hIH) assumeHead) (cons_tail_lt _ _))
  · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega))) assumeHead ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega)))]
    exact impI (tag_contra (by omega) assumeHead)
  · refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx15 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
      lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)),
      lookupEnv_subst (z := hv4) (Or.inl (by omega)),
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
    have hIH := pAt3_use hBQ hQ795 hQ3 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
    rw [hQ3AtEq _ _ _ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15)
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))]
    exact impI (ltTransCtx (impE (weakHead hIH) assumeHead) (cons_tail_lt _ _))

theorem lookupEnv_bound_lt {Γ : List Form} {env x : Term} (henv : TermBelow 800 env) (hx : TermBelow 800 x)
    (h : Prov Γ (LookupEnv env x resBound)) : Prov Γ (.lt x env) := by
  have hi := inst012 (Γ := Γ) lookupEnv_bound_lt_closed
    (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _))) henv hx (termBelow_resBound 800)
  simp only [Form.subst, tagT_subst,
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)), lookupEnv_subst (z := 2) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)), lookupEnv_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free env 907 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 908 resBound (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x 908 resBound (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE hi h) (eqRefl _)

/-- Every `LookupEnv env x res` result is either `resBound` or `resVal n`. -/
theorem lookupEnv_res_cases_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (LookupEnv (.var 0) (.var 1) (.var 2))
      (.or (.eq (.var 2) resBound) (.ex fb0 (.eq (.var 2) (resVal (.var fb0))))))))) := by
  let Q : Form := .or (.eq (.var 2) resBound) (.ex fb0 (.eq (.var 2) (resVal (.var fb0))))
  have hBQ : AllBoundIn 703 906 Q := allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := by simp [Q, Form.or, Form.ex, boundVars]
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_or (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_resBound 3))
    (allFreeBelow_ex fun w hw => by simp only [Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hw; rcases hw with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl)
  have hQ3AtEq : ∀ e x r, TermBelow 700 e → TermBelow 700 x → TermBelow 700 r →
      Q3At Q e x r = .or (.eq r resBound) (.ex fb0 (.eq r (resVal (.var fb0)))) := fun e x r he hx hr => by
    simp only [Q3At, Q, form_subst_or, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega),
      form_subst_ex_ne (show fb0 ≠ 2 by omega), form_subst_ex_ne (show fb0 ≠ 700 by omega),
      form_subst_ex_ne (show fb0 ≠ 701 by omega), form_subst_ex_ne (show fb0 ≠ 702 by omega),
      Form.subst, tagT_subst, Term.subst, ↓reduceIte,
      show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega,
      show fb0 ≠ 700 by omega, show fb0 ≠ 701 by omega, show fb0 ≠ 702 by omega]
  refine horn_ind3_closed lookupEnvBody_valid Q hBQ hQ795 hQ3 ?_
  have hEv2 := allFreeBelow_horn_ind_eval lookupEnvBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
      (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb
        · have := p3_freeBelow1 hQ3 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  have hEvEq : ((lookupEnvBody.eval (fun u => .and (hornDerivable lookupEnvBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.eq (.var 1) (pair3T nilL (.var hv0) (resVal .zero))))
      (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv0) resBound))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2) (.var hv3)))
            (.and (.neg (.eq (.var hv0) (.var hv2))) (.and (LookupEnv (.var hv1) (.var hv2) (.var hv3))
              (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv1) (.var hv2) (.var hv3))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv0) (resVal (.var hv1)))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair3T (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3) (.var hv4)))
            (.and (.neg (.eq (.var hv0) (.var hv3))) (.and (LookupEnv (.var hv2) (.var hv3) (.var hv4))
              (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv2) (.var hv3) (.var hv4)))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold lookupEnvBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
      form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
      form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      horn_subst lookupEnvBody_valid (x := hornV) (Or.inl (by omega)), LookupEnv,
      hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
      show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
  rw [hEvEq] at hEv2 ⊢
  refine orE5_head ?_ ?_ ?_ ?_ ?_
  · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (termBelow_zero 700) (termBelow_var (by omega)) (termBelow_resVal (termBelow_zero 700)) assumeHead ?_
    rw [hQ3AtEq _ _ _ (termBelow_zero 700) (termBelow_var (by omega)) (termBelow_resVal (termBelow_zero 700))]
    refine orIR (exI_b fb0 .zero _ (allBoundIn_eq _ _ _ _) (termBelow_zero 800) ?_)
    simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte]; exact eqRefl _
  · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_resBound 700) assumeHead ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_resBound 700)]
    exact orIL (eqRefl _)
  · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx14 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
      lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
      hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
    have hIH := pAt3_use hBQ hQ795 hQ3 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
    rw [hQ3AtEq _ _ _ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))]
    exact hIH
  · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega))) assumeHead ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega)))]
    refine orIR (exI_b fb0 (.var 11) _ (allBoundIn_eq _ _ _ _) (termBelow_var (by omega)) ?_)
    simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb0 by omega]; exact eqRefl _
  · refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx15 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
      lookupEnv_subst (z := hv2) (Or.inl (by omega)), lookupEnv_subst (z := hv3) (Or.inl (by omega)),
      lookupEnv_subst (z := hv4) (Or.inl (by omega)),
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
    have hIH := pAt3_use hBQ hQ795 hQ3 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
    rw [hQ3AtEq _ _ _ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15)
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))]
    exact hIH

theorem lookupEnv_res_cases {Γ : List Form} {env x res : Term}
    (henv : TermBelow 800 env) (hx : TermBelow 800 x) (hres : TermBelow 800 res)
    (h : Prov Γ (LookupEnv env x res)) :
    Prov Γ (.or (.eq res resBound) (.ex fb0 (.eq res (resVal (.var fb0))))) := by
  have hi := inst012 (Γ := Γ) lookupEnv_res_cases_closed
    (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))))
    henv hx hres
  simp only [Form.subst, form_subst_or, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega),
    form_subst_ex_ne (show fb0 ≠ 2 by omega), form_subst_ex_ne (show fb0 ≠ 906 by omega),
    form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb0 ≠ 908 by omega),
    tagT_subst, lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
    lookupEnv_subst (z := 2) (Or.inl (by omega)), lookupEnv_subst (z := 906) (Or.inr (by omega)),
    lookupEnv_subst (z := 907) (Or.inr (by omega)), lookupEnv_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega,
    show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega, show fb0 ≠ 908 by omega,
    term_subst_of_not_free env 907 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 908 res (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free x 908 res (termBelow_not_mem hx (by omega))] at hi
  exact impE hi h

/-! ### `EnvBound env s` -/

def envBoundBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pairT nilL (.var hv0)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2))))
        (.req (pairT (.var hv1) (.var hv2)))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pairT (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3))))
        (.and (.pure (.le (.var hv1) (.var hv3))) (.req (pairT (.var hv2) (.var hv3))))))))))

theorem envBoundBody_valid : envBoundBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair valid_term_zero (valid_term_var (Or.inr (by simp))))⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl))
        (valid_term_pair (valid_term_cons (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
       valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl))
        (valid_term_pair (valid_term_cons (valid_term_tag 1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_le (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩

def EnvBound (env s : Term) : Form := hornDerivable envBoundBody (pairT env s)

theorem envBound_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (env s u : Term) :
    (EnvBound env s).subst z u = EnvBound (env.subst z u) (s.subst z u) := by
  simp only [EnvBound, horn_subst envBoundBody_valid hz, Code.pairT_subst]
theorem envBound_boundIn (env s : Term) : AllBoundIn 800 906 (EnvBound env s) := hornDerivable_boundIn envBoundBody_valid _
theorem envBound_congr {Γ : List Form} {e1 s1 e2 s2 : Term}
    (he1 : TermBelow 800 e1) (hs1 : TermBelow 800 s1) (he2 : TermBelow 800 e2) (hs2 : TermBelow 800 s2)
    (h1 : Prov Γ (.eq e1 e2)) (h2 : Prov Γ (.eq s1 s2)) (h : Prov Γ (EnvBound e1 s1)) : Prov Γ (EnvBound e2 s2) :=
  hornDerivable_congr envBoundBody_valid (termBelow_pairT he1 hs1) (termBelow_pairT he2 hs2) (pair_congr h1 h2) h

theorem envBound_eval_subst (u : Term) :
    (envBoundBody.eval (hornDerivable envBoundBody)).subst hornV u =
    .or (.ex hv0 (.eq u (pairT nilL (.var hv0))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2))) (EnvBound (.var hv1) (.var hv2))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pairT (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3)))
          (.and (.le (.var hv1) (.var hv3)) (EnvBound (.var hv2) (.var hv3))))))))) := by
  conv => lhs; arg 1; arg 2; unfold envBoundBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, Form.le, tagT_subst, Code.pairT_subst, consT_subst,
    horn_subst envBoundBody_valid (x := hornV) (Or.inl (by omega)), EnvBound, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]

theorem envBound_nil {Γ : List Form} {s : Term} (hs : TermBelow 800 s) : Prov Γ (EnvBound nilL s) := by
  refine horn_intro envBoundBody_valid (termBelow_pairT (termBelow_zero 800) hs) ?_
  rw [envBound_eval_subst]; refine orIL (exI_b hv0 s _ (allBoundIn_eq _ _ _ _) hs ?_)
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free s hv0 s (termBelow_not_mem hs (by omega))]
  exact eqRefl _

theorem envBound_bindVar {Γ : List Form} {y env s : Term}
    (hy : TermBelow 800 y) (henv : TermBelow 800 env) (hs : TermBelow 800 s)
    (h : Prov Γ (EnvBound env s)) : Prov Γ (EnvBound (consL (bindVar y) env) s) := by
  refine horn_intro envBoundBody_valid (termBelow_pairT (termBelow_consL (termBelow_bindVar hy) henv) hs) ?_
  rw [envBound_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 y _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (envBound_boundIn _ _)))) hy ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, envBound_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free y hv0 y (termBelow_not_mem hy (by omega)), term_subst_of_not_free env hv0 y (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free s hv0 y (termBelow_not_mem hs (by omega))]
  refine exI_b hv1 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (envBound_boundIn _ _))) henv ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), tagT_subst, Code.pairT_subst, consT_subst,
    envBound_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free y hv1 env (termBelow_not_mem hy (by omega)), term_subst_of_not_free env hv1 env (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free s hv1 env (termBelow_not_mem hs (by omega))]
  refine exI_b hv2 s _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (envBound_boundIn _ _)) hs ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    envBound_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free y hv2 s (termBelow_not_mem hy (by omega)), term_subst_of_not_free env hv2 s (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free s hv2 s (termBelow_not_mem hs (by omega))]
  exact andI (eqRefl _) h

theorem envBound_bindVal {Γ : List Form} {y v env s : Term}
    (hy : TermBelow 800 y) (hv : TermBelow 800 v) (henv : TermBelow 800 env) (hs : TermBelow 800 s)
    (hle : Prov Γ (.le v s)) (h : Prov Γ (EnvBound env s)) : Prov Γ (EnvBound (consL (bindVal y v) env) s) := by
  refine horn_intro envBoundBody_valid (termBelow_pairT (termBelow_consL (termBelow_bindVal hy hv) henv) hs) ?_
  rw [envBound_eval_subst]; refine orIR (orIR ?_)
  refine exI_b hv0 y _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (envBound_boundIn _ _)))))) hy ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), Form.le, tagT_subst, Code.pairT_subst, consT_subst,
    envBound_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free y hv0 y (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv0 y (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv0 y (termBelow_not_mem henv (by omega)), term_subst_of_not_free s hv0 y (termBelow_not_mem hs (by omega))]
  refine exI_b hv1 v _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (envBound_boundIn _ _))))) hv ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    tagT_subst, Code.pairT_subst, consT_subst, envBound_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free y hv1 v (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv1 v (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv1 v (termBelow_not_mem henv (by omega)), term_subst_of_not_free s hv1 v (termBelow_not_mem hs (by omega))]
  refine exI_b hv2 env _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (envBound_boundIn _ _)))) henv ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega), tagT_subst, Code.pairT_subst, consT_subst,
    envBound_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free y hv2 env (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv2 env (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv2 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free s hv2 env (termBelow_not_mem hs (by omega))]
  refine exI_b hv3 s _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (envBound_boundIn _ _))) hs ?_
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    envBound_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free y hv3 s (termBelow_not_mem hy (by omega)), term_subst_of_not_free v hv3 s (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free env hv3 s (termBelow_not_mem henv (by omega)), term_subst_of_not_free s hv3 s (termBelow_not_mem hs (by omega))]
  exact andI (eqRefl _) (andI hle h)

theorem envBound_mono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (EnvBound (.var 0) (.var 1)) (.imp (.le (.var 1) (.var 2)) (EnvBound (.var 0) (.var 2))))))) := by
  let Q : Form := .all 705 (.imp (.le (.var 1) (.var 705)) (EnvBound (.var 0) (.var 705)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.le, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h; omega; exact h; have := envBound_boundIn (.var 0) (.var 705) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with (rfl | rfl) | h1
    · exact Or.inr (by omega)
    · exact Or.inl rfl
    · have h1' := (pairT_vars (.var 0) (.var 705) z).mp (hornDerivable_freeVars envBoundBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h1'
      rcases h1' with rfl | rfl
      · exact Or.inr (by omega)
      · exact Or.inl rfl
  have hQ2AtEq : ∀ e s, TermBelow 700 e → TermBelow 700 s →
      Q2At Q e s = .all 705 (.imp (.le s (.var 705)) (EnvBound e (.var 705))) := fun e s he hs => by
    simp only [Q2At, Q, Form.subst, Form.le,
      envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)),
      envBound_subst (z := 700) (Or.inl (by omega)), envBound_subst (z := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free e 701 s (termBelow_not_mem he (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.imp (EnvBound (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed envBoundBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval envBoundBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((envBoundBody.eval (fun u => .and (hornDerivable envBoundBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (pairT nilL (.var hv0))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2)))
              (.and (EnvBound (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3)))
              (.and (.le (.var hv1) (.var hv3)) (.and (EnvBound (.var hv2) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv2) (.var hv3))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold envBoundBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        Form.subst, Form.le, tagT_subst, Code.pairT_subst, consT_subst,
        horn_subst envBoundBody_valid (x := hornV) (Or.inl (by omega)), EnvBound,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    rw [hEvEq] at hEv2 ⊢
    refine orE3_head ?_ ?_ ?_
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (termBelow_zero 700) (termBelow_var (by omega)) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_zero 700) (termBelow_var (by omega))]
      exact allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (envBound_nil (termBelow_var (by omega))))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        envBound_subst (z := hv0) (Or.inl (by omega)), envBound_subst (z := hv1) (Or.inl (by omega)), envBound_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
        (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact envBound_bindVar (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (impE (allE_self 705 _ (weakHead hIH)) assumeHead)
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _)
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right hEv2)) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, Form.le, tagT_subst, Code.pairT_subst, consT_subst,
        envBound_subst (z := hv0) (Or.inl (by omega)), envBound_subst (z := hv1) (Or.inl (by omega)),
        envBound_subst (z := hv2) (Or.inl (by omega)), envBound_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
        (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      exact envBound_bindVal (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (leTransCtx (andEL (andER (weakHead assumeHead))) assumeHead)
        (impE (allE_self 705 _ (weakHead hIH)) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [.le (.var 1) (.var 2), EnvBound (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_lt _ _ _ _) (envBound_boundIn _ _)) (termBelow_var (by omega))) hQ
  simp only [Form.subst, Form.le, envBound_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  exact impE h2 assumeHead

theorem envBound_mono {Γ : List Form} {env s1 s2 : Term}
    (henv : TermBelow 800 env) (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2)
    (h : Prov Γ (EnvBound env s1)) (hle : Prov Γ (.le s1 s2)) : Prov Γ (EnvBound env s2) := by
  have hi := inst012 (Γ := Γ) envBound_mono_closed
    (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (envBound_boundIn _ _))) henv hs1 hs2
  simp only [Form.subst, Form.le,
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)), envBound_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free env 907 s1 (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 908 s2 (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free s1 908 s2 (termBelow_not_mem hs1 (by omega))] at hi
  exact impE (impE hi h) hle

/-- Every well-formed environment (`EnvBound env s`) has a `LookupEnv` result for every variable `x`. -/
theorem lookupEnv_total_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (EnvBound (.var 0) (.var 1)) (.ex fb0 (LookupEnv (.var 0) (.var 2) (.var fb0))))))) := by
  let Q : Form := .all 705 (.ex fb0 (LookupEnv (.var 0) (.var 705) (.var fb0)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.ex, boundVars, List.mem_cons] at hm
    rcases hm with h | h | h; omega; omega; have := lookupEnv_boundIn (.var 0) (.var 705) (.var fb0) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    have h1' := (pair3T_vars (.var 0) (.var 705) (.var fb0) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z hz.1)
    simp only [Term.vars, List.mem_singleton] at h1'
    rcases h1' with rfl | rfl | rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
    · exact absurd rfl hz.2
  have hQ2AtEq : ∀ e s, TermBelow 700 e → TermBelow 700 s →
      Q2At Q e s = .all 705 (.ex fb0 (LookupEnv e (.var 705) (.var fb0))) := fun e s he hs => by
    simp only [Q2At, Q, Form.subst, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega),
      form_subst_ex_ne (show fb0 ≠ 700 by omega), form_subst_ex_ne (show fb0 ≠ 701 by omega),
      lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
      lookupEnv_subst (z := 700) (Or.inl (by omega)), lookupEnv_subst (z := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 700 by omega, show fb0 ≠ 701 by omega,
      show (700 : Nat) ≠ 1 by omega, term_subst_of_not_free e 701 s (termBelow_not_mem he (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.imp (EnvBound (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed envBoundBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval envBoundBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((envBoundBody.eval (fun u => .and (hornDerivable envBoundBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (pairT nilL (.var hv0))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2)))
              (.and (EnvBound (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3)))
              (.and (.le (.var hv1) (.var hv3)) (.and (EnvBound (.var hv2) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv2) (.var hv3))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold envBoundBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        Form.subst, Form.le, tagT_subst, Code.pairT_subst, consT_subst,
        horn_subst envBoundBody_valid (x := hornV) (Or.inl (by omega)), EnvBound,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    rw [hEvEq] at hEv2 ⊢
    refine orE3_head ?_ ?_ ?_
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (termBelow_zero 700) (termBelow_var (by omega)) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_zero 700) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (exI_b fb0 (resVal .zero) _ (lookupEnv_boundIn _ _ _) (termBelow_resVal (termBelow_zero 800)) ?_)
      simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb0 by omega]
      exact lookupEnv_nil (termBelow_var (by omega))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        envBound_subst (z := hv0) (Or.inl (by omega)), envBound_subst (z := hv1) (Or.inl (by omega)), envBound_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
        (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (orE (em (.eq (.var 10) (.var 705))) ?_ ?_)
      · refine exI_b fb0 resBound _ (lookupEnv_boundIn _ _ _) (termBelow_resBound 800) ?_
        simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), consT_subst, tagT_subst, Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega, show (705 : Nat) ≠ fb0 by omega]
        exact lookupEnv_congr (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_resBound 800)
          (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_resBound 800)
          (eqRefl _) assumeHead (eqRefl _) (lookupEnv_bindVar_eq (termBelow_var (by omega)) (termBelow_var (by omega)))
      · have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
          (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx13)
        refine exE1_low fb0 710 (allE_self 705 _ (weakHead hIH)) (by omega) ⟨by omega, by omega⟩ (lookupEnv_boundIn _ _ _) hCtx706
          (allFreeBelow_ex fun w hw => by
            have h1' := (pair3T_vars (consL (bindVar (.var 10)) (.var 11)) (.var 705) (.var fb0) w).mp (hornDerivable_freeVars lookupEnvBody_valid _ w hw)
            simp only [consT, pairT_vars, tagT_vars, Term.vars, List.mem_singleton] at h1'
            rcases h1' with (rfl | rfl) | rfl | rfl
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl rfl)
          (allFreeBelow_ex fun w hw => by
            have h1' := (pair3T_vars (.var 11) (.var 705) (.var fb0) w).mp (hornDerivable_freeVars lookupEnvBody_valid _ w hw)
            simp only [Term.vars, List.mem_singleton] at h1'
            rcases h1' with rfl | rfl | rfl
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl rfl) fun _ => ?_
        simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (11 : Nat) ≠ fb0 by omega, show (705 : Nat) ≠ fb0 by omega]
        refine exI_b fb0 (.var 710) _ (lookupEnv_boundIn _ _ _) (termBelow_var (by omega)) ?_
        simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), consT_subst, tagT_subst, Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega, show (705 : Nat) ≠ fb0 by omega]
        exact lookupEnv_bindVar_ne (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (weakHead assumeHead) assumeHead
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _)
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right hEv2)) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, Form.le, tagT_subst, Code.pairT_subst, consT_subst,
        envBound_subst (z := hv0) (Or.inl (by omega)), envBound_subst (z := hv1) (Or.inl (by omega)),
        envBound_subst (z := hv2) (Or.inl (by omega)), envBound_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
        (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (orE (em (.eq (.var 10) (.var 705))) ?_ ?_)
      · refine exI_b fb0 (resVal (.var 11)) _ (lookupEnv_boundIn _ _ _) (termBelow_resVal (termBelow_var (by omega))) ?_
        simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega, show (12 : Nat) ≠ fb0 by omega, show (705 : Nat) ≠ fb0 by omega]
        exact lookupEnv_congr (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega)))
          (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_resVal (termBelow_var (by omega)))
          (eqRefl _) assumeHead (eqRefl _) (lookupEnv_bindVal_eq (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
      · have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
          (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx14)
        refine exE1_low fb0 710 (allE_self 705 _ (weakHead hIH)) (by omega) ⟨by omega, by omega⟩ (lookupEnv_boundIn _ _ _) hCtx706
          (allFreeBelow_ex fun w hw => by
            have h1' := (pair3T_vars (consL (bindVal (.var 10) (.var 11)) (.var 12)) (.var 705) (.var fb0) w).mp (hornDerivable_freeVars lookupEnvBody_valid _ w hw)
            simp only [consT, pairT_vars, tagT_vars, Term.vars, List.mem_singleton] at h1'
            rcases h1' with ((rfl | rfl) | rfl) | rfl | rfl
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl rfl)
          (allFreeBelow_ex fun w hw => by
            have h1' := (pair3T_vars (.var 12) (.var 705) (.var fb0) w).mp (hornDerivable_freeVars lookupEnvBody_valid _ w hw)
            simp only [Term.vars, List.mem_singleton] at h1'
            rcases h1' with rfl | rfl | rfl
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl rfl) fun _ => ?_
        simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (12 : Nat) ≠ fb0 by omega, show (705 : Nat) ≠ fb0 by omega]
        refine exI_b fb0 (.var 710) _ (lookupEnv_boundIn _ _ _) (termBelow_var (by omega)) ?_
        simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega, show (12 : Nat) ≠ fb0 by omega, show (705 : Nat) ≠ fb0 by omega]
        exact lookupEnv_bindVal_ne (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (weakHead assumeHead) assumeHead
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  have h0 := allE (Γ := [EnvBound (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 assumeHead
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (termBelow_var (by omega))) hQ
  simp only [form_subst_ex_ne (show fb0 ≠ 705 by omega), lookupEnv_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show fb0 ≠ 705 by omega] at h2
  exact h2

theorem lookupEnv_total {Γ : List Form} {env s x : Term}
    (henv : TermBelow 800 env) (hs : TermBelow 800 s) (hx : TermBelow 800 x)
    (hb : Prov Γ (EnvBound env s)) : Prov Γ (.ex fb0 (LookupEnv env x (.var fb0))) := by
  have hi := inst012 (Γ := Γ) lookupEnv_total_closed
    (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (lookupEnv_boundIn _ _ _))) henv hs hx
  simp only [Form.subst, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega),
    form_subst_ex_ne (show fb0 ≠ 2 by omega), form_subst_ex_ne (show fb0 ≠ 906 by omega),
    form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb0 ≠ 908 by omega),
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)), envBound_subst (z := 908) (Or.inr (by omega)),
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)), lookupEnv_subst (z := 2) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)), lookupEnv_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega,
    show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega, show fb0 ≠ 908 by omega,
    term_subst_of_not_free env 907 s (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 908 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free s 908 x (termBelow_not_mem hs (by omega))] at hi
  exact impE hi hb

/-- Every `resVal v` returned by `LookupEnv` in an `EnvBound env s` environment satisfies `v ≤ s`. -/
theorem envBound_lookup_le_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (EnvBound (.var 0) (.var 1))
      (.imp (LookupEnv (.var 0) (.var 2) (resVal (.var 3))) (.le (.var 3) (.var 1)))))))) := by
  let Q : Form := .all 705 (.all 706 (.imp (LookupEnv (.var 0) (.var 705) (resVal (.var 706))) (.le (.var 706) (.var 1))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (allBoundIn_lt _ _ _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.le, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h | h; omega; omega; have := lookupEnv_boundIn (.var 0) (.var 705) (resVal (.var 706)) 795 h; omega; exact h
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz.1 with h1 | (rfl | rfl)
    · have h1' := (pair3T_vars (.var 0) (.var 705) (resVal (.var 706)) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h1)
      simp only [tagT_vars, Term.vars, List.mem_singleton] at h1'
      rcases h1' with rfl | rfl | rfl
      · exact Or.inr (by omega)
      · exact Or.inl rfl
      · exact absurd rfl hz.2
    · exact absurd rfl hz.2
    · exact Or.inr (by omega)
  have hQ2AtEq : ∀ e s, TermBelow 700 e → TermBelow 700 s →
      Q2At Q e s = .all 705 (.all 706 (.imp (LookupEnv e (.var 705) (resVal (.var 706))) (.le (.var 706) s))) := fun e s he hs => by
    simp only [Q2At, Q, Form.subst, Form.le, tagT_subst,
      lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
      lookupEnv_subst (z := 700) (Or.inl (by omega)), lookupEnv_subst (z := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free e 701 s (termBelow_not_mem he (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.imp (EnvBound (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed envBoundBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval envBoundBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((envBoundBody.eval (fun u => .and (hornDerivable envBoundBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (pairT nilL (.var hv0))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (consL (bindVar (.var hv0)) (.var hv1)) (.var hv2)))
              (.and (EnvBound (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (consL (bindVal (.var hv0) (.var hv1)) (.var hv2)) (.var hv3)))
              (.and (.le (.var hv1) (.var hv3)) (.and (EnvBound (.var hv2) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv2) (.var hv3))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold envBoundBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        Form.subst, Form.le, tagT_subst, Code.pairT_subst, consT_subst,
        horn_subst envBoundBody_valid (x := hornV) (Or.inl (by omega)), EnvBound,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    rw [hEvEq] at hEv2 ⊢
    refine orE3_head ?_ ?_ ?_
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (termBelow_zero 700) (termBelow_var (by omega)) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_zero 700) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_))
      exact leRwL (.var 10)
        (eqSymm (tag_inj (lookupEnv_nil_inv (tbV8 705) (termBelow_resVal (tbV8 706)) assumeHead))) (zeroLe (.var 10))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        envBound_subst (z := hv0) (Or.inl (by omega)), envBound_subst (z := hv1) (Or.inl (by omega)), envBound_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
        (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (orE (em (.eq (.var 10) (.var 705))) ?_ ?_)))
      · exact tag_contra (by omega)
          (lookupEnv_bindVar_eq_inv (tbV8 10) (tbV8 11) (termBelow_resVal (tbV8 706))
            (lookupEnv_congr (termBelow_consL (termBelow_bindVar (tbV8 10)) (tbV8 11))
              (tbV8 705) (termBelow_resVal (tbV8 706))
              (termBelow_consL (termBelow_bindVar (tbV8 10)) (tbV8 11))
              (tbV8 10) (termBelow_resVal (tbV8 706))
              (eqRefl _) (eqSymm assumeHead) (eqRefl _) (weakHead assumeHead)))
      · exact impE (allE_self 706 _ (allE_self 705 _ (weakHead (weakHead hIH))))
          (lookupEnv_bindVar_ne_inv (tbV8 10) (tbV8 11) (tbV8 705)
            (termBelow_resVal (tbV8 706)) assumeHead (weakHead assumeHead))
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _)
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right hEv2)) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, Form.le, tagT_subst, Code.pairT_subst, consT_subst,
        envBound_subst (z := hv0) (Or.inl (by omega)), envBound_subst (z := hv1) (Or.inl (by omega)),
        envBound_subst (z := hv2) (Or.inl (by omega)), envBound_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_var (by omega)) (termBelow_var (by omega)) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (termBelow_var (by omega)) (termBelow_var (by omega))] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
        (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI (orE (em (.eq (.var 10) (.var 705))) ?_ ?_)))
      · exact leRwL (.var 13)
          (eqSymm (tag_inj (lookupEnv_bindVal_eq_inv (tbV8 10) (tbV8 11) (tbV8 12) (termBelow_resVal (tbV8 706))
            (lookupEnv_congr (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 11)) (tbV8 12))
              (tbV8 705) (termBelow_resVal (tbV8 706))
              (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 11)) (tbV8 12))
              (tbV8 10) (termBelow_resVal (tbV8 706))
              (eqRefl _) (eqSymm assumeHead) (eqRefl _) (weakHead assumeHead)))))
          (andEL (andER (weakHead (weakHead assumeHead))))
      · exact impE (allE_self 706 _ (allE_self 705 _ (weakHead (weakHead hIH))))
          (lookupEnv_bindVal_ne_inv (tbV8 10) (tbV8 11) (tbV8 12)
            (tbV8 705) (termBelow_resVal (tbV8 706)) assumeHead (weakHead assumeHead))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have h0 := allE (Γ := [LookupEnv (.var 0) (.var 2) (resVal (.var 3)), EnvBound (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)) (allBoundIn_lt _ _ _ _))) (termBelow_var (by omega))) hQ
  simp only [Form.subst, tagT_subst, lookupEnv_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (706 : Nat) ≠ 705 by omega, show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  have h3 := allE 706 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_lt _ _ _ _)) (termBelow_var (by omega))) h2
  simp only [Form.subst, tagT_subst, lookupEnv_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 706 by omega, show (1 : Nat) ≠ 706 by omega, show (2 : Nat) ≠ 706 by omega] at h3
  exact impE h3 assumeHead

theorem envBound_lookup_le {Γ : List Form} {env s x v : Term}
    (henv : TermBelow 800 env) (hs : TermBelow 800 s) (hx : TermBelow 800 x) (hv : TermBelow 800 v)
    (hb : Prov Γ (EnvBound env s)) (hl : Prov Γ (LookupEnv env x (resVal v))) : Prov Γ (.le v s) := by
  have hi := inst0123 (Γ := Γ) envBound_lookup_le_closed
    (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_imp (lookupEnv_boundIn _ _ _) (allBoundIn_lt _ _ _ _))) henv hs hx hv
  simp only [Form.subst, Form.le, tagT_subst,
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)),
    envBound_subst (z := 2) (Or.inl (by omega)), envBound_subst (z := 3) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)),
    envBound_subst (z := 908) (Or.inr (by omega)), envBound_subst (z := 909) (Or.inr (by omega)),
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)),
    lookupEnv_subst (z := 2) (Or.inl (by omega)), lookupEnv_subst (z := 3) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)),
    lookupEnv_subst (z := 908) (Or.inr (by omega)), lookupEnv_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 s (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 908 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 v (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free s 908 x (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free s 909 v (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free x 909 v (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE hi hb) hl

/-! ### `EnvOk vs env`, `EnvEq env1 env2`, and `EnvAgreeExcept x env1 env2` -/

/-- Every bound-variable lookup in `env` belongs to variable list `vs`. -/
def EnvOk (vs env : Term) : Form :=
  .bAll fb0 env (.imp (LookupEnv env (.var fb0) resBound) (MemL (.var fb0) vs))

theorem envOk_boundIn (vs env : Term) : AllBoundIn 800 906 (EnvOk vs env) :=
  allBoundIn_bAll (by omega) (by omega) (allBoundIn_imp (lookupEnv_boundIn _ _ _) (memL_boundIn _ _))

theorem envOk_subst {z : Nat} (hz1 : z ≠ fb0) (hz2 : z < 900 ∨ 906 ≤ z) (vs env s : Term) :
    (EnvOk vs env).subst z s = EnvOk (vs.subst z s) (env.subst z s) := by
  simp only [EnvOk, Form.bAll, Form.subst, tagT_subst, lookupEnv_subst hz2, memL_subst hz2, Term.subst, Ne.symm hz1, ↓reduceIte]

theorem envOk_freeVars (vs env : Term) (z : Nat) (hz : z ∈ (EnvOk vs env).freeVars) :
    z ∈ vs.vars ∨ z ∈ env.vars := by
  simp only [EnvOk, Form.bAll, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
  rcases hz.1 with (rfl | henv) | (hl | hm)
  · exact absurd rfl hz.2
  · exact Or.inr henv
  · rcases (pair3T_vars env (.var fb0) resBound z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z hl) with he | hfb | hr
    · exact Or.inr he
    · simp [Term.vars] at hfb; exact absurd hfb hz.2
    · simp [tagT_vars, Term.vars] at hr
  · rcases (pairT_vars (.var fb0) vs z).mp (hornDerivable_freeVars memLBody_valid _ z hm) with hfb | hvs
    · simp [Term.vars] at hfb; exact absurd hfb hz.2
    · exact Or.inl hvs

theorem allFreeBelow_envOk {N : Nat} {vs env : Term} (hvs : TermBelow N vs) (henv : TermBelow N env) :
    AllFreeBelow N (EnvOk vs env) := fun z hz => by
  rcases envOk_freeVars vs env z hz with h | h; exact hvs z h; exact henv z h

theorem envOk_intro {Γ : List Form} (v : Nat) {vs env : Term}
    (hv800 : v < 800) (hvs : TermBelow 800 vs) (henv : TermBelow 800 env)
    (hfbΓ : FreshInCtx fb0 Γ) (hvΓ : FreshInCtx v Γ) (hvvs : v ∉ vs.vars) (hvenv : v ∉ env.vars)
    (h : Prov (LookupEnv env (.var v) resBound :: .lt (.var v) env :: Γ) (MemL (.var v) vs)) : Prov Γ (EnvOk vs env) := by
  refine allI_rename fb0 v (.imp (.lt (.var fb0) env) (.imp (LookupEnv env (.var fb0) resBound) (MemL (.var fb0) vs)))
    hfbΓ hvΓ
    (not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars, hvenv]; omega)
      (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, tagT_vars, Term.vars, hvenv]; omega))
        (hornDerivable_not_free memLBody_valid (by simp [pairT_vars, Term.vars, hvvs]; omega))))
    (fun hm => by
      have := allBoundIn_imp (lo := 800) (hi := 906) (allBoundIn_lt _ _ _ _)
        (allBoundIn_imp (lookupEnv_boundIn env (.var fb0) resBound) (memL_boundIn (.var fb0) vs)) v hm
      omega)
    (fun hm => by
      simp only [boundVars, List.mem_append, List.not_mem_nil] at hm
      rcases hm with h1 | (h2 | h3)
      · exact h1
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h2
      · exact memL_not_bound (by omega) (by omega) _ _ h3) ?_
  simp only [Form.subst, tagT_subst, lookupEnv_subst (z := fb0) (Or.inl (by omega)), memL_subst (z := fb0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free env fb0 (.var v) (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free vs fb0 (.var v) (termBelow_not_mem hvs (by omega))]
  exact impI (impI h)

theorem envOk_lookup_mem {Γ : List Form} {vs env x : Term}
    (hvs : TermBelow 800 vs) (henv : TermBelow 800 env) (hx : TermBelow 800 x)
    (hok : Prov Γ (EnvOk vs env)) (hl : Prov Γ (LookupEnv env x resBound)) : Prov Γ (MemL x vs) := by
  have hlt := lookupEnv_bound_lt henv hx hl
  have hi := allE fb0 x _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (lookupEnv_boundIn _ _ _) (memL_boundIn _ _))) hx) hok
  simp only [Form.subst, tagT_subst, lookupEnv_subst (z := fb0) (Or.inl (by omega)), memL_subst (z := fb0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free env fb0 x (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free vs fb0 x (termBelow_not_mem hvs (by omega))] at hi
  exact impE (impE hi hlt) hl

theorem envOk_nil {Γ : List Form} {vs : Term} (hvs : TermBelow 800 vs) : Prov Γ (EnvOk vs nilL) := by
  have hClosed : Derives (.all 0 (EnvOk (.var 0) nilL)) :=
    allI 0 (freshInCtx_nil _) (envOk_intro 10 (by omega) (termBelow_var (by omega)) (termBelow_zero 800)
      (freshInCtx_nil _) (freshInCtx_nil _) (by simp [Term.vars]) (by simp [Term.vars])
      (botE (negE (ltZeroCtx (.var 10)) (weakHead assumeHead))))
  have hi := inst0 (Γ := Γ) hClosed (envOk_boundIn _ _) hvs
  simp only [envOk_subst (z := 0) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact hi

theorem envOk_bindVar {Γ : List Form} {vs x env : Term}
    (hvs : TermBelow 800 vs) (hx : TermBelow 800 x) (henv : TermBelow 800 env)
    (hok : Prov Γ (EnvOk vs env)) : Prov Γ (EnvOk (consL x vs) (consL (bindVar x) env)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (EnvOk (.var 0) (.var 2)) (EnvOk (consL (.var 1) (.var 0)) (consL (bindVar (.var 1)) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_envOk (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 3)
    refine envOk_intro 10 (by omega) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega))
      (by simp [consT, pairT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    refine orE (em (.eq (.var 1) (.var 10))) ?_ ?_
    · exact memL_congr (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
        assumeHead (eqRefl _) (memL_head (termBelow_var (by omega)) (termBelow_var (by omega)))
    · exact memL_tail (tbV8 10) (tbV8 1) (tbV8 0)
        (envOk_lookup_mem (tbV8 0) (tbV8 2) (tbV8 10)
          (weakHead (weakHead (weakHead assumeHead)))
          (lookupEnv_bindVar_ne_inv (tbV8 1) (tbV8 2) (tbV8 10) (termBelow_resBound 800) assumeHead (weakHead assumeHead)))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (envOk_boundIn _ _) (envOk_boundIn _ _)) hvs hx henv
  simp only [Form.subst, consT_subst, tagT_subst,
    envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 2) (by omega) (Or.inl (by omega)), envOk_subst (z := 906) (by omega) (Or.inr (by omega)),
    envOk_subst (z := 907) (by omega) (Or.inr (by omega)), envOk_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free vs 907 x (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 908 env (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega))] at hi
  exact impE hi hok

theorem envOk_bindVal {Γ : List Form} {vs x v env : Term}
    (hvs : TermBelow 800 vs) (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env)
    (hok : Prov Γ (EnvOk vs env)) : Prov Γ (EnvOk vs (consL (bindVal x v) env)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (EnvOk (.var 0) (.var 3)) (EnvOk (.var 0) (consL (bindVal (.var 1) (.var 2)) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_envOk (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 4)
    refine envOk_intro 10 (by omega) (termBelow_var (by omega))
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega))
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    refine orE (em (.eq (.var 1) (.var 10))) ?_ ?_
    · exact tag_contra (by omega)
        (lookupEnv_bindVal_eq_inv (tbV8 1) (tbV8 2) (tbV8 3) (termBelow_resBound 800)
          (lookupEnv_congr (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
            (tbV8 10) (termBelow_resBound 800)
            (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
            (tbV8 1) (termBelow_resBound 800)
            (eqRefl _) (eqSymm assumeHead) (eqRefl _) (weakHead assumeHead)))
    · exact envOk_lookup_mem (tbV8 0) (tbV8 3) (tbV8 10)
        (weakHead (weakHead (weakHead assumeHead)))
        (lookupEnv_bindVal_ne_inv (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 10) (termBelow_resBound 800) assumeHead (weakHead assumeHead))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (envOk_boundIn _ _) (envOk_boundIn _ _)) hvs hx hv henv
  simp only [Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 2) (by omega) (Or.inl (by omega)), envOk_subst (z := 3) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 906) (by omega) (Or.inr (by omega)), envOk_subst (z := 907) (by omega) (Or.inr (by omega)),
    envOk_subst (z := 908) (by omega) (Or.inr (by omega)), envOk_subst (z := 909) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free vs 907 x (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 908 v (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 909 env (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free x 908 v (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free v 909 env (termBelow_not_mem hv (by omega))] at hi
  exact impE hi hok

theorem envOk_nil_not_bound {Γ : List Form} {env x : Term}
    (henv : TermBelow 800 env) (hx : TermBelow 800 x)
    (hok : Prov Γ (EnvOk nilL env)) : Prov Γ (.neg (LookupEnv env x resBound)) :=
  negI (negE (memL_not_nil hx) (envOk_lookup_mem (termBelow_zero 800) henv hx (weakHead hok) assumeHead))

/-- Extensional equality of two single environments (`LookupEnv env1 x r ↔ LookupEnv env2 x r`). -/
def EnvEq (env1 env2 : Term) : Form :=
  .all fb0 (.all fb1 (.iff (LookupEnv env1 (.var fb0) (.var fb1)) (LookupEnv env2 (.var fb0) (.var fb1))))

/-- Extensional equality of two single environments away from variable `x`. -/
def EnvAgreeExcept (x env1 env2 : Term) : Form :=
  .all fb0 (.imp (.neg (.eq (.var fb0) x))
    (.all fb1 (.iff (LookupEnv env1 (.var fb0) (.var fb1)) (LookupEnv env2 (.var fb0) (.var fb1)))))

theorem envEq_boundIn (e1 e2 : Term) : AllBoundIn 800 906 (EnvEq e1 e2) :=
  allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_iff (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _)))

theorem envAgreeExcept_boundIn (x e1 e2 : Term) : AllBoundIn 800 906 (EnvAgreeExcept x e1 e2) :=
  allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_all (by omega) (by omega) (allBoundIn_iff (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _))))

theorem envEq_subst {z : Nat} (hz1 : z ≠ fb0) (hz2 : z ≠ fb1) (hz3 : z < 900 ∨ 906 ≤ z) (e1 e2 s : Term) :
    (EnvEq e1 e2).subst z s = EnvEq (e1.subst z s) (e2.subst z s) := by
  simp only [EnvEq, Form.iff, form_subst_and, Form.subst, lookupEnv_subst hz3, Term.subst, Ne.symm hz1, Ne.symm hz2, ↓reduceIte]

theorem envAgreeExcept_subst {z : Nat} (hz1 : z ≠ fb0) (hz2 : z ≠ fb1) (hz3 : z < 900 ∨ 906 ≤ z) (x e1 e2 s : Term) :
    (EnvAgreeExcept x e1 e2).subst z s = EnvAgreeExcept (x.subst z s) (e1.subst z s) (e2.subst z s) := by
  simp only [EnvAgreeExcept, Form.iff, form_subst_and, Form.subst, lookupEnv_subst hz3, Term.subst, Ne.symm hz1, Ne.symm hz2, ↓reduceIte]

theorem envEq_freeVars (e1 e2 : Term) (z : Nat) (hz : z ∈ (EnvEq e1 e2).freeVars) :
    z ∈ e1.vars ∨ z ∈ e2.vars := by
  simp only [EnvEq, Form.iff, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  have go : ∀ {u : Term}, z ∈ (LookupEnv u (.var fb0) (.var fb1)).freeVars → z ≠ fb0 → z ≠ fb1 → z ∈ u.vars := fun {u} h h0 h1 => by
    rcases (pair3T_vars u (.var fb0) (.var fb1) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h) with hu | hf0 | hf1
    · exact hu
    · simp [Term.vars] at hf0; exact absurd hf0 h0
    · simp [Term.vars] at hf1; exact absurd hf1 h1
  rcases hz.1.1 with (h | h) | (h | h)
  · exact Or.inl (go h hz.2 hz.1.2)
  · exact Or.inr (go h hz.2 hz.1.2)
  · exact Or.inr (go h hz.2 hz.1.2)
  · exact Or.inl (go h hz.2 hz.1.2)

theorem allFreeBelow_envEq {N : Nat} {e1 e2 : Term} (he1 : TermBelow N e1) (he2 : TermBelow N e2) :
    AllFreeBelow N (EnvEq e1 e2) := fun z hz => by
  rcases envEq_freeVars e1 e2 z hz with h | h; exact he1 z h; exact he2 z h

theorem envAgreeExcept_freeVars (x e1 e2 : Term) (z : Nat) (hz : z ∈ (EnvAgreeExcept x e1 e2).freeVars) :
    z ∈ x.vars ∨ z ∈ e1.vars ∨ z ∈ e2.vars := by
  simp only [EnvAgreeExcept, Form.iff, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
  have go : ∀ {u : Term}, z ∈ (LookupEnv u (.var fb0) (.var fb1)).freeVars → z ≠ fb0 → z ≠ fb1 → z ∈ u.vars := fun {u} h h0 h1 => by
    rcases (pair3T_vars u (.var fb0) (.var fb1) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h) with hu | hf0 | hf1
    · exact hu
    · simp [Term.vars] at hf0; exact absurd hf0 h0
    · simp [Term.vars] at hf1; exact absurd hf1 h1
  rcases hz.1 with (rfl | hx) | hrest
  · exact absurd rfl hz.2
  · exact Or.inl hx
  · rcases hrest.1 with (h | h) | (h | h)
    · exact Or.inr (Or.inl (go h hz.2 hrest.2))
    · exact Or.inr (Or.inr (go h hz.2 hrest.2))
    · exact Or.inr (Or.inr (go h hz.2 hrest.2))
    · exact Or.inr (Or.inl (go h hz.2 hrest.2))

theorem allFreeBelow_envAgreeExcept {N : Nat} {x e1 e2 : Term}
    (hx : TermBelow N x) (he1 : TermBelow N e1) (he2 : TermBelow N e2) :
    AllFreeBelow N (EnvAgreeExcept x e1 e2) := fun z hz => by
  rcases envAgreeExcept_freeVars x e1 e2 z hz with h | h | h
  · exact hx z h
  · exact he1 z h
  · exact he2 z h

theorem envEq_intro {Γ : List Form} (v1 v2 : Nat) {e1 e2 : Term}
    (hv : v1 < v2 ∧ v2 < 800) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (hfb0 : FreshInCtx fb0 Γ) (hfb1 : FreshInCtx fb1 Γ) (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ)
    (hv1e1 : v1 ∉ e1.vars) (hv1e2 : v1 ∉ e2.vars) (hv2e1 : v2 ∉ e1.vars) (hv2e2 : v2 ∉ e2.vars)
    (h : Prov Γ (.iff (LookupEnv e1 (.var v1) (.var v2)) (LookupEnv e2 (.var v1) (.var v2)))) : Prov Γ (EnvEq e1 e2) := by
  refine allI_rename fb0 v1 (.all fb1 (.iff (LookupEnv e1 (.var fb0) (.var fb1)) (LookupEnv e2 (.var fb0) (.var fb1))))
    hfb0 hv1Γ
    (not_mem_freeVars_all (Or.inr (not_mem_freeVars_and
      (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e1]; omega))
        (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e2]; omega)))
      (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e2]; omega))
        (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e1]; omega))))))
    (fun hm => by have := allBoundIn_all (lo := 800) (hi := 906) (by omega) (by omega) (allBoundIn_iff (lookupEnv_boundIn e1 (.var fb0) (.var fb1)) (lookupEnv_boundIn e2 (.var fb0) (.var fb1))) v1 hm; omega)
    (fun hm => by
      simp only [Form.iff, Form.and, boundVars, List.mem_cons, List.mem_append] at hm
      rcases hm with h1 | (h2 | h3) | (h4 | h5)
      · omega
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h2
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h3
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h4
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h5) ?_
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst,
    show fb1 ≠ fb0 by omega, ↓reduceIte,
    term_subst_of_not_free e1 fb0 (.var v1) (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb0 (.var v1) (termBelow_not_mem he2 (by omega))]
  refine allI_rename fb1 v2 (.iff (LookupEnv e1 (.var v1) (.var fb1)) (LookupEnv e2 (.var v1) (.var fb1)))
    hfb1 hv2Γ
    (not_mem_freeVars_and
      (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e1]; omega))
        (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e2]; omega)))
      (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e2]; omega))
        (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e1]; omega))))
    (fun hm => by have := allBoundIn_iff (lo := 800) (hi := 906) (lookupEnv_boundIn e1 (.var v1) (.var fb1)) (lookupEnv_boundIn e2 (.var v1) (.var fb1)) v2 hm; omega)
    (fun hm => by
      simp only [Form.iff, Form.and, boundVars, List.mem_append] at hm
      rcases hm with (h2 | h3) | (h4 | h5)
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h2
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h3
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h4
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h5) ?_
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show v1 ≠ fb1 by omega,
    term_subst_of_not_free e1 fb1 (.var v2) (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb1 (.var v2) (termBelow_not_mem he2 (by omega))]
  exact h

theorem envAgreeExcept_intro {Γ : List Form} (v1 v2 : Nat) {x e1 e2 : Term}
    (hv : v1 < v2 ∧ v2 < 800) (hx : TermBelow 800 x) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (hfb0 : FreshInCtx fb0 Γ) (hfb1 : FreshInCtx fb1 Γ) (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ)
    (hv1x : v1 ∉ x.vars) (hv1e1 : v1 ∉ e1.vars) (hv1e2 : v1 ∉ e2.vars)
    (hv2x : v2 ∉ x.vars) (hv2e1 : v2 ∉ e1.vars) (hv2e2 : v2 ∉ e2.vars)
    (h : Prov (.neg (.eq (.var v1) x) :: Γ) (.iff (LookupEnv e1 (.var v1) (.var v2)) (LookupEnv e2 (.var v1) (.var v2)))) :
    Prov Γ (EnvAgreeExcept x e1 e2) := by
  refine allI_rename fb0 v1 (.imp (.neg (.eq (.var fb0) x)) (.all fb1 (.iff (LookupEnv e1 (.var fb0) (.var fb1)) (LookupEnv e2 (.var fb0) (.var fb1)))))
    hfb0 hv1Γ
    (not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars, hv1x]; omega)
      (not_mem_freeVars_all (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e1]; omega))
          (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e2]; omega)))
        (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e2]; omega))
          (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv1e1]; omega)))))))
    (fun hm => by
      have := allBoundIn_imp (lo := 800) (hi := 906) (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_all (by omega) (by omega) (allBoundIn_iff (lookupEnv_boundIn e1 (.var fb0) (.var fb1)) (lookupEnv_boundIn e2 (.var fb0) (.var fb1)))) v1 hm
      omega)
    (fun hm => by
      simp only [Form.iff, Form.and, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
      rcases hm with h0 | h1 | (h2 | h3) | (h4 | h5)
      · exact h0
      · omega
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h2
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h3
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h4
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h5) ?_
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst,
    show fb1 ≠ fb0 by omega, ↓reduceIte,
    term_subst_of_not_free x fb0 (.var v1) (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e1 fb0 (.var v1) (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb0 (.var v1) (termBelow_not_mem he2 (by omega))]
  refine impI (allI_rename fb1 v2 (.iff (LookupEnv e1 (.var v1) (.var fb1)) (LookupEnv e2 (.var v1) (.var fb1)))
    (freshInCtx_cons (fun hm => by
      simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hm
      rcases hm with h | h; exact absurd h (by omega); exact termBelow_not_mem hx (by omega) h) hfb1)
    (freshInCtx_cons (fun hm => by
      simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hm
      rcases hm with h | h; exact absurd h (by omega); exact hv2x h) hv2Γ)
    (not_mem_freeVars_and
      (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e1]; omega))
        (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e2]; omega)))
      (not_mem_freeVars_imp (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e2]; omega))
        (hornDerivable_not_free lookupEnvBody_valid (by simp [pair3T_vars, Term.vars, hv2e1]; omega))))
    (fun hm => by have := allBoundIn_iff (lo := 800) (hi := 906) (lookupEnv_boundIn e1 (.var v1) (.var fb1)) (lookupEnv_boundIn e2 (.var v1) (.var fb1)) v2 hm; omega)
    (fun hm => by
      simp only [Form.iff, Form.and, boundVars, List.mem_append] at hm
      rcases hm with (h2 | h3) | (h4 | h5)
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h2
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h3
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h4
      · exact lookupEnv_not_bound (by omega) (by omega) _ _ _ h5) ?_)
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show v1 ≠ fb1 by omega,
    term_subst_of_not_free e1 fb1 (.var v2) (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb1 (.var v2) (termBelow_not_mem he2 (by omega))]
  exact h

theorem envEq_lookup_iff {Γ : List Form} {e1 e2 x res : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hx : TermBelow 800 x) (hres : TermBelow 800 res)
    (h : Prov Γ (EnvEq e1 e2)) : Prov Γ (.iff (LookupEnv e1 x res) (LookupEnv e2 x res)) := by
  have h1 := allE fb0 x _ (safe_of_boundIn_below (allBoundIn_all (by omega) (by omega) (allBoundIn_iff (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _))) hx) h
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show fb1 ≠ fb0 by omega,
    term_subst_of_not_free e1 fb0 x (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb0 x (termBelow_not_mem he2 (by omega))] at h1
  have h2 := allE fb1 res _ (safe_of_boundIn_below (allBoundIn_iff (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _)) hres) h1
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free e1 fb1 res (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb1 res (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x fb1 res (termBelow_not_mem hx (by omega))] at h2
  exact h2

theorem envAgreeExcept_lookup_iff {Γ : List Form} {x e1 e2 y res : Term}
    (hx : TermBelow 800 x) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hy : TermBelow 800 y) (hres : TermBelow 800 res)
    (h : Prov Γ (EnvAgreeExcept x e1 e2)) (hne : Prov Γ (.neg (.eq y x))) :
    Prov Γ (.iff (LookupEnv e1 y res) (LookupEnv e2 y res)) := by
  have h1 := allE fb0 y _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_all (by omega) (by omega) (allBoundIn_iff (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _)))) hy) h
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show fb1 ≠ fb0 by omega,
    term_subst_of_not_free x fb0 y (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e1 fb0 y (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb0 y (termBelow_not_mem he2 (by omega))] at h1
  have h2 := allE fb1 res _ (safe_of_boundIn_below (allBoundIn_iff (lookupEnv_boundIn _ _ _) (lookupEnv_boundIn _ _ _)) hres) (impE h1 hne)
  simp only [Form.iff, form_subst_and, Form.subst, lookupEnv_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free e1 fb1 res (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 fb1 res (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free y fb1 res (termBelow_not_mem hy (by omega))] at h2
  exact h2

/-- Helper for two-way `LookupEnv` iff on `consL (bindVar y)` when `LookupEnv e1 z r ↔ LookupEnv e2 z r` holds for `z ≠ y`. -/
private theorem lookup_cons_bindVar_iff {Γ : List Form} {y e1 e2 z r : Term}
    (hy : TermBelow 800 y) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hz : TermBelow 800 z) (hr : TermBelow 800 r)
    (hdiff : Prov (.neg (.eq y z) :: Γ) (.iff (LookupEnv e1 z r) (LookupEnv e2 z r))) :
    Prov Γ (.iff (LookupEnv (consL (bindVar y) e1) z r) (LookupEnv (consL (bindVar y) e2) z r)) :=
  orE (em (.eq y z))
    (iffI
      (lookupEnv_congr (termBelow_consL (termBelow_bindVar hy) he2) hy (termBelow_resBound 800)
        (termBelow_consL (termBelow_bindVar hy) he2) hz hr (eqRefl _) (weakHead assumeHead)
        (eqSymm (lookupEnv_bindVar_eq_inv hy he1 hr (lookupEnv_congr (termBelow_consL (termBelow_bindVar hy) he1) hz hr
          (termBelow_consL (termBelow_bindVar hy) he1) hy hr (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _) assumeHead)))
        (lookupEnv_bindVar_eq hy he2))
      (lookupEnv_congr (termBelow_consL (termBelow_bindVar hy) he1) hy (termBelow_resBound 800)
        (termBelow_consL (termBelow_bindVar hy) he1) hz hr (eqRefl _) (weakHead assumeHead)
        (eqSymm (lookupEnv_bindVar_eq_inv hy he2 hr (lookupEnv_congr (termBelow_consL (termBelow_bindVar hy) he2) hz hr
          (termBelow_consL (termBelow_bindVar hy) he2) hy hr (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _) assumeHead)))
        (lookupEnv_bindVar_eq hy he1)))
    (iffI
      (lookupEnv_bindVar_ne hy he2 hz hr (weakHead assumeHead)
        (iffEL (weakHead hdiff) (lookupEnv_bindVar_ne_inv hy he1 hz hr (weakHead assumeHead) assumeHead)))
      (lookupEnv_bindVar_ne hy he1 hz hr (weakHead assumeHead)
        (iffER (weakHead hdiff) (lookupEnv_bindVar_ne_inv hy he2 hz hr (weakHead assumeHead) assumeHead))))

private theorem lookup_cons_bindVal_iff {Γ : List Form} {y v e1 e2 z r : Term}
    (hy : TermBelow 800 y) (hv : TermBelow 800 v) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hz : TermBelow 800 z) (hr : TermBelow 800 r)
    (hdiff : Prov (.neg (.eq y z) :: Γ) (.iff (LookupEnv e1 z r) (LookupEnv e2 z r))) :
    Prov Γ (.iff (LookupEnv (consL (bindVal y v) e1) z r) (LookupEnv (consL (bindVal y v) e2) z r)) :=
  orE (em (.eq y z))
    (iffI
      (lookupEnv_congr (termBelow_consL (termBelow_bindVal hy hv) he2) hy (termBelow_resVal hv)
        (termBelow_consL (termBelow_bindVal hy hv) he2) hz hr (eqRefl _) (weakHead assumeHead)
        (eqSymm (lookupEnv_bindVal_eq_inv hy hv he1 hr (lookupEnv_congr (termBelow_consL (termBelow_bindVal hy hv) he1) hz hr
          (termBelow_consL (termBelow_bindVal hy hv) he1) hy hr (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _) assumeHead)))
        (lookupEnv_bindVal_eq hy hv he2))
      (lookupEnv_congr (termBelow_consL (termBelow_bindVal hy hv) he1) hy (termBelow_resVal hv)
        (termBelow_consL (termBelow_bindVal hy hv) he1) hz hr (eqRefl _) (weakHead assumeHead)
        (eqSymm (lookupEnv_bindVal_eq_inv hy hv he2 hr (lookupEnv_congr (termBelow_consL (termBelow_bindVal hy hv) he2) hz hr
          (termBelow_consL (termBelow_bindVal hy hv) he2) hy hr (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _) assumeHead)))
        (lookupEnv_bindVal_eq hy hv he1)))
    (iffI
      (lookupEnv_bindVal_ne hy hv he2 hz hr (weakHead assumeHead)
        (iffEL (weakHead hdiff) (lookupEnv_bindVal_ne_inv hy hv he1 hz hr (weakHead assumeHead) assumeHead)))
      (lookupEnv_bindVal_ne hy hv he1 hz hr (weakHead assumeHead)
        (iffER (weakHead hdiff) (lookupEnv_bindVal_ne_inv hy hv he2 hz hr (weakHead assumeHead) assumeHead))))

theorem envEq_cons_bindVar {Γ : List Form} {y e1 e2 : Term}
    (hy : TermBelow 800 y) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (h : Prov Γ (EnvEq e1 e2)) : Prov Γ (EnvEq (consL (bindVar y) e1) (consL (bindVar y) e2)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (EnvEq (.var 1) (.var 2)) (EnvEq (consL (bindVar (.var 0)) (.var 1)) (consL (bindVar (.var 0)) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_envEq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 3)
    refine envEq_intro 10 11 ⟨by omega, by omega⟩
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega))
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars])
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    exact lookup_cons_bindVar_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega))
      (envEq_lookup_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead assumeHead))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (envEq_boundIn _ _) (envEq_boundIn _ _)) hy he1 he2
  simp only [Form.subst, consT_subst, tagT_subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free y 907 e1 (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 908 e2 (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free e1 908 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE hi h

theorem envEq_cons_bindVal {Γ : List Form} {y v e1 e2 : Term}
    (hy : TermBelow 800 y) (hv : TermBelow 800 v) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (h : Prov Γ (EnvEq e1 e2)) : Prov Γ (EnvEq (consL (bindVal y v) e1) (consL (bindVal y v) e2)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (EnvEq (.var 2) (.var 3)) (EnvEq (consL (bindVal (.var 0) (.var 1)) (.var 2)) (consL (bindVal (.var 0) (.var 1)) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_envEq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 4)
    refine envEq_intro 10 11 ⟨by omega, by omega⟩
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega))
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars])
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    exact lookup_cons_bindVal_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (envEq_lookup_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead assumeHead))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (envEq_boundIn _ _) (envEq_boundIn _ _)) hy hv he1 he2
  simp only [Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free y 907 v (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 908 e1 (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 909 e2 (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free v 908 e1 (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 909 e2 (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free e1 909 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE hi h

theorem envAgreeExcept_cons_bindVar_eq_envEq {Γ : List Form} {x e1 e2 : Term}
    (hx : TermBelow 800 x) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (h : Prov Γ (EnvAgreeExcept x e1 e2)) : Prov Γ (EnvEq (consL (bindVar x) e1) (consL (bindVar x) e2)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (EnvAgreeExcept (.var 0) (.var 1) (.var 2)) (EnvEq (consL (bindVar (.var 0)) (.var 1)) (consL (bindVar (.var 0)) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 3)
    refine envEq_intro 10 11 ⟨by omega, by omega⟩
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega))
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars])
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    exact lookup_cons_bindVar_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega))
      (envAgreeExcept_lookup_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (weakHead assumeHead) (negI (negE (weakHead assumeHead) (eqSymm assumeHead))))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (envEq_boundIn _ _)) hx he1 he2
  simp only [Form.subst, consT_subst, tagT_subst,
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 e2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e1 908 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE hi h

theorem envAgreeExcept_cons_bindVar {Γ : List Form} {x y e1 e2 : Term}
    (hx : TermBelow 800 x) (hy : TermBelow 800 y) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (h : Prov Γ (EnvAgreeExcept x e1 e2)) : Prov Γ (EnvAgreeExcept x (consL (bindVar y) e1) (consL (bindVar y) e2)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (EnvAgreeExcept (.var 0) (.var 2) (.var 3))
      (EnvAgreeExcept (.var 0) (consL (bindVar (.var 1)) (.var 2)) (consL (bindVar (.var 1)) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 4)
    refine envAgreeExcept_intro 10 11 ⟨by omega, by omega⟩ (termBelow_var (by omega))
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega))
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars])
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    exact lookup_cons_bindVar_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega))
      (envAgreeExcept_lookup_iff (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (weakHead (weakHead assumeHead)) (weakHead assumeHead))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (envAgreeExcept_boundIn _ _ _)) hx hy he1 he2
  simp only [Form.subst, consT_subst, tagT_subst,
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 y (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 e2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y 908 e1 (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 909 e2 (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free e1 909 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE hi h

theorem envAgreeExcept_of_bindVal {Γ : List Form} {x v env : Term}
    (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env) :
    Prov Γ (EnvAgreeExcept x (consL (bindVal x v) env) env) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (EnvAgreeExcept (.var 0) (consL (bindVal (.var 0) (.var 1)) (.var 2)) (.var 2))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
    refine envAgreeExcept_intro 10 11 ⟨by omega, by omega⟩ (termBelow_var (by omega))
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))
      (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _)
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [Term.vars]) ?_
    have hne : Prov [Form.neg (.eq (.var 10) (.var 0))] (.neg (.eq (.var 0) (.var 10))) :=
      negI (negE (weakHead assumeHead) (eqSymm assumeHead))
    exact iffI
      (lookupEnv_bindVal_ne_inv (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead hne) assumeHead)
      (lookupEnv_bindVal_ne (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead hne) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (envAgreeExcept_boundIn _ _ _) hx hv henv
  simp only [consT_subst, tagT_subst, Code.pairT_subst,
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 v (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free v 908 env (termBelow_not_mem hv (by omega))] at hi
  exact hi

theorem envAgreeExcept_of_bindVar {Γ : List Form} {x env : Term}
    (hx : TermBelow 800 x) (henv : TermBelow 800 env) :
    Prov Γ (EnvAgreeExcept x (consL (bindVar x) env) env) := by
  have hClosed : Derives (.all 0 (.all 1 (EnvAgreeExcept (.var 0) (consL (bindVar (.var 0)) (.var 1)) (.var 1)))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
    refine envAgreeExcept_intro 10 11 ⟨by omega, by omega⟩ (termBelow_var (by omega))
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega))
      (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _)
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [Term.vars]) ?_
    have hne : Prov [Form.neg (.eq (.var 10) (.var 0))] (.neg (.eq (.var 0) (.var 10))) :=
      negI (negE (weakHead assumeHead) (eqSymm assumeHead))
    exact iffI
      (lookupEnv_bindVar_ne_inv (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (weakHead hne) assumeHead)
      (lookupEnv_bindVar_ne (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (weakHead hne) assumeHead)
  have hi := inst01 (Γ := Γ) hClosed (envAgreeExcept_boundIn _ _ _) hx henv
  simp only [consT_subst, tagT_subst,
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free x 907 env (termBelow_not_mem hx (by omega))] at hi
  exact hi

theorem envAgreeExcept_symm {Γ : List Form} {x e1 e2 : Term}
    (hx : TermBelow 800 x) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (h : Prov Γ (EnvAgreeExcept x e1 e2)) : Prov Γ (EnvAgreeExcept x e2 e1) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (EnvAgreeExcept (.var 0) (.var 1) (.var 2)) (EnvAgreeExcept (.var 0) (.var 2) (.var 1)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 3)
    refine envAgreeExcept_intro 10 11 ⟨by omega, by omega⟩ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) ?_
    exact iffI
      (iffER (envAgreeExcept_lookup_iff (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead)) (weakHead assumeHead)) assumeHead)
      (iffEL (envAgreeExcept_lookup_iff (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead)) (weakHead assumeHead)) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (envAgreeExcept_boundIn _ _ _)) hx he1 he2
  simp only [Form.subst,
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 e2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e1 908 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE hi h

theorem envAgreeExcept_of_bindVar_bindVal {Γ : List Form} {x v env : Term}
    (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env) :
    Prov Γ (EnvAgreeExcept x (consL (bindVar x) env) (consL (bindVal x v) env)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (EnvAgreeExcept (.var 0) (consL (bindVar (.var 0)) (.var 2)) (consL (bindVal (.var 0) (.var 1)) (.var 2)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
    refine envAgreeExcept_intro 10 11 ⟨by omega, by omega⟩ (termBelow_var (by omega))
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega)))
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
      (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _)
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars])
      (by simp [Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    have hne : Prov [Form.neg (.eq (.var 10) (.var 0))] (.neg (.eq (.var 0) (.var 10))) :=
      negI (negE (weakHead assumeHead) (eqSymm assumeHead))
    exact iffI
      (lookupEnv_bindVal_ne (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11)
        (weakHead hne) (lookupEnv_bindVar_ne_inv (tbV8 0) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead hne) assumeHead))
      (lookupEnv_bindVar_ne (tbV8 0) (tbV8 2) (tbV8 10) (tbV8 11)
        (weakHead hne) (lookupEnv_bindVal_ne_inv (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead hne) assumeHead))
  have hi := inst012 (Γ := Γ) hClosed (envAgreeExcept_boundIn _ _ _) hx hv henv
  simp only [consT_subst, tagT_subst, Code.pairT_subst,
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 v (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free v 908 env (termBelow_not_mem hv (by omega))] at hi
  exact hi

theorem envEq_shadow_var_val {Γ : List Form} {x v env : Term}
    (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env) :
    Prov Γ (EnvEq (consL (bindVar x) (consL (bindVal x v) env)) (consL (bindVar x) env)) :=
  envAgreeExcept_cons_bindVar_eq_envEq hx (termBelow_consL (termBelow_bindVal hx hv) henv) henv
    (envAgreeExcept_of_bindVal hx hv henv)

theorem envEq_swap_var_val {Γ : List Form} {y x v env : Term}
    (hy : TermBelow 800 y) (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env)
    (hne : Prov Γ (.neg (.eq y x))) :
    Prov Γ (EnvEq (consL (bindVar y) (consL (bindVal x v) env)) (consL (bindVal x v) (consL (bindVar y) env))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.neg (.eq (.var 0) (.var 1)))
      (EnvEq (consL (bindVar (.var 0)) (consL (bindVal (.var 1) (.var 2)) (.var 3)))
             (consL (bindVal (.var 1) (.var 2)) (consL (bindVar (.var 0)) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 4)
    refine envEq_intro 10 11 ⟨by omega, by omega⟩
      (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))))
      (termBelow_consL (termBelow_bindVal (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))))
      (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega))
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars])
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    refine orE (em (.eq (.var 0) (.var 10))) ?_ ?_
    · -- y = z, hence x ≠ z
      refine iffI ?_ ?_
      · exact lookupEnv_bindVal_ne (tbV8 1) (tbV8 2)
          (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
          (tbV8 10) (tbV8 11)
          (negI (negE (weakHead (weakHead (weakHead assumeHead))) (eqTrans (weakHead (weakHead assumeHead)) (eqSymm assumeHead))))
          (lookupEnv_congr (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
            (tbV8 0) (termBelow_resBound 800)
            (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
            (tbV8 10) (tbV8 11) (eqRefl _) (weakHead assumeHead)
            (eqSymm (lookupEnv_bindVar_eq_inv (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3)) (tbV8 11)
              (lookupEnv_congr (termBelow_consL (termBelow_bindVar (tbV8 0)) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3)))
                (tbV8 10) (tbV8 11)
                (termBelow_consL (termBelow_bindVar (tbV8 0)) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3)))
                (tbV8 0) (tbV8 11) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _) assumeHead)))
            (lookupEnv_bindVar_eq (tbV8 0) (tbV8 3)))
      · exact lookupEnv_congr (termBelow_consL (termBelow_bindVar (tbV8 0)) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3)))
          (tbV8 0) (termBelow_resBound 800)
          (termBelow_consL (termBelow_bindVar (tbV8 0)) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3)))
          (tbV8 10) (tbV8 11) (eqRefl _) (weakHead assumeHead)
          (eqSymm (lookupEnv_bindVar_eq_inv (tbV8 0) (tbV8 3) (tbV8 11)
            (lookupEnv_congr (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
              (tbV8 10) (tbV8 11)
              (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
              (tbV8 0) (tbV8 11) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _)
              (lookupEnv_bindVal_ne_inv (tbV8 1) (tbV8 2)
                (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
                (tbV8 10) (tbV8 11)
                (negI (negE (weakHead (weakHead (weakHead assumeHead))) (eqTrans (weakHead (weakHead assumeHead)) (eqSymm assumeHead))))
                assumeHead))))
          (lookupEnv_bindVar_eq (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3)))
    · -- y ≠ z
      refine orE (em (.eq (.var 1) (.var 10))) ?_ ?_
      · -- x = z
        refine iffI ?_ ?_
        · exact lookupEnv_congr (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3)))
            (tbV8 1) (termBelow_resVal (tbV8 2))
            (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3)))
            (tbV8 10) (tbV8 11) (eqRefl _) (weakHead assumeHead)
            (eqSymm (lookupEnv_bindVal_eq_inv (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 11)
              (lookupEnv_congr (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
                (tbV8 10) (tbV8 11)
                (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
                (tbV8 1) (tbV8 11) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _)
                (lookupEnv_bindVar_ne_inv (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
                  (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead)) assumeHead))))
            (lookupEnv_bindVal_eq (tbV8 1) (tbV8 2) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3)))
        · exact lookupEnv_bindVar_ne (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
            (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead))
            (lookupEnv_congr (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
              (tbV8 1) (termBelow_resVal (tbV8 2))
              (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
              (tbV8 10) (tbV8 11) (eqRefl _) (weakHead assumeHead)
              (eqSymm (lookupEnv_bindVal_eq_inv (tbV8 1) (tbV8 2)
                (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3)) (tbV8 11)
                (lookupEnv_congr (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3)))
                  (tbV8 10) (tbV8 11)
                  (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3)))
                  (tbV8 1) (tbV8 11) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _) assumeHead)))
              (lookupEnv_bindVal_eq (tbV8 1) (tbV8 2) (tbV8 3)))
      · -- y ≠ z and x ≠ z
        refine iffI ?_ ?_
        · exact lookupEnv_bindVal_ne (tbV8 1) (tbV8 2) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
            (tbV8 10) (tbV8 11) (weakHead assumeHead)
            (lookupEnv_bindVar_ne (tbV8 0) (tbV8 3) (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead))
              (lookupEnv_bindVal_ne_inv (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 10) (tbV8 11) (weakHead assumeHead)
                (lookupEnv_bindVar_ne_inv (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
                  (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead)) assumeHead)))
        · exact lookupEnv_bindVar_ne (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 2)) (tbV8 3))
            (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead))
            (lookupEnv_bindVal_ne (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 10) (tbV8 11) (weakHead assumeHead)
              (lookupEnv_bindVar_ne_inv (tbV8 0) (tbV8 3) (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead))
                (lookupEnv_bindVal_ne_inv (tbV8 1) (tbV8 2) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 3))
                  (tbV8 10) (tbV8 11) (weakHead assumeHead) assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (envEq_boundIn _ _)) hy hx hv henv
  simp only [Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free y 907 x (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 908 v (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 909 env (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free x 908 v (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 env (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free v 909 env (termBelow_not_mem hv (by omega))] at hi
  exact impE hi hne

theorem envEq_refl {Γ : List Form} {e : Term} (he : TermBelow 800 e) : Prov Γ (EnvEq e e) := by
  have hClosed : Derives (.all 0 (EnvEq (.var 0) (.var 0))) :=
    allI 0 (freshInCtx_nil _) (envEq_intro 10 11 ⟨by omega, by omega⟩ (tbV8 0) (tbV8 0)
      (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _) (freshInCtx_nil _)
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (iffI assumeHead assumeHead))
  have hi := inst0 (Γ := Γ) hClosed (envEq_boundIn _ _) he
  simp only [envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact hi

theorem envEq_symm {Γ : List Form} {e1 e2 : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (h : Prov Γ (EnvEq e1 e2)) : Prov Γ (EnvEq e2 e1) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (EnvEq (.var 0) (.var 1)) (EnvEq (.var 1) (.var 0))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    have hΓ2 : CtxFreeBelow 2 _ := ctxFreeBelow_cons (allFreeBelow_envEq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 2)
    refine envEq_intro 10 11 ⟨by omega, by omega⟩ (tbV8 1) (tbV8 0)
      (ctxFreeBelow_fresh hΓ2 (by omega)) (ctxFreeBelow_fresh hΓ2 (by omega)) (ctxFreeBelow_fresh hΓ2 (by omega)) (ctxFreeBelow_fresh hΓ2 (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) ?_
    exact iffI
      (iffER (envEq_lookup_iff (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (weakHead assumeHead)) assumeHead)
      (iffEL (envEq_lookup_iff (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (weakHead assumeHead)) assumeHead)
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (envEq_boundIn _ _) (envEq_boundIn _ _)) he1 he2
  simp only [Form.subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e1 907 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE hi h

theorem envEq_trans {Γ : List Form} {e1 e2 e3 : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (he3 : TermBelow 800 e3)
    (h1 : Prov Γ (EnvEq e1 e2)) (h2 : Prov Γ (EnvEq e2 e3)) : Prov Γ (EnvEq e1 e3) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (EnvEq (.var 0) (.var 1)) (.imp (EnvEq (.var 1) (.var 2)) (EnvEq (.var 0) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_envEq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_envEq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 3))
    refine envEq_intro 10 11 ⟨by omega, by omega⟩ (tbV8 0) (tbV8 2)
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) ?_
    exact iffI
      (iffEL (envEq_lookup_iff (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead assumeHead))
        (iffEL (envEq_lookup_iff (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead))) assumeHead))
      (iffER (envEq_lookup_iff (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (weakHead (weakHead assumeHead)))
        (iffER (envEq_lookup_iff (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead assumeHead)) assumeHead))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (envEq_boundIn _ _) (allBoundIn_imp (envEq_boundIn _ _) (envEq_boundIn _ _))) he1 he2 he3
  simp only [Form.subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e1 907 e2 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 e3 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 908 e3 (termBelow_not_mem he2 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem envOk_mono {Γ : List Form} {vs1 vs2 env : Term}
    (hvs1 : TermBelow 800 vs1) (hvs2 : TermBelow 800 vs2) (henv : TermBelow 800 env)
    (hsub : Prov Γ (SubL vs1 vs2)) (hok : Prov Γ (EnvOk vs1 env)) : Prov Γ (EnvOk vs2 env) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (SubL (.var 0) (.var 1)) (.imp (EnvOk (.var 0) (.var 2)) (EnvOk (.var 1) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_envOk (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 3))
    refine envOk_intro 10 (by omega) (tbV8 1) (tbV8 2)
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]) ?_
    exact subL_mem (tbV8 10) (tbV8 0) (tbV8 1) (weakHead (weakHead (weakHead assumeHead)))
      (envOk_lookup_mem (tbV8 0) (tbV8 2) (tbV8 10) (weakHead (weakHead assumeHead)) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (envOk_boundIn _ _) (envOk_boundIn _ _))) hvs1 hvs2 henv
  simp only [Form.subst,
    subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
    subL_subst (z := 2) (by omega) (Or.inl (by omega)), subL_subst (z := 906) (by omega) (Or.inr (by omega)),
    subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 2) (by omega) (Or.inl (by omega)), envOk_subst (z := 906) (by omega) (Or.inr (by omega)),
    envOk_subst (z := 907) (by omega) (Or.inr (by omega)), envOk_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free vs1 907 vs2 (termBelow_not_mem hvs1 (by omega)),
    term_subst_of_not_free vs1 908 env (termBelow_not_mem hvs1 (by omega)),
    term_subst_of_not_free vs2 908 env (termBelow_not_mem hvs2 (by omega))] at hi
  exact impE (impE hi hsub) hok

theorem envEq_envOk {Γ : List Form} {vs e1 e2 : Term}
    (hvs : TermBelow 800 vs) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (heq : Prov Γ (EnvEq e1 e2)) (hok : Prov Γ (EnvOk vs e1)) : Prov Γ (EnvOk vs e2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (EnvEq (.var 1) (.var 2)) (.imp (EnvOk (.var 0) (.var 1)) (EnvOk (.var 0) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_envOk (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_envEq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 3))
    refine envOk_intro 10 (by omega) (tbV8 0) (tbV8 2)
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]) ?_
    exact envOk_lookup_mem (tbV8 0) (tbV8 1) (tbV8 10) (weakHead (weakHead assumeHead))
      (iffER (envEq_lookup_iff (tbV8 1) (tbV8 2) (tbV8 10) (termBelow_resBound 800) (weakHead (weakHead (weakHead assumeHead)))) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (envEq_boundIn _ _) (allBoundIn_imp (envOk_boundIn _ _) (envOk_boundIn _ _))) hvs he1 he2
  simp only [Form.subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 2) (by omega) (Or.inl (by omega)), envOk_subst (z := 906) (by omega) (Or.inr (by omega)),
    envOk_subst (z := 907) (by omega) (Or.inr (by omega)), envOk_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free vs 907 e1 (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 908 e2 (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free e1 908 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE (impE hi heq) hok

theorem envAgreeExcept_cons_bindVal_eq_envEq {Γ : List Form} {x v e1 e2 : Term}
    (hx : TermBelow 800 x) (hv : TermBelow 800 v) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2)
    (h : Prov Γ (EnvAgreeExcept x e1 e2)) : Prov Γ (EnvEq (consL (bindVal x v) e1) (consL (bindVal x v) e2)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (EnvAgreeExcept (.var 0) (.var 2) (.var 3))
      (EnvEq (consL (bindVal (.var 0) (.var 1)) (.var 2)) (consL (bindVal (.var 0) (.var 1)) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 4)
    refine envEq_intro 10 11 ⟨by omega, by omega⟩
      (termBelow_consL (termBelow_bindVal (tbV8 0) (tbV8 1)) (tbV8 2))
      (termBelow_consL (termBelow_bindVal (tbV8 0) (tbV8 1)) (tbV8 3))
      (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega)) (ctxFreeBelow_fresh hΓ4 (by omega))
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars])
      (by simp [consT, pairT_vars, tagT_vars, Term.vars]) (by simp [consT, pairT_vars, tagT_vars, Term.vars]) ?_
    exact lookup_cons_bindVal_iff (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 10) (tbV8 11)
      (envAgreeExcept_lookup_iff (tbV8 0) (tbV8 2) (tbV8 3) (tbV8 10) (tbV8 11)
        (weakHead assumeHead) (negI (negE (weakHead assumeHead) (eqSymm assumeHead))))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (envEq_boundIn _ _)) hx hv he1 he2
  simp only [Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 v (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 e2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free v 908 e1 (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 909 e2 (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free e1 909 e2 (termBelow_not_mem he1 (by omega))] at hi
  exact impE hi h

theorem envEq_shadow_val_val {Γ : List Form} {x v1 v2 env : Term}
    (hx : TermBelow 800 x) (hu1 : TermBelow 800 v1) (hu2 : TermBelow 800 v2) (henv : TermBelow 800 env) :
    Prov Γ (EnvEq (consL (bindVal x v1) (consL (bindVal x v2) env)) (consL (bindVal x v1) env)) :=
  envAgreeExcept_cons_bindVal_eq_envEq hx hu1 (termBelow_consL (termBelow_bindVal hx hu2) henv) henv
    (envAgreeExcept_of_bindVal hx hu2 henv)

theorem envEq_shadow_val_var {Γ : List Form} {x v env : Term}
    (hx : TermBelow 800 x) (hv : TermBelow 800 v) (henv : TermBelow 800 env) :
    Prov Γ (EnvEq (consL (bindVal x v) (consL (bindVar x) env)) (consL (bindVal x v) env)) :=
  envAgreeExcept_cons_bindVal_eq_envEq hx hv (termBelow_consL (termBelow_bindVar hx) henv) henv
    (envAgreeExcept_of_bindVar hx henv)

end PAKit.Buchholz
