import PAKit.CNF
import Stair28ToHardy.CycleCandPA

/-!
# Canonical Worms, Lexicographic Order, Stream Dominance, and Greedy Step in PA

Provides the worm-ordinal bridge for `Stair28ToHardy.WormBattlePA`:
1. `EndsNonZero`, `StripOf`, and word-splitting helpers (`allZero_prefix_unique`,
   `app_split_allGt0_rhs`, `app_split_allGt0_block`).
2. `IncrWorm(w, out)`: entrywise `+1`.
3. `WormLtLex(u, v)` and `WormLeLex(u, v)`: lexicographic order on worms, plus
   `allZero_of_leLex_allZero`, `le_stripped_of_le_append_zeros`, `between_snoc_succ`.
4. `DomByStream(B0, cur, r)` and `domByStream_le_tsc`.
5. `RawCanonWorm(α, w)`: Beklemishev canonical worm of `RawE0`, with `rawCanonWorm_mono`,
   `rawCanonWorm_limit_endsNonZero`, `lexNF_rawCanonWorm`, and `cand_lex_greedy_step`.
-/
namespace Stair28ToHardy.WormOrdPA

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA
set_option autoImplicit false

/-! ## 0. General Helpers & Word-Splitting Lemmas -/

theorem not_mem_freeVars_lt_wo {u : Nat} {a b : Term} (ha : u ∉ a.vars) (hb : u ∉ b.vars) :
    u ∉ (Form.lt a b).freeVars := by
  intro hm; simp only [Form.freeVars, List.mem_append] at hm
  exact hm.elim ha hb

theorem not_mem_freeVars_le_wo {u : Nat} {a b : Term} (ha : u ∉ a.vars) (hb : u ∉ b.vars) :
    u ∉ (Form.le a b).freeVars :=
  not_mem_freeVars_lt_wo ha (by simpa [Term.vars] using hb)

theorem addLeAdd {Γ : List Form} {a1 a2 b1 b2 : Term}
    (ha : Prov Γ (.le a1 a2)) (hb : Prov Γ (.le b1 b2)) :
    Prov Γ (.le (.add a1 b1) (.add a2 b2)) :=
  leTransCtx (addLeAddR b1 ha) (addLeAddL a2 hb)

theorem mulLeMul {Γ : List Form} {a1 a2 b1 b2 : Term}
    (ha : Prov Γ (.le a1 a2)) (hb : Prov Γ (.le b1 b2)) :
    Prov Γ (.le (.mul a1 b1) (.mul a2 b2)) :=
  leTransCtx (mulLeMulR b1 ha) (mulLeMulL a2 hb)

theorem leOfAddLeAddL {Γ : List Form} {c a b : Term}
    (h : Prov Γ (.le (.add c a) (.add c b))) : Prov Γ (.le a b) :=
  leOrGt a b assumeHead
    (botE (negE (ltIrrefl (.add c b)) (ltLeTransCtx (addLtAddL c assumeHead) (weakHead h))))

theorem leOfAddLeAddR {Γ : List Form} {c a b : Term}
    (h : Prov Γ (.le (.add a c) (.add b c))) : Prov Γ (.le a b) :=
  leOfAddLeAddL (c := c) (leRwL (.add c b) (addComm a c) (leRwR (.add a c) (addComm b c) h))

theorem eqZeroOfAddEqZeroL {Γ : List Form} {a b : Term}
    (h : Prov Γ (.eq (.add a b) .zero)) : Prov Γ (.eq a .zero) :=
  leAntisym (leRwR a h (leftLeAdd a b)) (zeroLe a)

theorem eqZeroOfAddEqZeroR {Γ : List Form} {a b : Term}
    (h : Prov Γ (.eq (.add a b) .zero)) : Prov Γ (.eq b .zero) :=
  leAntisym (leRwR b h (rightLeAdd a b)) (zeroLe b)

theorem succLeCancel {Γ : List Form} {a b : Term}
    (h : Prov Γ (.le (.succ a) (.succ b))) : Prov Γ (.le a b) :=
  succLtCancel h

theorem succLeSucc {Γ : List Form} {a b : Term}
    (h : Prov Γ (.le a b)) : Prov Γ (.le (.succ a) (.succ b)) :=
  succLtSucc h

theorem addLeCancelLeft {Γ : List Form} {a b : Term}
    (h : Prov Γ (.le (.add a b) a)) : Prov Γ (.eq b .zero) :=
  leAntisym (leOfAddLeAddL (c := a) (leRwR (.add a b) (eqSymm (addZero a)) h)) (zeroLe b)

/-- `AllZero w → IsWord w`. -/
theorem allZero_isWord {Γ : List Form} {w : Term} (hw : TermBelow 800 w)
    (hZ : Prov Γ (AllZero w)) : Prov Γ (IsWord w) := by
  let F (w' : Term) : Form := .imp (AllZero w') (IsWord w')
  refine impE (strong_ind_fn0 (Γ := Γ) F
    (fun _ => allBoundIn_imp (allZero_boundIn _) (isWord_boundIn _))
    (fun _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [F, Form.subst, allZero_subst _ x hx9, isWord_subst _ x hx9]) ?_ hw) hZ
  refine impI ?_
  haveP hE := horn_elim allZeroBody_valid (tbv 700) assumeHead
  rw [allZero_eval_subst] at hE
  refine orE hE
    (isWord_congr (to900 tb0) (to900v 700) (eqSymm assumeHead) isWord_nil) ?_
  refine exE_as 800 620 assumeHead
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allZero_boundIn _)) (by omega)
    (freshInCtx_cons (not_mem_freeVars_ex_self 800 _)
      (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars],
          not_mem_freeVars_imp (allZero_not_free (by simp [Term.vars])) (isWord_not_free (by simp [Term.vars]))⟩)) (freshInCtx_nil _))))
    (isWord_not_free (by simp [Term.vars]))
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
      (allZero_not_free (by simp [Term.vars])))))
      (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars],
          not_mem_freeVars_imp (allZero_not_free (by simp [Term.vars])) (isWord_not_free (by simp [Term.vars]))⟩)) (freshInCtx_nil _))))
    (isWord_not_free (by simp [Term.vars]))
    (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
      (allZero_not_free (by simp [Term.vars]))) ?_
  simp only [Form.and, Form.subst, consT_subst, allZero_subst _ 800 (Or.inl (by decide)),
    Term.subst, ↓reduceIte, show (700 : Nat) ≠ 800 by decide]
  haveP hLt := ltRwR (.var 620) (eqSymm (andEL assumeHead)) (cons_tail_lt .zero (.var 620))
  haveP hIH := inst_ball_fn0 F (fun _ => allBoundIn_imp (allZero_boundIn _) (isWord_boundIn _))
    (fun _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [F, Form.subst, allZero_subst _ x hx9, isWord_subst _ x hx9])
    (tbv 620) (weakHead (weakHead (weakHead assumeHead))) hLt
  exact isWord_congr (to900 (termBelow_consT tb0 (tbv 620))) (to900v 700)
    (eqSymm (andEL assumeHead)) (isWord_cons tb0 (tbv 620) (impE hIH (andER assumeHead)))

theorem inst_closed_fn6 {Γ : List Form} (f : Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ a b c d e g, AllBoundIn 800 906 (f a b c d e g))
    (hSub : ∀ a b c d e g v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (f a b c d e g).subst v s = f (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) (g.subst v s))
    {t1 t2 t3 t4 t5 t6 : Term}
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5) (ht6 : TermBelow 800 t6)
    (h : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (f (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))))) :
    Prov Γ (f t1 t2 t3 t4 t5 t6) := by
  have hI := inst_closed6 (Γ := Γ) 700 710 711 712 713 714
    (f (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))
    t1 t2 t3 t4 t5 t6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hB _ _ _ _ _ _) ht1 ht2 ht3 ht4 ht5 ht6 h
  rw [hSub _ _ _ _ _ _ 700 (Or.inl (by decide)), hSub _ _ _ _ _ _ 710 (Or.inl (by decide)),
      hSub _ _ _ _ _ _ 711 (Or.inl (by decide)), hSub _ _ _ _ _ _ 712 (Or.inl (by decide)),
      hSub _ _ _ _ _ _ 713 (Or.inl (by decide)), hSub _ _ _ _ _ _ 714 (Or.inl (by decide)),
      hSub _ _ _ _ _ _ 910 (Or.inr (by decide)), hSub _ _ _ _ _ _ 911 (Or.inr (by decide)),
      hSub _ _ _ _ _ _ 912 (Or.inr (by decide)), hSub _ _ _ _ _ _ 913 (Or.inr (by decide)),
      hSub _ _ _ _ _ _ 914 (Or.inr (by decide)), hSub _ _ _ _ _ _ 915 (Or.inr (by decide))] at hI
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
    show (713 : Nat) ≠ 700 by decide, show (714 : Nat) ≠ 700 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide, show (714 : Nat) ≠ 710 by decide,
    show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide,
    show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 713 by decide,
    show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide, show (910 : Nat) ≠ 713 by decide, show (910 : Nat) ≠ 714 by decide,
    show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 713 by decide, show (911 : Nat) ≠ 714 by decide,
    show (912 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 713 by decide, show (912 : Nat) ≠ 714 by decide,
    show (913 : Nat) ≠ 713 by decide, show (913 : Nat) ≠ 714 by decide, show (914 : Nat) ≠ 714 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide, show (915 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 914 by decide,
    term_subst_of_not_free t1 911 _ (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 912 _ (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 913 _ (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 914 _ (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 915 _ (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 _ (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t2 913 _ (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t2 914 _ (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t2 915 _ (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 913 _ (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t3 914 _ (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t3 915 _ (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t4 914 _ (termBelow_not_mem ht4 (by omega)),
    term_subst_of_not_free t4 915 _ (termBelow_not_mem ht4 (by omega)),
    term_subst_of_not_free t5 915 _ (termBelow_not_mem ht5 (by omega))] at hI
  exact hI

/-- Instantiate `Prov [] (∀ 700, H 700 → ∃ 720, G 700 720)` at `t1` with fresh binder `yV < 800`. -/
theorem inst_closed_ex_fn1 {Γ : List Form} (H : Term → Form) (G : Term → Term → Form)
    (hHB : ∀ a, AllBoundIn 800 906 (H a))
    (hGB : ∀ a y, AllBoundIn 800 906 (G a y))
    (hHSub : ∀ a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (H a).subst v s = H (a.subst v s))
    (hGSub : ∀ a y v, (v < 800 ∨ 906 ≤ v) → ∀ s, (G a y).subst v s = G (a.subst v s) (y.subst v s))
    (hGFV : ∀ a y z, z ∈ (G a y).freeVars → z ∈ a.vars ∨ z ∈ y.vars)
    (yV : Nat) (hyV : yV < 800) {t1 : Term} (ht1 : TermBelow 800 t1) (hy1 : yV ∉ t1.vars)
    (hCl : Prov [] (.all 700 (.imp (H (.var 700)) (.ex 720 (G (.var 700) (.var 720))))))
    (hH : Prov Γ (H t1)) : Prov Γ (.ex yV (G t1 (.var yV))) := by
  have hHigh : Prov [] (.all 910 (.imp (H (.var 910)) (.ex 911 (G (.var 910) (.var 911))))) := by
    refine allI 910 (freshInCtx_nil _) (impI ?_)
    have e1 := allE_ge906 (lo := 720) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _)))) (by omega) hCl
    simp only [Form.ex, Form.subst, show (720 : Nat) ≠ 700 by decide, ↓reduceIte,
      hHSub _ 700 (Or.inl (by decide)), hGSub _ _ 700 (Or.inl (by decide)), Term.subst] at e1
    haveP hE := impE (ofDerives e1) assumeHead
    haveP hR := ex_rename_to (lo := 800) (hi := 906) 720 911 (hGB _ _) (Or.inl (by decide)) (by decide)
      (fun hm => by rcases hGFV _ _ 911 hm with h | h <;> simp [Term.vars] at h) (Or.inr (by decide)) hE
    simpa only [hGSub _ _ 720 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (910 : Nat) ≠ 720 by decide] using hR
  have i1 := allE_below (lo := 800) (hi := 912) 910 t1 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _)))) ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, ↓reduceIte,
    hHSub _ 910 (Or.inr (by decide)), hGSub _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have hR := ex_rename_to (lo := 800) (hi := 906) 911 yV (hGB _ _) (Or.inr (by decide)) (by omega)
    (fun hm => by rcases hGFV _ _ yV hm with h | h; exact hy1 h; simp [Term.vars] at h; omega) (Or.inl hyV) (impE i1 hH)
  simpa only [hGSub _ _ 911 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t1 911 (.var yV) (termBelow_not_mem ht1 (by omega))] using hR

/-- Instantiate `Prov [] (∀ 700 710, H → ∃ 720, G)` at `t1 t2` with fresh binder `yV < 800`. -/
theorem inst_closed_ex_fn2 {Γ : List Form} (H : Term → Term → Form) (G : Term → Term → Term → Form)
    (hHB : ∀ a b, AllBoundIn 800 906 (H a b))
    (hGB : ∀ a b y, AllBoundIn 800 906 (G a b y))
    (hHSub : ∀ a b v, (v < 800 ∨ 906 ≤ v) → ∀ s, (H a b).subst v s = H (a.subst v s) (b.subst v s))
    (hGSub : ∀ a b y v, (v < 800 ∨ 906 ≤ v) → ∀ s, (G a b y).subst v s = G (a.subst v s) (b.subst v s) (y.subst v s))
    (hGFV : ∀ a b y z, z ∈ (G a b y).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ y.vars)
    (yV : Nat) (hyV : yV < 800) {t1 t2 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (hy1 : yV ∉ t1.vars) (hy2 : yV ∉ t2.vars)
    (hCl : Prov [] (.all 700 (.all 710 (.imp (H (.var 700) (.var 710)) (.ex 720 (G (.var 700) (.var 710) (.var 720)))))))
    (hH : Prov Γ (H t1 t2)) : Prov Γ (.ex yV (G t1 t2 (.var yV))) := by
  have hHigh : Prov [] (.all 910 (.all 911 (.imp (H (.var 910) (.var 911)) (.ex 912 (G (.var 910) (.var 911) (.var 912)))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (impI ?_))
    have e1 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _))))) (by omega) hCl
    simp only [Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, show (720 : Nat) ≠ 700 by decide, ↓reduceIte,
      hHSub _ _ 700 (Or.inl (by decide)), hGSub _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
    have e2 := allE_ge906 (lo := 720) 710 911 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _)))) (by omega) e1
    simp only [Form.ex, Form.subst, show (720 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
      hHSub _ _ 710 (Or.inl (by decide)), hGSub _ _ _ 710 (Or.inl (by decide)), Term.subst] at e2
    haveP hE := impE (ofDerives e2) assumeHead
    haveP hR := ex_rename_to (lo := 800) (hi := 906) 720 912 (hGB _ _ _) (Or.inl (by decide)) (by decide)
      (fun hm => by rcases hGFV _ _ _ 912 hm with h | h | h <;> simp [Term.vars] at h) (Or.inr (by decide)) hE
    simpa only [hGSub _ _ _ 720 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 720 by decide, show (911 : Nat) ≠ 720 by decide] using hR
  have i1 := allE_below (lo := 800) (hi := 913) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _))))) ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
    hHSub _ _ 910 (Or.inr (by decide)), hGSub _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 913) 911 t2 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _)))) ht2 i1
  simp only [Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
    hHSub _ _ 911 (Or.inr (by decide)), hGSub _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega))] at i2
  have hR := ex_rename_to (lo := 800) (hi := 906) 912 yV (hGB _ _ _) (Or.inr (by decide)) (by omega)
    (fun hm => by rcases hGFV _ _ _ yV hm with h | h | h; exact hy1 h; exact hy2 h; simp [Term.vars] at h; omega) (Or.inl hyV) (impE i2 hH)
  simpa only [hGSub _ _ _ 912 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t1 912 (.var yV) (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 (.var yV) (termBelow_not_mem ht2 (by omega))] using hR

/-- Instantiate `Prov [] (∀ 700 710 711, H → ∃ 720, G)` at `t1 t2 t3` with fresh binder `yV < 800`. -/
theorem inst_closed_ex_fn3 {Γ : List Form} (H : Term → Term → Term → Form) (G : Term → Term → Term → Term → Form)
    (hHB : ∀ a b c, AllBoundIn 800 906 (H a b c))
    (hGB : ∀ a b c y, AllBoundIn 800 906 (G a b c y))
    (hHSub : ∀ a b c v, (v < 800 ∨ 906 ≤ v) → ∀ s, (H a b c).subst v s = H (a.subst v s) (b.subst v s) (c.subst v s))
    (hGSub : ∀ a b c y v, (v < 800 ∨ 906 ≤ v) → ∀ s, (G a b c y).subst v s = G (a.subst v s) (b.subst v s) (c.subst v s) (y.subst v s))
    (hGFV : ∀ a b c y z, z ∈ (G a b c y).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ y.vars)
    (yV : Nat) (hyV : yV < 800) {t1 t2 t3 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (hy1 : yV ∉ t1.vars) (hy2 : yV ∉ t2.vars) (hy3 : yV ∉ t3.vars)
    (hCl : Prov [] (.all 700 (.all 710 (.all 711 (.imp (H (.var 700) (.var 710) (.var 711)) (.ex 720 (G (.var 700) (.var 710) (.var 711) (.var 720))))))))
    (hH : Prov Γ (H t1 t2 t3)) : Prov Γ (.ex yV (G t1 t2 t3 (.var yV))) := by
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.imp (H (.var 910) (.var 911) (.var 912)) (.ex 913 (G (.var 910) (.var 911) (.var 912) (.var 913))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (impI ?_)))
    have e1 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _ _))
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _)))))) (by omega) hCl
    simp only [Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (720 : Nat) ≠ 700 by decide,
      ↓reduceIte, hHSub _ _ _ 700 (Or.inl (by decide)), hGSub _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
    have e2 := allE_ge906 (lo := 711) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _))))) (by omega) e1
    simp only [Form.ex, Form.subst, show (711 : Nat) ≠ 710 by decide, show (720 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide,
      ↓reduceIte, hHSub _ _ _ 710 (Or.inl (by decide)), hGSub _ _ _ _ 710 (Or.inl (by decide)), Term.subst] at e2
    have e3 := allE_ge906 (lo := 720) 711 912 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _)))) (by omega) e2
    simp only [Form.ex, Form.subst, show (720 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide,
      ↓reduceIte, hHSub _ _ _ 711 (Or.inl (by decide)), hGSub _ _ _ _ 711 (Or.inl (by decide)), Term.subst] at e3
    haveP hE := impE (ofDerives e3) assumeHead
    haveP hR := ex_rename_to (lo := 800) (hi := 906) 720 913 (hGB _ _ _ _) (Or.inl (by decide)) (by decide)
      (fun hm => by rcases hGFV _ _ _ _ 913 hm with h | h | h | h <;> simp [Term.vars] at h) (Or.inr (by decide)) hE
    simpa only [hGSub _ _ _ _ 720 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 720 by decide, show (911 : Nat) ≠ 720 by decide, show (912 : Nat) ≠ 720 by decide] using hR
  have i1 := allE_below (lo := 800) (hi := 914) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _)))))) ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    ↓reduceIte, hHSub _ _ _ 910 (Or.inr (by decide)), hGSub _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 914) 911 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _ _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _))))) ht2 i1
  simp only [Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, ↓reduceIte,
    hHSub _ _ _ 911 (Or.inr (by decide)), hGSub _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 914) 912 t3 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hHB _ _ _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _)))) ht3 i2
  simp only [Form.ex, Form.subst, show (913 : Nat) ≠ 912 by decide, ↓reduceIte,
    hHSub _ _ _ 912 (Or.inr (by decide)), hGSub _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 912 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 t3 (termBelow_not_mem ht2 (by omega))] at i3
  have hR := ex_rename_to (lo := 800) (hi := 906) 913 yV (hGB _ _ _ _) (Or.inr (by decide)) (by omega)
    (fun hm => by rcases hGFV _ _ _ _ yV hm with h | h | h | h; exact hy1 h; exact hy2 h; exact hy3 h; simp [Term.vars] at h; omega) (Or.inl hyV) (impE i3 hH)
  simpa only [hGSub _ _ _ _ 913 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t1 913 (.var yV) (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 913 (.var yV) (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 913 (.var yV) (termBelow_not_mem ht3 (by omega))] using hR

/-- `Rev u ru ∧ Rev v rv ∧ Rev w rw ∧ App u v w → App rv ru rw`. -/
theorem rev_app_inv {Γ : List Form} {u v w ru rv rw : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hru : TermBelow 800 ru) (hrv : TermBelow 800 rv) (hrw : TermBelow 800 rw)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v))
    (hAp : Prov Γ (App u v w)) (hRu : Prov Γ (Rev u ru)) (hRv : Prov Γ (Rev v rv)) (hRw : Prov Γ (Rev w rw)) :
    Prov Γ (App rv ru rw) := by
  let F (u' v' w' ru' rv' rw' : Term) : Form :=
    .imp (IsWord u') (.imp (IsWord v') (.imp (App u' v' w')
      (.imp (Rev u' ru') (.imp (Rev v' rv') (.imp (Rev w' rw') (App rv' ru' rw'))))))
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _)
        (impI (impI (impI (impI (impI (impI ?_)))))))))))
    haveP hW44 := rev_isWord (tbv 710) (tbv 713) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead assumeHead)
    refine exE 620
      (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))))
      (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (app_total 620 (by decide) (tbv 713) (tbv 712) (by simp [Term.vars]) (by simp [Term.vars]) hW44) ?_
    haveP hR46 := rev_app (tbv 700) (tbv 710) (tbv 711) (tbv 712) (tbv 713) (tbv 620)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)) assumeHead
    haveP hW42 := app_isWord (tbv 700) (tbv 710) (tbv 711)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hEq := rev_unique (tbv 711) (tbv 620) (tbv 714) hW42 hR46 (weakHead assumeHead)
    exact app_congr (to900v 713) (to900v 712) (to900v 620) (to900v 713) (to900v 712) (to900v 714)
      (eqRefl _) (eqRefl _) hEq assumeHead
  have hI := inst_closed_fn6 (Γ := Γ) F
    (fun _ _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (rev_boundIn _ _) (allBoundIn_imp (rev_boundIn _ _) (allBoundIn_imp (rev_boundIn _ _) (app_boundIn _ _ _)))))))
    (fun _ _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [F, Form.subst, isWord_subst _ x hx9, app_subst _ _ _ x hx9, rev_subst _ _ x hx9])
    hu hv hw hru hrv hrw hCl
  exact impE (impE (impE (impE (impE (impE hI hWu) hWv) hAp) hRu) hRv) hRw

/-- `AllZero u ∧ AllZero v ∧ u ++ (a+1 :: s) = v ++ (b+1 :: t) → u = v ∧ a = b ∧ s = t`. -/
theorem allZero_prefix_unique {Γ : List Form} {u v a b s t w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hs : TermBelow 800 s) (ht : TermBelow 800 t) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v))
    (hZu : Prov Γ (AllZero u)) (hZv : Prov Γ (AllZero v))
    (h1 : Prov Γ (App u (consT (.succ a) s) w))
    (h2 : Prov Γ (App v (consT (.succ b) t) w)) :
    Prov Γ (.and (.eq u v) (.and (.eq a b) (.eq s t))) := by
  let F (u' v' w' : Term) : Form :=
    .all 712 (.all 713 (.all 714 (.all 715
      (.imp (IsWord v') (.imp (AllZero u') (.imp (AllZero v')
        (.imp (App u' (consT (.succ (.var 712)) (.var 713)) w')
          (.imp (App v' (consT (.succ (.var 714)) (.var 715)) w')
            (.and (.eq u' v') (.and (.eq (.var 712) (.var 714)) (.eq (.var 713) (.var 715))))))))))))
  have hFB : ∀ u' v' w', AllBoundIn 712 906 (F u' v' w') := fun _ _ _ =>
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                  (allBoundIn_and (allBoundIn_eq _ _ _ _)
                    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))))))))
  have hFSub : ∀ u' v' w' x, (x < 712 ∨ 906 ≤ x) → ∀ r,
      (F u' v' w').subst x r = F (u'.subst x r) (v'.subst x r) (w'.subst x r) := fun _ _ _ x hx _ => by
    have h12 : (712 : Nat) ≠ x := by omega
    have h13 : (713 : Nat) ≠ x := by omega
    have h14 : (714 : Nat) ≠ x := by omega
    have h15 : (715 : Nat) ≠ x := by omega
    have hx9 : x < 900 ∨ 906 ≤ x := by omega
    simp only [F, Form.and, Form.subst, h12, h13, h14, h15, ↓reduceIte,
      isWord_subst _ x hx9, allZero_subst _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]
  let P : Form := .all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hFB _ _ _)))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, F, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8, h15⟩, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩
    · have := isWord_freeVars _ z h1; simp [Term.vars] at this; omega
    · have := allZero_freeVars _ z h2; simp [Term.vars] at this; omega
    · have := allZero_freeVars _ z h3; simp [Term.vars] at this; omega
    · rcases app_freeVars _ _ _ z h4 with h | h | h
      · simp [Term.vars] at h; omega
      · exfalso; exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
      · simp [Term.vars] at h; omega
    · rcases app_freeVars _ _ _ z h5 with h | h | h
      · simp [Term.vars] at h; omega
      · exfalso; exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
      · simp [Term.vars] at h; omega
    · simp [Term.vars] at h6; omega
    · simp [Term.vars] at h7; omega
    · simp [Term.vars] at h8; omega
  have hPsub : ∀ r, P.subst 700 r = .all 710 (.all 711 (F r (.var 710) (.var 711))) := fun r => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      hFSub _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hMain : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
        (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _)
          (allI 714 (freshInCtx_nil _) (allI 715 (freshInCtx_nil _)
            (impI (impI (impI (impI (impI ?_))))))))))
      let Δ0 := [App (.var 710) (consT (.succ (.var 714)) (.var 715)) (.var 711),
                 App .zero (consT (.succ (.var 712)) (.var 713)) (.var 711),
                 AllZero (.var 710), AllZero .zero, IsWord (.var 710)]
      let G0 := Form.and (.eq .zero (.var 710)) (.and (.eq (.var 712) (.var 714)) (.eq (.var 713) (.var 715)))
      have hFr : ∀ z, 720 ≤ z → z ≤ 722 → FreshInCtx z Δ0 := fun z hlo hhi =>
        freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (allZero_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hGNF : ∀ z, 720 ≤ z → z ≤ 722 → z ∉ G0.freeVars := fun z hlo hhi =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
      have hW0 : Prov Δ0 (.eq (.var 711) (consT (.succ (.var 712)) (.var 713))) :=
        app_elim_nil (termBelow_consT (termBelow_succ (tbv 712)) (tbv 713)) (tbv 711) (weakHead assumeHead)
      refine isWord_cases 720 721 (by decide) (by decide) (by decide) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 720 (by omega) (by omega)) (hFr 721 (by omega) (by omega))
        (hGNF 720 (by omega) (by omega)) (hGNF 721 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
      · haveP hW1 := app_elim_nil (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715)) (tbv 711)
          (app_congr (to900v 710) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            (to900 tb0) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
        haveP hCs := cons_inj (eqTrans (eqSymm (weakHead hW0)) hW1)
        exact andI (eqSymm assumeHead) (andI (succInj (andEL hCs)) (andER hCs))
      · haveP hAz := allZero_elim_cons (tbv 720) (tbv 721)
          (allZero_congr (to900v 710) (to900 (termBelow_consT (tbv 720) (tbv 721)))
            (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead))))
        haveP hApV := app_elim_cons 722 (by decide) (tbv 720) (tbv 721)
          (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715)) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars])
          (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
          (app_congr (to900v 710) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            (to900 (termBelow_consT (tbv 720) (tbv 721))) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
        refine exE 722 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (hFr 722 (by omega) (by omega))) (hGNF 722 (by omega) (by omega)) hApV ?_
        haveP hEqCs := eqTrans (eqSymm (weakHead (weakHead hW0))) (andEL assumeHead)
        exact botE (negE (succNeZero (.var 712)) (eqTrans (cons_injL hEqCs) (andEL (weakHead hAz))))
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFrIH : ∀ z, 710 ≤ z → z ≤ 715 → FreshInCtx z [.all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)] := fun z hlo hhi =>
        freshInCtx_cons (by
          intro hm; simp only [F, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8, h15⟩, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩
          · have := isWord_freeVars _ z h1; simp [Term.vars] at this; omega
          · have := allZero_freeVars _ z h2; simp [Term.vars] at this; omega
          · have := allZero_freeVars _ z h3; simp [Term.vars] at this; omega
          · rcases app_freeVars _ _ _ z h4 with h | h | h
            · simp [Term.vars] at h; omega
            · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
            · simp [Term.vars] at h; omega
          · rcases app_freeVars _ _ _ z h5 with h | h | h
            · simp [Term.vars] at h; omega
            · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
            · simp [Term.vars] at h; omega
          · simp [Term.vars] at h6; omega
          · simp [Term.vars] at h7; omega
          · simp [Term.vars] at h8; omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrIH 710 (by omega) (by omega)) (allI 711 (hFrIH 711 (by omega) (by omega))
        (allI 712 (hFrIH 712 (by omega) (by omega)) (allI 713 (hFrIH 713 (by omega) (by omega))
          (allI 714 (hFrIH 714 (by omega) (by omega)) (allI 715 (hFrIH 715 (by omega) (by omega))
            (impI (impI (impI (impI (impI ?_))))))))))
      let Δ0 := [App (.var 710) (consT (.succ (.var 714)) (.var 715)) (.var 711),
                 App (consT (.var 702) (.var 703)) (consT (.succ (.var 712)) (.var 713)) (.var 711),
                 AllZero (.var 710), AllZero (consT (.var 702) (.var 703)), IsWord (.var 710),
                 .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)]
      let G0 := Form.and (.eq (consT (.var 702) (.var 703)) (.var 710))
        (.and (.eq (.var 712) (.var 714)) (.eq (.var 713) (.var 715)))
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 624 → FreshInCtx z Δ0 := fun z hlo hhi =>
        freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (allZero_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (allZero_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (by
                    intro hm; simp only [F, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
                    rcases hm with ⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8, h15⟩, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩
                    · have := isWord_freeVars _ z h1; simp [Term.vars] at this; omega
                    · have := allZero_freeVars _ z h2; simp [Term.vars] at this; omega
                    · have := allZero_freeVars _ z h3; simp [Term.vars] at this; omega
                    · rcases app_freeVars _ _ _ z h4 with h | h | h
                      · simp [Term.vars] at h; omega
                      · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
                      · simp [Term.vars] at h; omega
                    · rcases app_freeVars _ _ _ z h5 with h | h | h
                      · simp [Term.vars] at h; omega
                      · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
                      · simp [Term.vars] at h; omega
                    · simp [Term.vars] at h6; omega
                    · simp [Term.vars] at h7; omega
                    · simp [Term.vars] at h8; omega)
                    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 624 → z ∉ G0.freeVars := fun z hlo hhi =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
      have hAzU : Prov Δ0 (.and (.eq (.var 702) .zero) (AllZero (.var 703))) :=
        allZero_elim_cons (tbv 702) (tbv 703) (weakHead (weakHead (weakHead assumeHead)))
      have hApU : Prov Δ0 _ := app_elim_cons 620 (by decide) (tbv 702) (tbv 703)
        (termBelow_consT (termBelow_succ (tbv 712)) (tbv 713)) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars])
        (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
        (weakHead assumeHead)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) hApU ?_
      let bApU := Form.and (.eq (.var 711) (consT (.var 702) (.var 620)))
        (App (.var 703) (consT (.succ (.var 712)) (.var 713)) (.var 620))
      have hbApUNF : ∀ z, 621 ≤ z → z ≤ 624 → z ∉ bApU.freeVars := fun z hlo hhi =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars])
        (freshInCtx_cons (hbApUNF 621 (by omega) (by omega)) (hFr0 621 (by omega) (by omega)))
        (freshInCtx_cons (hbApUNF 622 (by omega) (by omega)) (hFr0 622 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · haveP hW1 := app_elim_nil (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715)) (tbv 711)
          (app_congr (to900v 710) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            (to900 tb0) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
        haveP hEqCs := eqTrans (eqSymm hW1) (andEL (weakHead assumeHead))
        exact botE (negE (succNeZero (.var 714)) (eqTrans (cons_injL hEqCs) (andEL (weakHead (weakHead hAzU)))))
      · haveP hAzV := allZero_elim_cons (tbv 621) (tbv 622)
          (allZero_congr (to900v 710) (to900 (termBelow_consT (tbv 621) (tbv 622)))
            (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        haveP hApV := app_elim_cons 623 (by decide) (tbv 621) (tbv 622)
          (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715)) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars])
          (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
          (app_congr (to900v 710) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 711)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
        refine exE 623
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (freshInCtx_cons (hbApUNF 623 (by omega) (by omega)) (hFr0 623 (by omega) (by omega))))
          (hGNF 623 (by omega) (by omega)) hApV ?_
        haveP hCs := cons_inj (eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) (andEL assumeHead))
        haveP hApV' := app_congr (to900v 622) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 623)
          (to900v 622) (to900 (termBelow_consT (termBelow_succ (tbv 714)) (tbv 715))) (to900v 620)
          (eqRefl _) (eqRefl _) (eqSymm (andER hCs)) (andER assumeHead)
        haveP hIH0 : .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hI1 := allE_below (lo := 711) (hi := 906) 710 (.var 622) _
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _))) (termBelow_var (by omega)) hIH0
        simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte,
          hFSub _ _ _ 710 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 710 by decide] at hI1
        haveP hI2 := allE_below (lo := 712) (hi := 906) 711 (.var 620) _ (hFB _ _ _) (termBelow_var (by omega)) hI1
        simp only [hFSub _ _ _ 711 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (703 : Nat) ≠ 711 by decide, show (622 : Nat) ≠ 711 by decide] at hI2
        haveP hI3 := allE_self 715 _ (allE_self 714 _ (allE_self 713 _ (allE_self 712 _ hI2)))
        haveP hRes := impE (impE (impE (impE (impE hI3 (andER (weakHead assumeHead)))
          (andER (weakHead (weakHead (weakHead hAzU))))) (andER (weakHead hAzV)))
          (andER (weakHead (weakHead assumeHead)))) hApV'
        exact andI (eqTrans (cons_congr (andEL hCs) (andEL hRes)) (eqSymm (andEL (weakHead assumeHead)))) (andER hRes)
  -- Instantiate hMain at u, v, w, a, s, b, t via bounce 910..916
  let G (u' v' w' a' s' b' t' : Term) : Form :=
    .imp (IsWord u') (.imp (IsWord v') (.imp (AllZero u') (.imp (AllZero v')
      (.imp (App u' (consT (.succ a') s') w') (.imp (App v' (consT (.succ b') t') w')
        (.and (.eq u' v') (.and (.eq a' b') (.eq s' t'))))))))
  have hGB : ∀ u' v' w' a' s' b' t', AllBoundIn 800 906 (G u' v' w' a' s' b' t') := fun _ _ _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _)
      (allBoundIn_imp (allZero_boundIn _) (allBoundIn_imp (allZero_boundIn _)
        (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _)
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))))))
  have hGSub : ∀ u' v' w' a' s' b' t' x, (x < 900 ∨ 906 ≤ x) → ∀ r,
      (G u' v' w' a' s' b' t').subst x r =
      G (u'.subst x r) (v'.subst x r) (w'.subst x r) (a'.subst x r) (s'.subst x r) (b'.subst x r) (t'.subst x r) :=
    fun _ _ _ _ _ _ _ x hx _ => by
      simp only [G, Form.and, Form.subst, consT_subst, Term.subst,
        isWord_subst _ x hx, allZero_subst _ x hx, app_subst _ _ _ x hx]
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916
      (G (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _)
      (allI 913 (freshInCtx_nil _) (allI 914 (freshInCtx_nil _) (allI 915 (freshInCtx_nil _) (allI 916 (freshInCtx_nil _)
        (impI (impI (impI (impI (impI (impI ?_))))))))))))
    have e0 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) hPbound) (by omega) hMain
    simp only [Form.subst, isWord_subst _ 700 (Or.inl (by decide)), hPsub, Term.subst, ↓reduceIte] at e0
    haveP e1 := allE_ge906 (lo := 711) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _))) (by omega)
      (impE (ofDerives e0) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte,
      hFSub _ _ _ 710 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 710 by decide] at e1
    haveP e2 := allE_ge906 (lo := 712) 711 912 _ (hFB _ _ _) (by omega) e1
    simp only [hFSub _ _ _ 711 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide] at e2
    haveP e3 := allE_ge906 (lo := 713) 712 913 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                  (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))))))))
      (by omega) e2
    simp only [Form.and, Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide,
      show (715 : Nat) ≠ 712 by decide, show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide,
      show (912 : Nat) ≠ 712 by decide, ↓reduceIte,
      isWord_subst _ 712 (Or.inl (by decide)), allZero_subst _ 712 (Or.inl (by decide)),
      app_subst _ _ _ 712 (Or.inl (by decide)), consT_subst, Term.subst] at e3
    haveP e4 := allE_ge906 (lo := 714) 713 914 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                  (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))))))))
      (by omega) e3
    simp only [Form.and, Form.subst, show (714 : Nat) ≠ 713 by decide, show (715 : Nat) ≠ 713 by decide,
      show (910 : Nat) ≠ 713 by decide, show (911 : Nat) ≠ 713 by decide, show (912 : Nat) ≠ 713 by decide,
      show (913 : Nat) ≠ 713 by decide, ↓reduceIte,
      isWord_subst _ 713 (Or.inl (by decide)), allZero_subst _ 713 (Or.inl (by decide)),
      app_subst _ _ _ 713 (Or.inl (by decide)), consT_subst, Term.subst] at e4
    haveP e5 := allE_ge906 (lo := 715) 714 915 _
      (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                  (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))))))
      (by omega) e4
    simp only [Form.and, Form.subst, show (715 : Nat) ≠ 714 by decide,
      show (910 : Nat) ≠ 714 by decide, show (911 : Nat) ≠ 714 by decide, show (912 : Nat) ≠ 714 by decide,
      show (913 : Nat) ≠ 714 by decide, show (914 : Nat) ≠ 714 by decide, ↓reduceIte,
      isWord_subst _ 714 (Or.inl (by decide)), allZero_subst _ 714 (Or.inl (by decide)),
      app_subst _ _ _ 714 (Or.inl (by decide)), consT_subst, Term.subst] at e5
    haveP e6 := allE_ge906 (lo := 800) 715 916 _
      (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allZero_boundIn _) (allBoundIn_imp (allZero_boundIn _)
        (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _)
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))))))
      (by omega) e5
    simp only [Form.and, Form.subst,
      show (910 : Nat) ≠ 715 by decide, show (911 : Nat) ≠ 715 by decide, show (912 : Nat) ≠ 715 by decide,
      show (913 : Nat) ≠ 715 by decide, show (914 : Nat) ≠ 715 by decide, show (915 : Nat) ≠ 715 by decide, ↓reduceIte,
      isWord_subst _ 715 (Or.inl (by decide)), allZero_subst _ 715 (Or.inl (by decide)),
      app_subst _ _ _ 715 (Or.inl (by decide)), consT_subst, Term.subst] at e6
    exact impE (impE (impE (impE (impE e6 (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead
  have i1 := allE_below (lo := 800) (hi := 920) 910 u _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _)))))))) hu (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide,
    show (916 : Nat) ≠ 910 by decide, ↓reduceIte, hGSub _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 v _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _))))))) hv i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, ↓reduceIte,
    hGSub _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free u 911 v (termBelow_not_mem hu (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 w _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _)))))) hw i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide,
    show (915 : Nat) ≠ 912 by decide, show (916 : Nat) ≠ 912 by decide, ↓reduceIte,
    hGSub _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free u 912 w (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 912 w (termBelow_not_mem hv (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 913 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _))))) ha i3
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide,
    show (916 : Nat) ≠ 913 by decide, ↓reduceIte, hGSub _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free u 913 a (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 913 a (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 913 a (termBelow_not_mem hw (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 920) 914 s _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _)))) hs i4
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, ↓reduceIte,
    hGSub _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free u 914 s (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 914 s (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 914 s (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a 914 s (termBelow_not_mem ha (by omega))] at i5
  have i6 := allE_below (lo := 800) (hi := 920) 915 b _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _))) hb i5
  simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, ↓reduceIte,
    hGSub _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free u 915 b (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 915 b (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 915 b (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a 915 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free s 915 b (termBelow_not_mem hs (by omega))] at i6
  have i7 := allE_below (lo := 800) (hi := 906) 916 t _ (hGB _ _ _ _ _ _ _) ht i6
  simp only [hGSub _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free u 916 t (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 916 t (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 916 t (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a 916 t (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free s 916 t (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free b 916 t (termBelow_not_mem hb (by omega))] at i7
  exact impE (impE (impE (impE (impE (impE i7 hWu) hWv) hZu) hZv) h1) h2

/-- `AllZero w ∧ App u v w ∧ IsWord u → AllZero u ∧ AllZero v`. -/
theorem allZero_app_inv {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hAp : Prov Γ (App u v w)) (hZ : Prov Γ (AllZero w)) :
    Prov Γ (.and (AllZero u) (AllZero v)) := by
  let F (u' v' w' : Term) : Form :=
    .imp (App u' v' w') (.imp (AllZero w') (.and (AllZero u') (AllZero v')))
  have hRes := word_ind_fn2 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (allZero_boundIn _)
      (allBoundIn_and (allZero_boundIn _) (allZero_boundIn _))))
    (fun _ _ _ z hz => by
      simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | h | h
      · rcases app_freeVars _ _ _ z h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr (allZero_freeVars _ z h))
      · exact Or.inl (allZero_freeVars _ z h)
      · exact Or.inr (Or.inl (allZero_freeVars _ z h)))
    (fun _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [F, Form.and, Form.subst, app_subst _ _ _ x hx9, allZero_subst _ x hx9])
    (impI (impI (andI allZero_nil
      (allZero_congr (to900v 711) (to900v 710) (app_elim_nil (tbv 710) (tbv 711) (weakHead assumeHead)) assumeHead))))
    (by
      refine impI (impI ?_)
      let Δ0 := [AllZero (.var 711), App (consT (.var 702) (.var 703)) (.var 710) (.var 711),
                 .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)]
      have hEx : Prov Δ0 _ := app_elim_cons 720 (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      refine exE 720
        (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (by
              intro hm; simp only [F, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨h | h | h | h, h11⟩, h10⟩
              · rcases app_freeVars _ _ _ 720 h with h | h | h <;> simp [Term.vars] at h
              · have := allZero_freeVars _ 720 h; simp [Term.vars] at this
              · have := allZero_freeVars _ 720 h; simp [Term.vars] at this
              · have := allZero_freeVars _ 720 h; simp [Term.vars] at this)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (not_mem_freeVars_and (allZero_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (allZero_not_free (by simp [Term.vars]))) hEx ?_
      haveP hAz := allZero_elim_cons (tbv 702) (tbv 720)
        (allZero_congr (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 720)))
          (andEL assumeHead) (weakHead assumeHead))
      haveP hIH := inst_all_fn2 (F (.var 703))
        (fun _ _ => allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (allZero_boundIn _)
          (allBoundIn_and (allZero_boundIn _) (allZero_boundIn _))))
        (fun z hz => by
          simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h | h | h | h
          · rcases app_freeVars _ _ _ z h with h | h | h <;> simp [Term.vars] at h <;> omega
          · have := allZero_freeVars _ z h; simp [Term.vars] at this; omega
          · have := allZero_freeVars _ z h; simp [Term.vars] at this; omega
          · have := allZero_freeVars _ z h; simp [Term.vars] at this; omega)
        (fun _ _ x hx _ => by
          have hx9 : x < 900 ∨ 906 ≤ x := by omega
          simp only [F, Form.and, Form.subst, app_subst _ _ _ x hx9, allZero_subst _ x hx9,
            Term.subst, show (703 : Nat) ≠ x by omega, ↓reduceIte])
        (tbv 710) (tbv 720) (weakHead (weakHead (weakHead assumeHead)))
      haveP hR := impE (impE hIH (andER assumeHead)) (andER hAz)
      exact andI (allZero_congr (to900 (termBelow_consT tb0 (tbv 703))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
        (cons_congr (eqSymm (andEL hAz)) (eqRefl _)) (allZero_cons (tbv 703) (andEL hR))) (andER hR))
    hu hv hw hWu
  exact impE (impE hRes hAp) hZ

/-- `AllGt c w ∧ App u v w ∧ IsWord u → AllGt c u ∧ AllGt c v`. -/
theorem allGt_app_inv {Γ : List Form} {c u v w : Term}
    (hc : TermBelow 800 c) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hAp : Prov Γ (App u v w)) (hG : Prov Γ (AllGt c w)) :
    Prov Γ (.and (AllGt c u) (AllGt c v)) := by
  let F (u' c' v' w' : Term) : Form :=
    .imp (App u' v' w') (.imp (AllGt c' w') (.and (AllGt c' u') (AllGt c' v')))
  have hRes := word_ind_fn3 (Γ := Γ) F
    (fun _ _ _ _ => allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (allGt_boundIn _ _)
      (allBoundIn_and (allGt_boundIn _ _) (allGt_boundIn _ _))))
    (fun _ _ _ _ z hz => by
      simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | h | h
      · rcases app_freeVars _ _ _ z h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases allGt_freeVars _ _ z h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases allGt_freeVars _ _ z h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rcases allGt_freeVars _ _ z h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
    (fun _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [F, Form.and, Form.subst, app_subst _ _ _ x hx9, allGt_subst _ _ x hx9])
    (impI (impI (andI (allGt_nil (tbv 710))
      (allGt_congr (to900v 710) (to900v 712) (to900v 710) (to900v 711)
        (eqRefl _) (app_elim_nil (tbv 711) (tbv 712) (weakHead assumeHead)) assumeHead))))
    (by
      refine impI (impI ?_)
      haveP hEx := app_elim_cons 720 (by decide) (tbv 702) (tbv 703) (tbv 711) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      refine exE 720
        (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (by
              intro hm; simp only [F, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨⟨h | h | h | h, h12⟩, h11⟩, h10⟩
              · rcases app_freeVars _ _ _ 720 h with h | h | h <;> simp [Term.vars] at h
              · rcases allGt_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h
              · rcases allGt_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h
              · rcases allGt_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (not_mem_freeVars_and (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))) hEx ?_
      haveP hGt := allGt_elim_cons (tbv 710) (tbv 702) (tbv 720)
        (allGt_congr (to900v 710) (to900v 712) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 720)))
          (eqRefl _) (andEL assumeHead) (weakHead assumeHead))
      haveP hIH := inst_all_fn3 (F (.var 703))
        (fun _ _ _ => allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (allGt_boundIn _ _)
          (allBoundIn_and (allGt_boundIn _ _) (allGt_boundIn _ _))))
        (fun z hz => by
          simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h | h | h | h
          · rcases app_freeVars _ _ _ z h with h | h | h <;> simp [Term.vars] at h <;> omega
          · rcases allGt_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega
          · rcases allGt_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega
          · rcases allGt_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ x hx _ => by
          have hx9 : x < 900 ∨ 906 ≤ x := by omega
          simp only [F, Form.and, Form.subst, app_subst _ _ _ x hx9, allGt_subst _ _ x hx9,
            Term.subst, show (703 : Nat) ≠ x by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (tbv 720) (weakHead (weakHead (weakHead assumeHead)))
      haveP hR := impE (impE hIH (andER assumeHead)) (andER hGt)
      exact andI (allGt_cons (tbv 710) (tbv 702) (tbv 703) (andEL hGt) (andEL hR)) (andER hR))
    hu hc hv hw hWu
  exact impE (impE hRes hAp) hG

/-! ## 1. `EndsNonZero` and `StripOf` -/

/-- `EndsNonZero Y`: `Y` ends in a strictly positive entry (`∃ p a, IsWord p ∧ App p [a+1] Y`).
    Binders: `830, 831`. -/
def EndsNonZero (Y : Term) : Form :=
  .ex 830 (.ex 831 (.and (IsWord (.var 830)) (App (.var 830) (consT (.succ (.var 831)) .zero) Y)))

theorem endsNonZero_boundIn (Y : Term) : AllBoundIn 800 906 (EndsNonZero Y) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (isWord_boundIn _) (app_boundIn _ _ _)))

theorem endsNonZero_freeVars (Y : Term) (z : Nat) (h : z ∈ (EndsNonZero Y).freeVars) : z ∈ Y.vars := by
  simp only [EndsNonZero, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨h1 | h2, h31⟩, h30⟩
  · have := isWord_freeVars _ z h1; simp [Term.vars] at this; omega
  · rcases app_freeVars _ _ _ z h2 with h | h | h
    · simp [Term.vars] at h; omega
    · exfalso; exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
    · exact h

theorem endsNonZero_not_free {Y : Term} {z : Nat} (hz : z ∉ Y.vars) : z ∉ (EndsNonZero Y).freeVars :=
  fun hm => hz (endsNonZero_freeVars Y z hm)

theorem endsNonZero_subst (Y : Term) (x : Nat) (hx : x < 830 ∨ (832 ≤ x ∧ x < 900) ∨ 906 ≤ x) (s : Term) :
    (EndsNonZero Y).subst x s = EndsNonZero (Y.subst x s) := by
  have hx9 : x < 900 ∨ 906 ≤ x := by omega
  simp only [EndsNonZero, Form.ex, Form.and, Form.subst,
    show (830 : Nat) ≠ x by omega, show (831 : Nat) ≠ x by omega, ↓reduceIte,
    isWord_subst _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]

theorem endsNonZero_congr {Γ : List Form} {Y1 Y2 : Term}
    (h1 : TermBelow 800 Y1) (h2 : TermBelow 800 Y2)
    (he : Prov Γ (.eq Y1 Y2)) (h : Prov Γ (EndsNonZero Y1)) : Prov Γ (EndsNonZero Y2) := by
  have hs := eqSubstCtx 906 Y1 Y2 (EndsNonZero (.var 906))
    (safe_of_boundIn_below (endsNonZero_boundIn _) h1) (safe_of_boundIn_below (endsNonZero_boundIn _) h2) he
    (by simpa [endsNonZero_subst _ 906 (Or.inr (Or.inr (by decide))), Term.subst] using h)
  simpa [endsNonZero_subst _ 906 (Or.inr (Or.inr (by decide))), Term.subst] using hs

theorem endsNonZero_intro {Γ : List Form} {p a Y : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hY : TermBelow 800 Y)
    (hWp : Prov Γ (IsWord p)) (hAp : Prov Γ (App p (consT (.succ a) .zero) Y)) :
    Prov Γ (EndsNonZero Y) := by
  refine exI 830 p _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (isWord_boundIn _) (app_boundIn _ _ _))) hp) ?_
  simp only [Form.ex, Form.and, Form.subst, show (831 : Nat) ≠ 830 by decide, ↓reduceIte,
    isWord_subst _ 830 (Or.inl (by decide)), app_subst _ _ _ 830 (Or.inl (by decide)), consT_subst, Term.subst,
    term_subst_of_not_free Y 830 p (termBelow_not_mem hY (by omega))]
  refine exI 831 a _ (safe_of_boundIn_below (allBoundIn_and (isWord_boundIn _) (app_boundIn _ _ _)) ha) ?_
  simp only [Form.subst, isWord_subst _ 831 (Or.inl (by decide)), app_subst _ _ _ 831 (Or.inl (by decide)),
    consT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free p 831 a (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free Y 831 a (termBelow_not_mem hY (by omega))]
  exact andI hWp hAp

theorem endsNonZero_elim {Γ : List Form} (pV aV : Nat) {Y : Term} {G : Form}
    (hpV : pV < 800) (haV : aV < 800) (hne : pV ≠ aV) (hY : TermBelow 800 Y)
    (hFrP : FreshInCtx pV Γ) (hFrA : FreshInCtx aV Γ)
    (hGP : pV ∉ G.freeVars) (hGA : aV ∉ G.freeVars)
    (hYP : pV ∉ Y.vars) (hYA : aV ∉ Y.vars)
    (hE : Prov Γ (EndsNonZero Y))
    (hK : Prov (.and (IsWord (.var pV)) (App (.var pV) (consT (.succ (.var aV)) .zero) Y) :: Γ) G) :
    Prov Γ G := by
  have hEx : Prov Γ (.ex pV (.ex aV (.and (IsWord (.var pV)) (App (.var pV) (consT (.succ (.var aV)) .zero) Y)))) := by
    have hCl : Prov [] (.imp (EndsNonZero Y) (.ex pV (.ex aV (.and (IsWord (.var pV)) (App (.var pV) (consT (.succ (.var aV)) .zero) Y))))) := by
      refine impI ?_
      refine exE2_as 830 831 pV aV assumeHead ⟨by omega, by omega⟩ (by decide)
        (allBoundIn_and (isWord_boundIn _) (app_boundIn _ _ _)) hpV haV hne
        (freshInCtx_cons (endsNonZero_not_free (termBelow_not_mem hY (by omega))) (freshInCtx_nil _))
        (freshInCtx_cons (endsNonZero_not_free (termBelow_not_mem hY (by omega))) (freshInCtx_nil _))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (isWord_not_free (by simp [Term.vars]; omega))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
            (termBelow_not_mem hY (by omega))))))))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (isWord_not_free (by simp [Term.vars]; omega))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
            (termBelow_not_mem hY (by omega))))))))
        (freshInCtx_cons (endsNonZero_not_free hYP) (freshInCtx_nil _))
        (freshInCtx_cons (endsNonZero_not_free hYA) (freshInCtx_nil _))
        (not_mem_freeVars_ex_self _ _) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) hYP))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) hYA)) ?_
      simp only [Form.and, Form.subst, isWord_subst _ 830 (Or.inl (by decide)), isWord_subst _ 831 (Or.inl (by decide)),
        app_subst _ _ _ 830 (Or.inl (by decide)), app_subst _ _ _ 831 (Or.inl (by decide)),
        consT_subst, Term.subst, ↓reduceIte, show (831 : Nat) ≠ 830 by decide, show pV ≠ 831 by omega,
        term_subst_of_not_free Y 830 _ (termBelow_not_mem hY (by omega)),
        term_subst_of_not_free Y 831 _ (termBelow_not_mem hY (by omega))]
      exact exI_self pV _ (exI_self aV _ assumeHead)
    exact impE (ofDerives hCl) hE
  exact exE2 pV aV hFrP hFrA hGP hGA hEx hK

theorem endsNonZero_isWord {Γ : List Form} {Y : Term} (hY : TermBelow 800 Y)
    (hE : Prov Γ (EndsNonZero Y)) : Prov Γ (IsWord Y) := by
  have hCl : Prov [] (.all 700 (.imp (EndsNonZero (.var 700)) (IsWord (.var 700)))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    refine endsNonZero_elim 710 711 (by decide) (by decide) (by decide) (tbv 700)
      (freshInCtx_cons (endsNonZero_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      (freshInCtx_cons (endsNonZero_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      (isWord_not_free (by simp [Term.vars])) (isWord_not_free (by simp [Term.vars]))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_
    exact app_isWord (tbv 710) (termBelow_consT (termBelow_succ (tbv 711)) tb0) (tbv 700)
      (andEL assumeHead) (isWord_cons (termBelow_succ (tbv 711)) tb0 isWord_nil) (andER assumeHead)
  exact impE (inst_closed_fn1 (fun y => .imp (EndsNonZero y) (IsWord y))
    (fun _ => allBoundIn_imp (endsNonZero_boundIn _) (isWord_boundIn _))
    (fun _ v hv _ => by
      simp only [Form.subst, endsNonZero_subst _ v (hv.imp (by omega) (fun h => Or.inr (by omega))),
        isWord_subst _ v (hv.imp (by omega) id)]) hY hCl) hE

theorem endsNonZero_not_allZero {Γ : List Form} {Y : Term} (hY : TermBelow 800 Y)
    (hE : Prov Γ (EndsNonZero Y)) : Prov Γ (.neg (AllZero Y)) := by
  have hCl : Prov [] (.all 700 (.imp (EndsNonZero (.var 700)) (.neg (AllZero (.var 700))))) := by
    refine allI 700 (freshInCtx_nil _) (impI (negI ?_))
    refine endsNonZero_elim 710 711 (by decide) (by decide) (by decide) (tbv 700)
      (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
        (freshInCtx_cons (endsNonZero_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
      (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
        (freshInCtx_cons (endsNonZero_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
      (by simp [Form.bot, Form.freeVars, Term.vars]) (by simp [Form.bot, Form.freeVars, Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_
    haveP hZ := andER (allZero_app_inv (tbv 710) (termBelow_consT (termBelow_succ (tbv 711)) tb0) (tbv 700)
      (andEL assumeHead) (andER assumeHead) (weakHead assumeHead))
    exact negE (allZero_not_succ (tbv 711) tb0) hZ
  exact impE (inst_closed_fn1 (fun y => .imp (EndsNonZero y) (.neg (AllZero y)))
    (fun _ => allBoundIn_imp (endsNonZero_boundIn _) (allBoundIn_neg (allZero_boundIn _)))
    (fun _ v hv _ => by
      simp only [Form.subst, endsNonZero_subst _ v (hv.imp (by omega) (fun h => Or.inr (by omega))),
        allZero_subst _ v (hv.imp (by omega) id)]) hY hCl) hE

theorem endsNonZero_ne_nil {Γ : List Form} {Y : Term} (hY : TermBelow 800 Y)
    (hE : Prov Γ (EndsNonZero Y)) : Prov Γ (.neg (.eq Y .zero)) :=
  negI (negE (endsNonZero_not_allZero hY (weakHead hE))
    (allZero_congr (to900 tb0) (to900 hY) (eqSymm assumeHead) allZero_nil))

theorem endsNonZero_singleton_succ {Γ : List Form} {a : Term} (ha : TermBelow 800 a) :
    Prov Γ (EndsNonZero (consT (.succ a) .zero)) :=
  endsNonZero_intro tb0 ha (termBelow_consT (termBelow_succ ha) tb0) isWord_nil
    (app_nil (termBelow_consT (termBelow_succ ha) tb0))

theorem endsNonZero_app_right {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hAp : Prov Γ (App u v w)) (hE : Prov Γ (EndsNonZero v)) :
    Prov Γ (EndsNonZero w) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711
      (.imp (IsWord (.var 700)) (.imp (App (.var 700) (.var 710) (.var 711))
        (.imp (EndsNonZero (.var 710)) (EndsNonZero (.var 711)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (impI (impI (impI ?_)))))
    let Δ0 := [EndsNonZero (.var 710), App (.var 700) (.var 710) (.var 711), IsWord (.var 700)]
    have hFr0 : ∀ z, 720 ≤ z → z ≤ 722 → FreshInCtx z Δ0 := fun z hlo hhi =>
      freshInCtx_cons (endsNonZero_not_free (by simp [Term.vars]; omega))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    refine endsNonZero_elim 720 721 (by decide) (by decide) (by decide) (tbv 710)
      (hFr0 720 (by omega) (by omega)) (hFr0 721 (by omega) (by omega))
      (endsNonZero_not_free (by simp [Term.vars])) (endsNonZero_not_free (by simp [Term.vars]))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_
    haveP hEx := app_total 722 (by decide) (tbv 700) (tbv 720) (by simp [Term.vars]) (by simp [Term.vars])
      (weakHead (weakHead (weakHead assumeHead)))
    refine exE 722
      (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
        (hFr0 722 (by omega) (by omega)))
      (endsNonZero_not_free (by simp [Term.vars])) hEx ?_
    haveP hWup := app_isWord (tbv 700) (tbv 720) (tbv 722)
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andEL (weakHead assumeHead)) assumeHead
    haveP hApW := app_assoc_rev (tbv 700) (tbv 720) (termBelow_consT (termBelow_succ (tbv 721)) tb0)
      (tbv 722) (tbv 710) (tbv 711)
      assumeHead (andER (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))
    exact endsNonZero_intro (tbv 722) (tbv 721) (tbv 711) hWup hApW
  have hI := inst_closed_fn3 (Γ := Γ) (fun u' v' w' =>
      .imp (IsWord u') (.imp (App u' v' w') (.imp (EndsNonZero v') (EndsNonZero w'))))
    (fun _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (endsNonZero_boundIn _) (endsNonZero_boundIn _))))
    (fun _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      have hxe : x < 830 ∨ (832 ≤ x ∧ x < 900) ∨ 906 ≤ x := by omega
      simp only [Form.subst, isWord_subst _ x hx9, app_subst _ _ _ x hx9, endsNonZero_subst _ x hxe])
    hu hv hw hCl
  exact impE (impE (impE hI hWu) hAp) hE

theorem endsNonZero_of_allGt0_ne_nil {Γ : List Form} {w : Term} (hw : TermBelow 800 w)
    (hW : Prov Γ (IsWord w)) (hG : Prov Γ (AllGt .zero w)) (hne : Prov Γ (.neg (.eq w .zero))) :
    Prov Γ (EndsNonZero w) := by
  let F (w' : Term) : Form := .imp (AllGt .zero w') (.imp (.neg (.eq w' .zero)) (EndsNonZero w'))
  have hR := word_ind_fn0 (Γ := Γ) F
    (fun _ => allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (endsNonZero_boundIn _)))
    (fun _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | h
      · rcases allGt_freeVars _ _ z h with h | h; simp [Term.vars] at h; exact h
      · simp [Term.vars] at h; exact h
      · exact endsNonZero_freeVars _ z h)
    (fun _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      have hxe : x < 830 ∨ (832 ≤ x ∧ x < 900) ∨ 906 ≤ x := by omega
      simp only [F, Form.subst, Term.subst, allGt_subst _ _ x hx9, endsNonZero_subst _ x hxe])
    (impI (impI (botE (negE assumeHead (eqRefl .zero)))))
    (by
      refine impI (impI ?_)
      haveP hGt := allGt_elim_cons tb0 (tbv 702) (tbv 703) (weakHead assumeHead)
      refine orE (em (.eq (.var 703) .zero)) ?_ ?_
      · refine casesNat 720 (.var 702) (by simp [Term.vars])
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
            (freshInCtx_cons (not_mem_freeVars_eq_pair (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
              (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                (freshInCtx_cons (not_mem_freeVars_imp (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                  (not_mem_freeVars_imp (by simp [Form.freeVars, Term.vars]) (endsNonZero_not_free (by simp [Term.vars]))))
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))))
          (endsNonZero_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (botE (negE (ltIrrefl .zero) (ltRwR .zero assumeHead (weakHead (weakHead (andEL hGt)))))) ?_
        exact endsNonZero_congr (termBelow_consT (termBelow_succ (tbv 720)) tb0) (termBelow_consT (tbv 702) (tbv 703))
          (cons_congr (eqSymm assumeHead) (eqSymm (weakHead assumeHead))) (endsNonZero_singleton_succ (tbv 720))
      · haveP hE3 := impE (impE (weakHead (weakHead (weakHead assumeHead))) (weakHead (andER hGt))) assumeHead
        exact endsNonZero_app_right (termBelow_consT (tbv 702) tb0) (tbv 703) (termBelow_consT (tbv 702) (tbv 703))
          (isWord_cons (tbv 702) tb0 isWord_nil)
          (app_cons (tbv 702) tb0 (tbv 703) (tbv 703) (app_nil (tbv 703))) hE3)
    hw hW
  exact impE (impE hR hG) hne

theorem endsNonZero_tail_of_cons {Γ : List Form} {a t : Term}
    (ha : TermBelow 800 a) (ht : TermBelow 800 t)
    (hE : Prov Γ (EndsNonZero (consT a t))) (hne : Prov Γ (.neg (.eq t .zero))) :
    Prov Γ (EndsNonZero t) := by
  have hCl : Prov [] (.all 700 (.all 710
      (.imp (EndsNonZero (consT (.var 700) (.var 710))) (.imp (.neg (.eq (.var 710) .zero)) (EndsNonZero (.var 710)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI ?_)))
    let Δ0 := [.neg (.eq (.var 710) .zero), EndsNonZero (consT (.var 700) (.var 710))]
    have hFr0 : ∀ z, 720 ≤ z → z ≤ 724 → FreshInCtx z Δ0 := fun z hlo hhi =>
      freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
        (freshInCtx_cons (endsNonZero_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (freshInCtx_nil _))
    refine endsNonZero_elim 720 721 (by decide) (by decide) (by decide) (termBelow_consT (tbv 700) (tbv 710))
      (hFr0 720 (by omega) (by omega)) (hFr0 721 (by omega) (by omega))
      (endsNonZero_not_free (by simp [Term.vars])) (endsNonZero_not_free (by simp [Term.vars]))
      (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (weakHead assumeHead) ?_
    refine isWord_cases 722 723 (by decide) (by decide) (by decide) (tbv 720)
      (by simp [Term.vars]) (by simp [Term.vars])
      (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
        (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (hFr0 722 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
        (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (hFr0 723 (by omega) (by omega)))
      (endsNonZero_not_free (by simp [Term.vars])) (endsNonZero_not_free (by simp [Term.vars]))
      (andEL assumeHead) ?_ ?_
    · haveP hEq := app_elim_nil (termBelow_consT (termBelow_succ (tbv 721)) tb0) (termBelow_consT (tbv 700) (tbv 710))
        (app_congr (to900v 720) (to900 (termBelow_consT (termBelow_succ (tbv 721)) tb0))
          (to900 (termBelow_consT (tbv 700) (tbv 710)))
          (to900 tb0) (to900 (termBelow_consT (termBelow_succ (tbv 721)) tb0))
          (to900 (termBelow_consT (tbv 700) (tbv 710)))
          assumeHead (eqRefl _) (eqRefl _) (andER (weakHead assumeHead)))
      exact botE (negE (weakHead (weakHead assumeHead)) (cons_injR hEq))
    · haveP hEx := app_elim_cons 724 (by decide) (tbv 722) (tbv 723)
        (termBelow_consT (termBelow_succ (tbv 721)) tb0) (termBelow_consT (tbv 700) (tbv 710))
        (by simp [Term.vars]) (by simp [Term.vars])
        (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
        (app_congr (to900v 720) (to900 (termBelow_consT (termBelow_succ (tbv 721)) tb0))
          (to900 (termBelow_consT (tbv 700) (tbv 710)))
          (to900 (termBelow_consT (tbv 722) (tbv 723))) (to900 (termBelow_consT (termBelow_succ (tbv 721)) tb0))
          (to900 (termBelow_consT (tbv 700) (tbv 710)))
          (andEL assumeHead) (eqRefl _) (eqRefl _) (andER (weakHead assumeHead)))
      refine exE 724
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
            (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (hFr0 724 (by omega) (by omega))))
        (endsNonZero_not_free (by simp [Term.vars])) hEx ?_
      haveP hApT := app_congr (to900v 723) (to900 (termBelow_consT (termBelow_succ (tbv 721)) tb0)) (to900v 724)
        (to900v 723) (to900 (termBelow_consT (termBelow_succ (tbv 721)) tb0)) (to900v 710)
        (eqRefl _) (eqRefl _) (eqSymm (cons_injR (andEL assumeHead))) (andER assumeHead)
      exact endsNonZero_intro (tbv 723) (tbv 721) (tbv 710) (andER (weakHead assumeHead)) hApT
  have hI := inst_closed_fn2 (Γ := Γ) (fun a' t' =>
      .imp (EndsNonZero (consT a' t')) (.imp (.neg (.eq t' .zero)) (EndsNonZero t')))
    (fun _ _ => allBoundIn_imp (endsNonZero_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (endsNonZero_boundIn _)))
    (fun _ _ x hx _ => by
      have hxe : x < 830 ∨ (832 ≤ x ∧ x < 900) ∨ 906 ≤ x := by omega
      simp only [Form.subst, consT_subst, Term.subst, endsNonZero_subst _ x hxe])
    ha ht hCl
  exact impE (impE hI hE) hne

/-- `StripOf W Y`: `Y` is the trailing-zero-stripped version of `W`. Binders: `830, 831, 832`. -/
def StripOf (W Y : Term) : Form :=
  .or (.and (AllZero W) (.eq Y .zero))
      (.and (EndsNonZero Y) (.ex 832 (.and (AllZero (.var 832)) (App Y (.var 832) W))))

theorem stripOf_boundIn (W Y : Term) : AllBoundIn 800 906 (StripOf W Y) :=
  allBoundIn_or (allBoundIn_and (allZero_boundIn _) (allBoundIn_eq _ _ _ _))
    (allBoundIn_and (endsNonZero_boundIn _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allZero_boundIn _) (app_boundIn _ _ _))))

theorem stripOf_freeVars (W Y : Term) (z : Nat) (h : z ∈ (StripOf W Y).freeVars) :
    z ∈ W.vars ∨ z ∈ Y.vars := by
  simp only [StripOf, Form.or, Form.and, Form.ex, Form.freeVars, List.mem_append, List.mem_filter,
    bne_iff_ne, ne_eq] at h
  rcases h with (h1 | h2) | (h3 | ⟨h4 | h5, h32⟩)
  · exact Or.inl (allZero_freeVars _ z h1)
  · simp [Term.vars] at h2; exact Or.inr h2
  · exact Or.inr (endsNonZero_freeVars _ z h3)
  · have := allZero_freeVars _ z h4; simp [Term.vars] at this; omega
  · rcases app_freeVars _ _ _ z h5 with h | h | h
    · exact Or.inr h
    · simp [Term.vars] at h; omega
    · exact Or.inl h

theorem stripOf_not_free {W Y : Term} {z : Nat} (h1 : z ∉ W.vars) (h2 : z ∉ Y.vars) :
    z ∉ (StripOf W Y).freeVars := fun hm => (stripOf_freeVars W Y z hm).elim h1 h2

theorem stripOf_subst (W Y : Term) (x : Nat) (hx : x < 830 ∨ (833 ≤ x ∧ x < 900) ∨ 906 ≤ x) (s : Term) :
    (StripOf W Y).subst x s = StripOf (W.subst x s) (Y.subst x s) := by
  have hx9 : x < 900 ∨ 906 ≤ x := by omega
  have hxe : x < 830 ∨ (832 ≤ x ∧ x < 900) ∨ 906 ≤ x := by omega
  simp only [StripOf, Form.or, Form.and, Form.ex, Form.subst, show (832 : Nat) ≠ x by omega, ↓reduceIte,
    allZero_subst _ x hx9, endsNonZero_subst _ x hxe, app_subst _ _ _ x hx9, Term.subst]

theorem stripOf_congr {Γ : List Form} {W1 Y1 W2 Y2 : Term}
    (hW1 : TermBelow 800 W1) (hY1 : TermBelow 800 Y1) (hW2 : TermBelow 800 W2) (hY2 : TermBelow 800 Y2)
    (eW : Prov Γ (.eq W1 W2)) (eY : Prov Γ (.eq Y1 Y2)) (h : Prov Γ (StripOf W1 Y1)) :
    Prov Γ (StripOf W2 Y2) := by
  have h1 : Prov Γ (StripOf W2 Y1) := by
    have hs := eqSubstCtx 906 W1 W2 (StripOf (.var 906) Y1)
      (safe_of_boundIn_below (stripOf_boundIn _ _) hW1) (safe_of_boundIn_below (stripOf_boundIn _ _) hW2) eW
      (by simpa [stripOf_subst _ _ 906 (Or.inr (Or.inr (by decide))), Term.subst,
            term_subst_of_not_free Y1 906 _ (termBelow_not_mem hY1 (by omega))] using h)
    simpa [stripOf_subst _ _ 906 (Or.inr (Or.inr (by decide))), Term.subst,
      term_subst_of_not_free Y1 906 _ (termBelow_not_mem hY1 (by omega))] using hs
  have hs := eqSubstCtx 906 Y1 Y2 (StripOf W2 (.var 906))
    (safe_of_boundIn_below (stripOf_boundIn _ _) hY1) (safe_of_boundIn_below (stripOf_boundIn _ _) hY2) eY
    (by simpa [stripOf_subst _ _ 906 (Or.inr (Or.inr (by decide))), Term.subst,
          term_subst_of_not_free W2 906 _ (termBelow_not_mem hW2 (by omega))] using h1)
  simpa [stripOf_subst _ _ 906 (Or.inr (Or.inr (by decide))), Term.subst,
    term_subst_of_not_free W2 906 _ (termBelow_not_mem hW2 (by omega))] using hs

theorem stripOf_allZero {Γ : List Form} {W : Term} (hZ : Prov Γ (AllZero W)) :
    Prov Γ (StripOf W .zero) :=
  orIL (andI hZ (eqRefl .zero))

theorem stripOf_intro_pos {Γ : List Form} {W Y rz : Term}
    (hW : TermBelow 800 W) (hY : TermBelow 800 Y) (hrz : TermBelow 800 rz)
    (hE : Prov Γ (EndsNonZero Y)) (hZ : Prov Γ (AllZero rz)) (hAp : Prov Γ (App Y rz W)) :
    Prov Γ (StripOf W Y) := by
  refine orIR (andI hE ?_)
  refine exI 832 rz _ (safe_of_boundIn_below (allBoundIn_and (allZero_boundIn _) (app_boundIn _ _ _)) hrz) ?_
  simp only [Form.and, Form.subst, allZero_subst _ 832 (Or.inl (by decide)), app_subst _ _ _ 832 (Or.inl (by decide)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free Y 832 rz (termBelow_not_mem hY (by omega)),
    term_subst_of_not_free W 832 rz (termBelow_not_mem hW (by omega))]
  exact andI hZ hAp

theorem stripOf_singleton_succ {Γ : List Form} {a : Term} (ha : TermBelow 800 a) :
    Prov Γ (StripOf (consT (.succ a) .zero) (consT (.succ a) .zero)) :=
  stripOf_intro_pos (termBelow_consT (termBelow_succ ha) tb0) (termBelow_consT (termBelow_succ ha) tb0) tb0
    (endsNonZero_singleton_succ ha) allZero_nil
    (app_nil_right (termBelow_consT (termBelow_succ ha) tb0) (isWord_cons (termBelow_succ ha) tb0 isWord_nil))

theorem stripOf_isWord {Γ : List Form} {W Y : Term} (hY : TermBelow 800 Y)
    (h : Prov Γ (StripOf W Y)) : Prov Γ (IsWord Y) :=
  orE h (isWord_congr (to900 tb0) (to900 hY) (eqSymm (andER assumeHead)) isWord_nil)
    (endsNonZero_isWord hY (andEL assumeHead))

theorem stripOf_total {Γ : List Form} (yV : Nat) {W : Term}
    (hyV : yV < 800) (hW : TermBelow 800 W) (hy_W : yV ∉ W.vars) (hIsW : Prov Γ (IsWord W)) :
    Prov Γ (.ex yV (StripOf W (.var yV))) := by
  have hCl : Prov [] (.all 700 (.imp (IsWord (.var 700)) (.ex 710 (StripOf (.var 700) (.var 710))))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    haveP hSp := splitTrailingZeros 720 721 722 723
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (tbv 700) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
    have hGNF : ∀ u, 720 ≤ u → u ≤ 724 → u ∉ (Form.ex 710 (StripOf (.var 700) (.var 710))).freeVars := fun u hlo hhi =>
      not_mem_freeVars_ex (Or.inr (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine orE hSp ?_ ?_
    · refine exI 710 .zero _ (safe_of_boundIn_below (stripOf_boundIn _ _) tb0) ?_
      simp only [stripOf_subst _ _ 710 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 710 by decide]
      exact stripOf_allZero assumeHead
    · have hFr : ∀ u, 720 ≤ u → u ≤ 723 → FreshInCtx u [
          .ex 720 (.ex 721 (.ex 722 (.ex 723 (.and (IsWord (.var 722)) (.and (RepZero (.var 720) (.var 723))
            (App (.var 722) (consT (.succ (.var 721)) (.var 723)) (.var 700))))))), IsWord (.var 700)] := fun u hlo hhi =>
        freshInCtx_cons (by
          intro hm; simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨⟨⟨⟨h1 | h2 | h3, h23⟩, h22⟩, h21⟩, h20⟩
          · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
          · rcases repZero_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h <;> omega
          · rcases app_freeVars _ _ _ u h3 with h | h | h
            · simp [Term.vars] at h; omega
            · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
            · simp [Term.vars] at h; omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine Stair28ToHardy.WormOpsPA.exE4 720 721 722 723 (hFr 720 (by omega) (by omega)) (hFr 721 (by omega) (by omega))
        (hFr 722 (by omega) (by omega)) (hFr 723 (by omega) (by omega))
        (hGNF 720 (by omega) (by omega)) (hGNF 721 (by omega) (by omega))
        (hGNF 722 (by omega) (by omega)) (hGNF 723 (by omega) (by omega)) assumeHead ?_
      haveP hExY := app_total 724 (by decide) (tbv 722) (termBelow_consT (termBelow_succ (tbv 721)) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (andEL assumeHead)
      refine exE 724
        (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))))))))))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
        (hGNF 724 (by omega) (by omega)) hExY ?_
      haveP hApW := app_assoc_rev (tbv 722) (termBelow_consT (termBelow_succ (tbv 721)) tb0) (tbv 723)
        (tbv 724) (termBelow_consT (termBelow_succ (tbv 721)) (tbv 723)) (tbv 700)
        assumeHead
        (app_cons (termBelow_succ (tbv 721)) tb0 (tbv 723) (tbv 723) (app_nil (tbv 723)))
        (andER (andER (weakHead assumeHead)))
      refine exI 710 (.var 724) _ (safe_of_boundIn_below (stripOf_boundIn _ _) (tbv 724)) ?_
      simp only [stripOf_subst _ _ 710 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 710 by decide]
      exact stripOf_intro_pos (tbv 700) (tbv 724) (tbv 723)
        (endsNonZero_intro (tbv 722) (tbv 721) (tbv 724) (andEL (weakHead assumeHead)) assumeHead)
        (allZero_of_repZero (tbv 720) (tbv 723) (andEL (andER (weakHead assumeHead)))) hApW
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910)) (.ex 911 (StripOf (.var 910) (.var 911))))) := by
    refine allI 910 (freshInCtx_nil _) (impI ?_)
    have e1 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (stripOf_boundIn _ _))))
      (by omega) hCl
    simp only [Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte,
      isWord_subst _ 700 (Or.inl (by decide)), stripOf_subst _ _ 700 (Or.inl (by decide)), Term.subst] at e1
    haveP hE710 := impE (ofDerives e1) assumeHead
    exact ex_rename_to (lo := 800) (hi := 906) 710 911 (stripOf_boundIn _ _) (Or.inl (by decide)) (by decide)
      (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (Or.inr (by decide)) hE710
  have hAtW := allE_below (lo := 800) (hi := 912) 910 W _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (stripOf_boundIn _ _))))
    hW (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), stripOf_subst _ _ 910 (Or.inr (Or.inr (by decide))), Term.subst] at hAtW
  have hR := ex_rename_to (lo := 800) (hi := 906) 911 yV (stripOf_boundIn _ _) (Or.inr (by decide)) (by omega)
    (stripOf_not_free hy_W (by simp [Term.vars]; omega)) (Or.inl hyV) (impE hAtW hIsW)
  simpa only [stripOf_subst _ _ 911 (Or.inr (Or.inr (by decide))), Term.subst, ↓reduceIte,
    term_subst_of_not_free W 911 (.var yV) (termBelow_not_mem hW (by omega))] using hR

theorem stripOf_unique {Γ : List Form} {W Y1 Y2 : Term}
    (hW : TermBelow 800 W) (hY1 : TermBelow 800 Y1) (hY2 : TermBelow 800 Y2)
    (h1 : Prov Γ (StripOf W Y1)) (h2 : Prov Γ (StripOf W Y2)) : Prov Γ (.eq Y1 Y2) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711
      (.imp (StripOf (.var 700) (.var 710)) (.imp (StripOf (.var 700) (.var 711)) (.eq (.var 710) (.var 711))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI ?_))))
    have hRen : ∀ {y u : Nat}, y < 800 → u < 800 → u ≠ y → u ≠ 700 →
        Prov [] (.imp (.ex 832 (.and (AllZero (.var 832)) (App (.var y) (.var 832) (.var 700))))
          (.ex u (.and (AllZero (.var u)) (App (.var y) (.var u) (.var 700))))) := fun {y u} hy hu huy hu0 => by
      refine impI ?_
      refine exE_as 832 u assumeHead (allBoundIn_and (allZero_boundIn _) (app_boundIn _ _ _)) hu
        (freshInCtx_cons (not_mem_freeVars_ex_self 832 _) (freshInCtx_nil _))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]; omega))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]; omega))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))) (freshInCtx_nil _))
        (not_mem_freeVars_ex_self _ _)
        (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]; omega))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
      simp only [Form.and, Form.subst, allZero_subst _ 832 (Or.inl (by decide)),
        app_subst _ _ _ 832 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show y ≠ 832 by omega, show (700 : Nat) ≠ 832 by decide]
      exact exI_self u _ assumeHead
    refine orE (weakHead assumeHead) ?_ ?_
    · refine orE (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead))) ?_
      haveP hEx := impE (ofDerives (hRen (y := 711) (u := 720) (by decide) (by decide) (by decide) (by decide))) (andER assumeHead)
      refine exE 720
        (freshInCtx_cons (not_mem_freeVars_and (endsNonZero_not_free (by simp [Term.vars]))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]))
              (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
          (freshInCtx_cons (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars])) (by simp [Form.freeVars, Term.vars]))
            (freshInCtx_cons (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))))
        (by simp [Form.freeVars, Term.vars]) hEx ?_
      haveP hZ := andEL (allZero_app_inv (tbv 711) (tbv 720) (tbv 700)
        (endsNonZero_isWord (tbv 711) (andEL (weakHead assumeHead))) (andER assumeHead) (andEL (weakHead (weakHead assumeHead))))
      exact botE (negE (endsNonZero_not_allZero (tbv 711) (andEL (weakHead assumeHead))) hZ)
    · refine orE (weakHead assumeHead) ?_ ?_
      · haveP hEx := impE (ofDerives (hRen (y := 710) (u := 720) (by decide) (by decide) (by decide) (by decide))) (andER (weakHead assumeHead))
        refine exE 720
          (freshInCtx_cons (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars])) (by simp [Form.freeVars, Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_and (endsNonZero_not_free (by simp [Term.vars]))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
              (freshInCtx_cons (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (freshInCtx_cons (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))))
          (by simp [Form.freeVars, Term.vars]) hEx ?_
        haveP hZ := andEL (allZero_app_inv (tbv 710) (tbv 720) (tbv 700)
          (endsNonZero_isWord (tbv 710) (andEL (weakHead (weakHead assumeHead)))) (andER assumeHead) (andEL (weakHead assumeHead)))
        exact botE (negE (endsNonZero_not_allZero (tbv 710) (andEL (weakHead (weakHead assumeHead)))) hZ)
      · -- Both positive: unpack rz1 (720), rz2 (721), p1/a1 (722, 723), p2/a2 (724, 725), rep1 (726), rep2 (727), rev W (728), rev p1 (729), rev p2 (730)
        let P1 := Form.and (EndsNonZero (.var 710)) (.ex 832 (.and (AllZero (.var 832)) (App (.var 710) (.var 832) (.var 700))))
        let P2 := Form.and (EndsNonZero (.var 711)) (.ex 832 (.and (AllZero (.var 832)) (App (.var 711) (.var 832) (.var 700))))
        let Δa := [P2, P1, StripOf (.var 700) (.var 711), StripOf (.var 700) (.var 710)]
        have hFrA : ∀ u, 720 ≤ u → u ≤ 730 → FreshInCtx u Δa := fun u hlo hhi =>
          freshInCtx_cons (not_mem_freeVars_and (endsNonZero_not_free (by simp [Term.vars]; omega))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]; omega))
                (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
            (freshInCtx_cons (not_mem_freeVars_and (endsNonZero_not_free (by simp [Term.vars]; omega))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]; omega))
                (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
              (freshInCtx_cons (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (freshInCtx_cons (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
        have hGNF : ∀ u, 720 ≤ u → u ≤ 730 → u ∉ (Form.eq (.var 710) (.var 711)).freeVars :=
          fun u _ _ => not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        refine exE 720 (hFrA 720 (by omega) (by omega)) (hGNF 720 (by omega) (by omega))
          (impE (ofDerives (hRen (y := 710) (u := 720) (by decide) (by decide) (by decide) (by decide))) (andER (weakHead assumeHead))) ?_
        have hFr1 : ∀ u, 721 ≤ u → u ≤ 730 → FreshInCtx u (Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :: Δa) := fun u hlo hhi =>
          freshInCtx_cons (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrA u (by omega) (by omega))
        refine exE 721 (hFr1 721 (by omega) (by omega)) (hGNF 721 (by omega) (by omega))
          (impE (ofDerives (hRen (y := 711) (u := 721) (by decide) (by decide) (by decide) (by decide))) (andER (weakHead assumeHead))) ?_
        have hFr2 : ∀ u, 722 ≤ u → u ≤ 730 → FreshInCtx u (Form.and (AllZero (.var 721)) (App (.var 711) (.var 721) (.var 700)) ::
            Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :: Δa) := fun u hlo hhi =>
          freshInCtx_cons (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr1 u (by omega) (by omega))
        refine endsNonZero_elim 722 723 (by decide) (by decide) (by decide) (tbv 710)
          (hFr2 722 (by omega) (by omega)) (hFr2 723 (by omega) (by omega))
          (hGNF 722 (by omega) (by omega)) (hGNF 723 (by omega) (by omega))
          (by simp [Term.vars]) (by simp [Term.vars]) (andEL (weakHead (weakHead (weakHead assumeHead)))) ?_
        have hFr3 : ∀ u, 724 ≤ u → u ≤ 730 → FreshInCtx u (Form.and (IsWord (.var 722)) (App (.var 722) (consT (.succ (.var 723)) .zero) (.var 710)) ::
            Form.and (AllZero (.var 721)) (App (.var 711) (.var 721) (.var 700)) ::
            Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :: Δa) := fun u hlo hhi =>
          freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
            (hFr2 u (by omega) (by omega))
        refine endsNonZero_elim 724 725 (by decide) (by decide) (by decide) (tbv 711)
          (hFr3 724 (by omega) (by omega)) (hFr3 725 (by omega) (by omega))
          (hGNF 724 (by omega) (by omega)) (hGNF 725 (by omega) (by omega))
          (by simp [Term.vars]) (by simp [Term.vars]) (andEL (weakHead (weakHead (weakHead assumeHead)))) ?_
        have hFr4 : ∀ u, 726 ≤ u → u ≤ 730 → FreshInCtx u (Form.and (IsWord (.var 724)) (App (.var 724) (consT (.succ (.var 725)) .zero) (.var 711)) ::
            Form.and (IsWord (.var 722)) (App (.var 722) (consT (.succ (.var 723)) .zero) (.var 710)) ::
            Form.and (AllZero (.var 721)) (App (.var 711) (.var 721) (.var 700)) ::
            Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :: Δa) := fun u hlo hhi =>
          freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
            (hFr3 u (by omega) (by omega))
        haveP hRZ1 := allZero_to_repZero 726 (by decide) (tbv 720) (by simp [Term.vars])
          (allZero_isWord (tbv 720) (andEL (weakHead (weakHead (weakHead assumeHead)))))
          (andEL (weakHead (weakHead (weakHead assumeHead))))
        refine exE 726 (hFr4 726 (by omega) (by omega)) (hGNF 726 (by omega) (by omega)) hRZ1 ?_
        have hFr5 : ∀ u, 727 ≤ u → u ≤ 730 → FreshInCtx u (RepZero (.var 726) (.var 720) ::
            Form.and (IsWord (.var 724)) (App (.var 724) (consT (.succ (.var 725)) .zero) (.var 711)) ::
            Form.and (IsWord (.var 722)) (App (.var 722) (consT (.succ (.var 723)) .zero) (.var 710)) ::
            Form.and (AllZero (.var 721)) (App (.var 711) (.var 721) (.var 700)) ::
            Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :: Δa) := fun u hlo hhi =>
          freshInCtx_cons (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr4 u (by omega) (by omega))
        haveP hRZ2 := allZero_to_repZero 727 (by decide) (tbv 721) (by simp [Term.vars])
          (allZero_isWord (tbv 721) (andEL (weakHead (weakHead (weakHead assumeHead)))))
          (andEL (weakHead (weakHead (weakHead assumeHead))))
        refine exE 727 (hFr5 727 (by omega) (by omega)) (hGNF 727 (by omega) (by omega)) hRZ2 ?_
        have hFr6 : ∀ u, 728 ≤ u → u ≤ 730 → FreshInCtx u (RepZero (.var 727) (.var 721) ::
            RepZero (.var 726) (.var 720) ::
            Form.and (IsWord (.var 724)) (App (.var 724) (consT (.succ (.var 725)) .zero) (.var 711)) ::
            Form.and (IsWord (.var 722)) (App (.var 722) (consT (.succ (.var 723)) .zero) (.var 710)) ::
            Form.and (AllZero (.var 721)) (App (.var 711) (.var 721) (.var 700)) ::
            Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :: Δa) := fun u hlo hhi =>
          freshInCtx_cons (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr5 u (by omega) (by omega))
        haveP hWrz1 := repZero_isWord (tbv 726) (tbv 720) (weakHead assumeHead)
        haveP hWY1 := app_isWord (tbv 722) (termBelow_consT (termBelow_succ (tbv 723)) tb0) (tbv 710)
          (andEL (weakHead (weakHead (weakHead assumeHead)))) (isWord_cons (termBelow_succ (tbv 723)) tb0 isWord_nil)
          (andER (weakHead (weakHead (weakHead assumeHead))))
        haveP hWW := app_isWord (tbv 710) (tbv 720) (tbv 700) hWY1 hWrz1
          (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        refine exE 728 (hFr6 728 (by omega) (by omega)) (hGNF 728 (by omega) (by omega))
          (rev_total 728 (by decide) (tbv 700) (by simp [Term.vars]) hWW) ?_
        have hFr7 : ∀ u, 729 ≤ u → u ≤ 730 → FreshInCtx u (Rev (.var 700) (.var 728) ::
            RepZero (.var 727) (.var 721) :: RepZero (.var 726) (.var 720) ::
            Form.and (IsWord (.var 724)) (App (.var 724) (consT (.succ (.var 725)) .zero) (.var 711)) ::
            Form.and (IsWord (.var 722)) (App (.var 722) (consT (.succ (.var 723)) .zero) (.var 710)) ::
            Form.and (AllZero (.var 721)) (App (.var 711) (.var 721) (.var 700)) ::
            Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :: Δa) := fun u hlo hhi =>
          freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr6 u (by omega) (by omega))
        refine exE 729 (hFr7 729 (by omega) (by omega)) (hGNF 729 (by omega) (by omega))
          (rev_total 729 (by decide) (tbv 722) (by simp [Term.vars]) (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
        haveP hExRp2 := rev_total 730 (by decide) (tbv 724) (by simp [Term.vars])
          (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        refine exE 730 (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr7 730 (by omega) (by omega)))
          (hGNF 730 (by omega) (by omega)) hExRp2 ?_
        haveP hRp2 : Rev (.var 724) (.var 730) := assumeHead
        haveP hRp1 : Rev (.var 722) (.var 729) := weakHead assumeHead
        haveP hRW : Rev (.var 700) (.var 728) := weakHead (weakHead assumeHead)
        haveP hRep2 : RepZero (.var 727) (.var 721) := weakHead (weakHead (weakHead assumeHead))
        haveP hRep1 : RepZero (.var 726) (.var 720) := weakHead (weakHead (weakHead (weakHead assumeHead)))
        haveP hP2h : Form.and (IsWord (.var 724)) (App (.var 724) (consT (.succ (.var 725)) .zero) (.var 711)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hP1h : Form.and (IsWord (.var 722)) (App (.var 722) (consT (.succ (.var 723)) .zero) (.var 710)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        haveP hZ2h : Form.and (AllZero (.var 721)) (App (.var 711) (.var 721) (.var 700)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        haveP hZ1h : Form.and (AllZero (.var 720)) (App (.var 710) (.var 720) (.var 700)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hRevY1 := rev_snoc (tbv 722) (termBelow_succ (tbv 723)) (tbv 710) (tbv 729) (andEL hP1h) (andER hP1h) hRp1
        haveP hRevY2 := rev_snoc (tbv 724) (termBelow_succ (tbv 725)) (tbv 711) (tbv 730) (andEL hP2h) (andER hP2h) hRp2
        haveP hWrz1' := repZero_isWord (tbv 726) (tbv 720) hRep1
        haveP hWrz2' := repZero_isWord (tbv 727) (tbv 721) hRep2
        haveP hWY1' := app_isWord (tbv 722) (termBelow_consT (termBelow_succ (tbv 723)) tb0) (tbv 710)
          (andEL hP1h) (isWord_cons (termBelow_succ (tbv 723)) tb0 isWord_nil) (andER hP1h)
        haveP hWY2' := app_isWord (tbv 724) (termBelow_consT (termBelow_succ (tbv 725)) tb0) (tbv 711)
          (andEL hP2h) (isWord_cons (termBelow_succ (tbv 725)) tb0 isWord_nil) (andER hP2h)
        haveP hAp1 := rev_app_inv (tbv 710) (tbv 720) (tbv 700)
          (termBelow_consT (termBelow_succ (tbv 723)) (tbv 729)) (tbv 720) (tbv 728)
          hWY1' hWrz1' (andER hZ1h) hRevY1 (repZero_rev (tbv 726) (tbv 720) hRep1) hRW
        haveP hAp2 := rev_app_inv (tbv 711) (tbv 721) (tbv 700)
          (termBelow_consT (termBelow_succ (tbv 725)) (tbv 730)) (tbv 721) (tbv 728)
          hWY2' hWrz2' (andER hZ2h) hRevY2 (repZero_rev (tbv 727) (tbv 721) hRep2) hRW
        haveP hUniq := allZero_prefix_unique (tbv 720) (tbv 721) (tbv 723) (tbv 725) (tbv 729) (tbv 730) (tbv 728)
          hWrz1' hWrz2' (andEL hZ1h) (andEL hZ2h) hAp1 hAp2
        haveP hAp2' := app_congr (to900v 711) (to900v 721) (to900v 700) (to900v 711) (to900v 720) (to900v 700)
          (eqRefl _) (eqSymm (andEL hUniq)) (eqRefl _) (andER hZ2h)
        exact app_cancel_right (tbv 710) (tbv 711) (tbv 720) (tbv 700) hWrz1' (andER hZ1h) hAp2'
  have hI := inst_closed_fn3 (Γ := Γ) (fun w' y1' y2' =>
      .imp (StripOf w' y1') (.imp (StripOf w' y2') (.eq y1' y2')))
    (fun _ _ _ => allBoundIn_imp (stripOf_boundIn _ _) (allBoundIn_imp (stripOf_boundIn _ _) (allBoundIn_eq _ _ _ _)))
    (fun _ _ _ x hx _ => by
      have hxs : x < 830 ∨ (833 ≤ x ∧ x < 900) ∨ 906 ≤ x := by omega
      simp only [Form.subst, stripOf_subst _ _ x hxs])
    hW hY1 hY2 hCl
  exact impE (impE hI h1) h2

/-! ## 2. `IncrWorm(w, out)` and Zero-Free Word Splitting -/

/-- Entrywise increment of a worm: `[] ↦ []`, `a :: xs ↦ (a+1) :: incr xs`. -/
def incrWormBody : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT .zero .zero)))
      (.ex 800 (.ex 801 (.ex 802
        (.and (.pure (.eq (.var hornV) (pairT (consT (.var 800) (.var 801)) (consT (.succ (.var 800)) (.var 802)))))
              (.req (pairT (.var 801) (.var 802)))))))

theorem incrWormBody_valid : incrWormBody.Valid [] := by
  refine ⟨Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT vars_in_bound_zero vars_in_bound_zero),
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
        (vars_in_bound_consT (vars_in_bound_succ (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_pairT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))

def IncrWorm (w out : Term) : Form := hornDerivable incrWormBody (pairT w out)

theorem incrWorm_boundIn (w out : Term) : AllBoundIn 800 906 (IncrWorm w out) :=
  hornDerivable_boundIn incrWormBody_valid _

theorem incrWorm_freeVars (w out : Term) (z : Nat) (h : z ∈ (IncrWorm w out).freeVars) :
    z ∈ w.vars ∨ z ∈ out.vars :=
  (pairT_vars w out z).mp (hornDerivable_freeVars incrWormBody_valid _ z h)

theorem incrWorm_not_free {w out : Term} {z : Nat} (h1 : z ∉ w.vars) (h2 : z ∉ out.vars) :
    z ∉ (IncrWorm w out).freeVars := fun hm => (incrWorm_freeVars w out z hm).elim h1 h2

theorem incrWorm_subst (w out : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (IncrWorm w out).subst x s = IncrWorm (w.subst x s) (out.subst x s) := by
  simpa only [IncrWorm, PAKit.Code.pairT_subst] using hornDerivable_subst incrWormBody_valid (pairT w out) hx s

theorem incrWorm_eval_subst (t : Term) :
    (incrWormBody.eval (hornDerivable incrWormBody)).subst hornV t =
    .or (.eq t (pairT .zero .zero))
        (.ex 800 (.ex 801 (.ex 802
          (.and (.eq t (pairT (consT (.var 800) (.var 801)) (consT (.succ (.var 800)) (.var 802))))
                (IncrWorm (.var 801) (.var 802)))))) := by
  change (Form.or (.eq (.var hornV) (pairT .zero .zero))
    (.ex 800 (.ex 801 (.ex 802
      (.and (.eq (.var hornV) (pairT (consT (.var 800) (.var 801)) (consT (.succ (.var 800)) (.var 802))))
            (IncrWorm (.var 801) (.var 802))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show (800 : Nat) ≠ hornV by decide, show (801 : Nat) ≠ hornV by decide, show (802 : Nat) ≠ hornV by decide,
    ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, incrWorm_subst _ _ hornV (Or.inl (by decide)), Term.subst]

theorem incrWorm_congr {Γ : List Form} {w1 o1 w2 o2 : Term}
    (hw1 : TermOutside 900 906 w1) (ho1 : TermOutside 900 906 o1)
    (hw2 : TermOutside 900 906 w2) (ho2 : TermOutside 900 906 o2)
    (ew : Prov Γ (.eq w1 w2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (IncrWorm w1 o1)) : Prov Γ (IncrWorm w2 o2) :=
  hornDerivable_congr_any incrWormBody_valid (WormOpsPA.termOutside_pairT hw1 ho1) (WormOpsPA.termOutside_pairT hw2 ho2)
    (pair_congr ew eo) h

theorem incrWorm_nil {Γ : List Form} : Prov Γ (IncrWorm .zero .zero) := by
  refine horn_intro incrWormBody_valid (termBelow_pairT tb0 tb0) ?_
  rw [incrWorm_eval_subst]; exact orIL (eqRefl _)

theorem incrWorm_cons {Γ : List Form} {a xs ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (h : Prov Γ (IncrWorm xs ys)) :
    Prov Γ (IncrWorm (consT a xs) (consT (.succ a) ys)) := by
  refine horn_intro incrWormBody_valid (termBelow_pairT (termBelow_consT ha hxs) (termBelow_consT (termBelow_succ ha) hys)) ?_
  rw [incrWorm_eval_subst]; refine orIR ?_
  refine exI_below 800 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (incrWorm_boundIn _ _)))) ha ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide,
    ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, incrWorm_subst _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 800 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free xs 800 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 800 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 801 xs _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (incrWorm_boundIn _ _))) hxs ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst,
    incrWorm_subst _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 801 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free xs 801 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 801 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 802 ys _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (incrWorm_boundIn _ _)) hys ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst,
    incrWorm_subst _ _ 802 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 802 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free xs 802 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 802 _ (termBelow_not_mem hys (by omega))]
  exact andI (eqRefl _) h

theorem incrWorm_elim_nil {Γ : List Form} {out : Term} (ho : TermBelow 800 out)
    (h : Prov Γ (IncrWorm .zero out)) : Prov Γ (.eq out .zero) := by
  have hCl : Prov [] (.all 700 (.imp (IncrWorm .zero (.var 700)) (.eq (.var 700) .zero))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    haveP hE := horn_elim incrWormBody_valid (termBelow_pairT tb0 (tbv 700)) assumeHead
    rw [incrWorm_eval_subst] at hE
    refine orE hE (andER (pair_inj assumeHead)) ?_
    refine exE3 800 801 802
      (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
      (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars]) assumeHead ?_
    exact botE (negE (cons_ne_zero (.var 800) (.var 801)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
  exact impE (inst_closed_fn1 (fun o => .imp (IncrWorm .zero o) (.eq o .zero))
    (fun _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_eq _ _ _ _))
    (fun _ x hx _ => by simp only [Form.subst, incrWorm_subst _ _ x (hx.imp (by omega) id), Term.subst]) ho hCl) h

theorem incrWorm_elim_cons {Γ : List Form} (yV : Nat) {a xs out : Term}
    (hyV : yV < 800) (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (ho : TermBelow 800 out)
    (hy_a : yV ∉ a.vars) (hy_xs : yV ∉ xs.vars) (hy_o : yV ∉ out.vars)
    (h : Prov Γ (IncrWorm (consT a xs) out)) :
    Prov Γ (.ex yV (.and (.eq out (consT (.succ a) (.var yV))) (IncrWorm xs (.var yV)))) := by
  let body (a' xs' o' y' : Term) : Form := .and (.eq o' (consT (.succ a') y')) (IncrWorm xs' y')
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.imp (IncrWorm (consT (.var 700) (.var 710)) (.var 711))
      (.ex 720 (body (.var 700) (.var 710) (.var 711) (.var 720))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI ?_)))
    haveP hE := horn_elim incrWormBody_valid (termBelow_pairT (termBelow_consT (tbv 700) (tbv 710)) (tbv 711)) assumeHead
    rw [incrWorm_eval_subst] at hE
    refine orE hE (botE (negE (cons_ne_zero (.var 700) (.var 710)) (andEL (pair_inj assumeHead)))) ?_
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u [
        .ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consT (.var 700) (.var 710)) (.var 711))
          (pairT (consT (.var 800) (.var 801)) (consT (.succ (.var 800)) (.var 802)))) (IncrWorm (.var 801) (.var 802))))),
        IncrWorm (consT (.var 700) (.var 710)) (.var 711)] := fun u hlo hhi =>
      freshInCtx_cons (by
        intro hm; simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨⟨h1 | h2, h802⟩, h801⟩, h800⟩
        · rcases h1 with h | h
          · rcases (pairT_vars _ _ u).mp h with h | h
            · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
            · simp [Term.vars] at h; omega
          · rcases (pairT_vars _ _ u).mp h with h | h
            · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
            · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
        · rcases incrWorm_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h <;> omega)
        (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ (Form.ex 720 (body (.var 700) (.var 710) (.var 711) (.var 720))).freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
    refine exE3 800 801 802
      (hFr 800 (by omega) (by omega)) (hFr 801 (by omega) (by omega)) (hFr 802 (by omega) (by omega))
      (hGNF 800 (by omega) (by omega)) (hGNF 801 (by omega) (by omega)) (hGNF 802 (by omega) (by omega)) assumeHead ?_
    haveP hp := pair_inj (andEL assumeHead)
    haveP hc := cons_inj (andEL hp)
    haveP hO := eqTrans (andER hp) (cons_congr (congrSucc (eqSymm (andEL hc))) (eqRefl _))
    haveP hI := incrWorm_congr (to900v 801) (to900v 802) (to900v 710) (to900v 802)
      (eqSymm (andER hc)) (eqRefl _) (andER assumeHead)
    refine exE 620
      (freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
          (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
          (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
              (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
            (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
          (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (freshInCtx_nil _))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
        (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))))
      (ex_alias_intro 620 (.var 802) (by simp [Term.vars])) ?_
    refine exI_below 720 (.var 620) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (incrWorm_boundIn _ _)) (tbv 620) ?_
    simp only [body, Form.and, Form.subst, incrWorm_subst _ _ 720 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ 720 by decide, show (710 : Nat) ≠ 720 by decide, show (711 : Nat) ≠ 720 by decide]
    exact andI (eqTrans (weakHead hO) (cons_congr (eqRefl _) (eqSymm assumeHead)))
      (incrWorm_congr (to900v 710) (to900v 802) (to900v 710) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead hI))
  exact inst_closed_ex_fn3 (fun a' xs' o' => IncrWorm (consT a' xs') o') body
    (fun _ _ _ => incrWorm_boundIn _ _)
    (fun _ _ _ _ => allBoundIn_and (allBoundIn_eq _ _ _ _) (incrWorm_boundIn _ _))
    (fun _ _ _ v hv _ => by simp only [incrWorm_subst _ _ v (hv.imp (by omega) id), consT_subst])
    (fun _ _ _ _ v hv _ => by simp only [body, Form.and, Form.subst, incrWorm_subst _ _ v (hv.imp (by omega) id), consT_subst, Term.subst])
    (fun a' xs' o' y' z hz => by
      simp only [body, Form.and, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2
      · rcases h1 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases (pairT_vars a'.succ y' z).mp h with h | h
          · exact Or.inl (by simpa [Term.vars] using h)
          · exact Or.inr (Or.inr (Or.inr h))
      · rcases incrWorm_freeVars _ _ z h2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
    yV hyV ha hxs ho hy_a hy_xs hy_o hCl h

theorem incrWorm_total {Γ : List Form} (yV : Nat) {w : Term}
    (hyV : yV < 800) (hw : TermBelow 800 w) (hy_w : yV ∉ w.vars) (hW : Prov Γ (IsWord w)) :
    Prov Γ (.ex yV (IncrWorm w (.var yV))) := by
  have hCl : Prov [] (.all 700 (.imp (IsWord (.var 700)) (.ex 720 (IncrWorm (.var 700) (.var 720))))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    haveP h820 := word_ind_fn0 (fun x => .ex 820 (IncrWorm x (.var 820)))
      (fun _ => allBoundIn_ex (by omega) (by omega) (incrWorm_boundIn _ _))
      (fun _ z hz => by
        simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
        rcases incrWorm_freeVars _ _ z hz.1 with h | h; exact h; simp [Term.vars] at h; omega)
      (fun _ v hv _ => by
        have hne820 : (820 : Nat) ≠ v := by omega
        simp only [Form.ex, Form.subst, hne820, ↓reduceIte,
          incrWorm_subst _ _ v (hv.imp (by omega) id), Term.subst]) ?_ ?_ (tbv 700) assumeHead
    · refine exE 820 (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))
        (not_mem_freeVars_ex (Or.inr (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))) h820 ?_
      refine exE 620 (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
        (not_mem_freeVars_ex (Or.inr (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (ex_alias_intro 620 (.var 820) (by simp [Term.vars])) ?_
      refine exI_below 720 (.var 620) _ (incrWorm_boundIn _ _) (tbv 620) ?_
      simp only [incrWorm_subst _ _ 720 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 720 by decide]
      exact incrWorm_congr (to900v 700) (to900v 820) (to900v 700) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    · refine exI_below 820 .zero _ (incrWorm_boundIn _ _) tb0 ?_
      simp only [incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte]; exact incrWorm_nil
    · refine exE 820 (freshInCtx_cons (not_mem_freeVars_ex_self 820 _)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
        (not_mem_freeVars_ex_self 820 _) assumeHead ?_
      refine exE 620 (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
        (not_mem_freeVars_ex (Or.inr (incrWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
        (ex_alias_intro 620 (.var 820) (by simp [Term.vars])) ?_
      refine exI_below 820 (consT (.succ (.var 702)) (.var 620)) _ (incrWorm_boundIn _ _)
        (termBelow_consT (termBelow_succ (tbv 702)) (tbv 620)) ?_
      simp only [incrWorm_subst _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
        show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide]
      exact incrWorm_cons (tbv 702) (tbv 703) (tbv 620)
        (incrWorm_congr (to900v 703) (to900v 820) (to900v 703) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact inst_closed_ex_fn1 IsWord IncrWorm isWord_boundIn incrWorm_boundIn
    (fun _ v hv _ => isWord_subst _ v (hv.imp (by omega) id) _)
    (fun _ _ v hv _ => incrWorm_subst _ _ v (hv.imp (by omega) id) _)
    incrWorm_freeVars yV hyV hw hy_w hCl hW

theorem incrWorm_unique {Γ : List Form} {w o1 o2 : Term}
    (hw : TermBelow 800 w) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hW : Prov Γ (IsWord w)) (h1 : Prov Γ (IncrWorm w o1)) (h2 : Prov Γ (IncrWorm w o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (w' o1' o2' : Term) : Form := .imp (IncrWorm w' o1') (.imp (IncrWorm w' o2') (.eq o1' o2'))
  have hR := word_ind_fn2 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_eq _ _ _ _)))
    (fun _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | h
      · rcases incrWorm_freeVars _ _ z h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rcases incrWorm_freeVars _ _ z h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
      · rcases h with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
    (fun _ _ _ v hv _ => by
      simp only [F, Form.subst, incrWorm_subst _ _ v (hv.imp (by omega) id)])
    (impI (impI (eqTrans (incrWorm_elim_nil (tbv 710) (weakHead assumeHead)) (eqSymm (incrWorm_elim_nil (tbv 711) assumeHead)))))
    (by
      refine impI (impI ?_)
      haveP hE1 := incrWorm_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      have hFr : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u [IncrWorm (consT (.var 702) (.var 703)) (.var 711),
          IncrWorm (consT (.var 702) (.var 703)) (.var 710),
          .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)] := fun u hlo hhi =>
        freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by
              intro hm; simp only [F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨h | h | h, _⟩, _⟩
              · rcases incrWorm_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
              · rcases incrWorm_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
              · rcases h with h | h <;> simp [Term.vars] at h <;> omega)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      refine exE 620 (hFr 620 (by omega) (by omega)) (by simp [Form.freeVars, Term.vars]) hE1 ?_
      haveP hE2 := incrWorm_elim_cons 621 (by decide) (tbv 702) (tbv 703) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      refine exE 621
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 621 (by omega) (by omega)))
        (by simp [Form.freeVars, Term.vars]) hE2 ?_
      haveP hIH := inst_all_fn2 (F (.var 703))
        (fun _ _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_eq _ _ _ _)))
        (fun z hz => by
          simp only [F, Form.freeVars, List.mem_append] at hz
          rcases hz with h | h | h
          · rcases incrWorm_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega
          · rcases incrWorm_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega
          · rcases h with h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv _ => by simp only [F, Form.subst, incrWorm_subst _ _ v (hv.imp (by omega) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 620) (tbv 621) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      haveP hEqY := impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)
      exact eqTrans (andEL (weakHead assumeHead)) (eqTrans (cons_congr (eqRefl _) hEqY) (eqSymm (andEL assumeHead))))
    hw ho1 ho2 hW
  exact impE (impE hR h1) h2

theorem incrWorm_isWord_and_allGt0 {Γ : List Form} {w out : Term}
    (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord w)) (h : Prov Γ (IncrWorm w out)) :
    Prov Γ (.and (IsWord out) (AllGt .zero out)) := by
  let F (w' o' : Term) : Form := .imp (IncrWorm w' o') (.and (IsWord o') (AllGt .zero o'))
  have hR := word_ind_fn1 (Γ := Γ) F
    (fun _ _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_and (isWord_boundIn _) (allGt_boundIn _ _)))
    (fun _ _ z hz => by
      simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | h
      · exact incrWorm_freeVars _ _ z h
      · exact Or.inr (isWord_freeVars _ z h)
      · rcases allGt_freeVars _ _ z h with h | h; simp [Term.vars] at h; exact Or.inr h)
    (fun _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [F, Form.and, Form.subst, incrWorm_subst _ _ v hv9, isWord_subst _ v hv9, allGt_subst _ _ v hv9, Term.subst])
    (impI (andI (isWord_congr (to900 tb0) (to900v 710) (eqSymm (incrWorm_elim_nil (tbv 710) assumeHead)) isWord_nil)
      (allGt_congr (to900 tb0) (to900 tb0) (to900 tb0) (to900v 710) (eqRefl _) (eqSymm (incrWorm_elim_nil (tbv 710) assumeHead)) (allGt_nil tb0))))
    (by
      refine impI ?_
      haveP hE := incrWorm_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      refine exE 620
        (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (by
            intro hm; simp only [F, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
            rcases hm with ⟨h | h | h, _⟩
            · rcases incrWorm_freeVars _ _ 620 h with h | h <;> simp [Term.vars] at h
            · have := isWord_freeVars _ 620 h; simp [Term.vars] at this
            · rcases allGt_freeVars _ _ 620 h with h | h <;> simp [Term.vars] at h)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))) hE ?_
      haveP hIH := inst_all_fn1 (F (.var 703))
        (fun _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_and (isWord_boundIn _) (allGt_boundIn _ _)))
        (fun _ v hv _ => by
          have hv9 : v < 900 ∨ 906 ≤ v := by omega
          simp only [F, Form.and, Form.subst, incrWorm_subst _ _ v hv9, isWord_subst _ v hv9, allGt_subst _ _ v hv9,
            Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 620) (weakHead (weakHead assumeHead))
      haveP hR := impE hIH (andER assumeHead)
      exact andI
        (isWord_congr (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 620))) (to900v 710)
          (eqSymm (andEL assumeHead)) (isWord_cons (termBelow_succ (tbv 702)) (tbv 620) (andEL hR)))
        (allGt_congr (to900 tb0) (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 620))) (to900 tb0) (to900v 710)
          (eqRefl _) (eqSymm (andEL assumeHead)) (allGt_cons tb0 (termBelow_succ (tbv 702)) (tbv 620) (zeroLtSucc (.var 702)) (andER hR))))
    hw ho hW
  exact impE hR h

theorem incrWorm_isWord {Γ : List Form} {w out : Term}
    (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord w)) (h : Prov Γ (IncrWorm w out)) : Prov Γ (IsWord out) :=
  andEL (incrWorm_isWord_and_allGt0 hw ho hW h)

theorem incrWorm_allGt0 {Γ : List Form} {w out : Term}
    (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord w)) (h : Prov Γ (IncrWorm w out)) : Prov Γ (AllGt .zero out) :=
  andER (incrWorm_isWord_and_allGt0 hw ho hW h)

theorem incrWorm_zero_iff {Γ : List Form} {w out : Term}
    (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord w)) (h : Prov Γ (IncrWorm w out)) :
    Prov Γ (.iff (.eq w .zero) (.eq out .zero)) := by
  refine iffI ?_ ?_
  · exact incrWorm_elim_nil ho (incrWorm_congr (to900 hw) (to900 ho) (to900 tb0) (to900 ho) assumeHead (eqRefl _) (weakHead h))
  · refine byContra ?_
    have hCl : Prov [] (.all 700 (.all 710 (.imp (IsWord (.var 700)) (.imp (IncrWorm (.var 700) (.var 710))
        (.imp (.eq (.var 710) .zero) (.eq (.var 700) .zero)))))) := by
      refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI (impI ?_))))
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
        (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars]) (weakHead (weakHead assumeHead)) assumeHead ?_
      haveP hE := incrWorm_elim_cons 622 (by decide) (tbv 620) (tbv 621) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (incrWorm_congr (to900v 700) (to900v 710) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 710)
          (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))
      refine exE 622
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (by simp [Form.freeVars, Term.vars]) hE ?_
      exact botE (negE (cons_ne_zero (.succ (.var 620)) (.var 622)) (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead))))
    have hI := inst_closed_fn2 (Γ := Γ) (fun w' o' => .imp (IsWord w') (.imp (IncrWorm w' o') (.imp (.eq o' .zero) (.eq w' .zero))))
      (fun _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))
      (fun _ _ v hv _ => by
        have hv9 : v < 900 ∨ 906 ≤ v := by omega
        simp only [Form.subst, isWord_subst _ v hv9, incrWorm_subst _ _ v hv9, Term.subst]) hw ho hCl
    exact negE assumeHead (impE (impE (impE (weakHead (weakHead hI)) (weakHead (weakHead hW))) (weakHead (weakHead h))) (weakHead assumeHead))

theorem incrWorm_app_intro {Γ : List Form} {u v w u' v' w' : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hu' : TermBelow 800 u') (hv' : TermBelow 800 v') (hw' : TermBelow 800 w')
    (hWu : Prov Γ (IsWord u)) (hAp : Prov Γ (App u v w))
    (hIu : Prov Γ (IncrWorm u u')) (hIv : Prov Γ (IncrWorm v v')) (hAp' : Prov Γ (App u' v' w')) :
    Prov Γ (IncrWorm w w') := by
  let F (u_ v_ w_ u'_ v'_ w'_ : Term) : Form :=
    .imp (App u_ v_ w_) (.imp (IncrWorm u_ u'_) (.imp (IncrWorm v_ v'_) (.imp (App u'_ v'_ w'_) (IncrWorm w_ w'_))))
  let P (u_ : Term) : Form :=
    .all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F u_ (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))
  have hFB : ∀ u_ v_ w_ u'_ v'_ w'_, AllBoundIn 800 906 (F u_ v_ w_ u'_ v'_ w'_) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (incrWorm_boundIn _ _)
      (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _) (incrWorm_boundIn _ _))))
  have hFSub : ∀ u_ v_ w_ u'_ v'_ w'_ x, (x < 900 ∨ 906 ≤ x) → ∀ s,
      (F u_ v_ w_ u'_ v'_ w'_).subst x s =
      F (u_.subst x s) (v_.subst x s) (w_.subst x s) (u'_.subst x s) (v'_.subst x s) (w'_.subst x s) :=
    fun _ _ _ _ _ _ x hx _ => by simp only [F, Form.subst, app_subst _ _ _ x hx, incrWorm_subst _ _ x hx]
  have hPsub : ∀ s, (P (.var 700)).subst 700 s = P s := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, show (714 : Nat) ≠ 700 by decide,
      ↓reduceIte, hFSub _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hWInd : Prov [] (.all 700 (.imp (IsWord (.var 700)) (P (.var 700)))) := by
    refine word_ind (P (.var 700)) (ctxBelow_nil 700)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _ _)))))))
      (fun z hz => by
        simp only [P, F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
        rcases hz with ⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5, _⟩, _⟩, _⟩, _⟩, _⟩
        · rcases app_freeVars _ _ _ z h1 with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases incrWorm_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h <;> omega
        · rcases incrWorm_freeVars _ _ z h3 with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ z h4 with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases incrWorm_freeVars _ _ z h5 with h | h <;> simp [Term.vars] at h <;> omega) ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
        (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))))
      haveP hW_eq := app_elim_nil (tbv 710) (tbv 711) (weakHead (weakHead (weakHead assumeHead)))
      haveP hU' := incrWorm_elim_nil (tbv 712) (weakHead (weakHead assumeHead))
      haveP hW'_eq := app_elim_nil (tbv 713) (tbv 714)
        (app_congr (to900v 712) (to900v 713) (to900v 714) (to900 tb0) (to900v 713) (to900v 714)
          hU' (eqRefl _) (eqRefl _) assumeHead)
      exact incrWorm_congr (to900v 710) (to900v 713) (to900v 711) (to900v 714)
        (eqSymm hW_eq) (eqSymm hW'_eq) (weakHead assumeHead)
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFrIH : ∀ z, (710 ≤ z ∧ z ≤ 714) ∨ (620 ≤ z ∧ z ≤ 622) →
          FreshInCtx z [P (.var 703), IsWord (.var 703)] := fun z hz =>
        freshInCtx_cons (by
          intro hm; simp only [P, F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩
          · rcases app_freeVars _ _ _ z h1 with h | h | h <;> simp [Term.vars] at h <;> omega
          · rcases incrWorm_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h <;> omega
          · rcases incrWorm_freeVars _ _ z h3 with h | h <;> simp [Term.vars] at h <;> omega
          · rcases app_freeVars _ _ _ z h4 with h | h | h <;> simp [Term.vars] at h <;> omega
          · rcases incrWorm_freeVars _ _ z h5 with h | h <;> simp [Term.vars] at h <;> omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrIH 710 (Or.inl (by omega))) (allI 711 (hFrIH 711 (Or.inl (by omega)))
        (allI 712 (hFrIH 712 (Or.inl (by omega))) (allI 713 (hFrIH 713 (Or.inl (by omega)))
          (allI 714 (hFrIH 714 (Or.inl (by omega))) (impI (impI (impI (impI ?_))))))))
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 622 → FreshInCtx z [App (.var 712) (.var 713) (.var 714),
          IncrWorm (.var 710) (.var 713), IncrWorm (consT (.var 702) (.var 703)) (.var 712),
          App (consT (.var 702) (.var 703)) (.var 710) (.var 711), P (.var 703), IsWord (.var 703)] := fun z hlo hhi =>
        freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (hFrIH z (Or.inr (by omega))))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 622 → z ∉ (IncrWorm (.var 711) (.var 714)).freeVars := fun z _ _ =>
        incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      haveP hExW := app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead (weakHead assumeHead)))
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) hExW ?_
      haveP hExU' := incrWorm_elim_cons 621 (by decide) (tbv 702) (tbv 703) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead)))
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr0 621 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) hExU' ?_
      haveP hExW' := app_elim_cons 622 (by decide) (termBelow_succ (tbv 702)) (tbv 621) (tbv 713) (tbv 714)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (app_congr (to900v 712) (to900v 713) (to900v 714) (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 621))) (to900v 713) (to900v 714)
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      refine exE 622
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr0 622 (by omega) (by omega))))
        (hGNF 622 (by omega) (by omega)) hExW' ?_
      -- Instantiate IH P(.var 703) at 710, 620, 621, 713, 622!
      haveP hIH : P (.var 703) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP i0 := allE_self 710 _ hIH
      haveP i1 := allE_below (lo := 712) (hi := 906) 711 (.var 620) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _ _))))) (termBelow_var (by omega)) i0
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide,
        ↓reduceIte, hFSub _ _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide] at i1
      haveP i2 := allE_below (lo := 713) (hi := 906) 712 (.var 621) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _ _)))) (termBelow_var (by omega)) i1
      simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, ↓reduceIte,
        hFSub _ _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 712 by decide, show (710 : Nat) ≠ 712 by decide,
        show (620 : Nat) ≠ 712 by decide] at i2
      haveP i3 := allE_self 713 _ i2
      haveP i4 := allE_below (lo := 800) (hi := 906) 714 (.var 622) _ (hFB _ _ _ _ _ _) (tbv 622) i3
      simp only [hFSub _ _ _ _ _ _ 714 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (703 : Nat) ≠ 714 by decide, show (710 : Nat) ≠ 714 by decide, show (620 : Nat) ≠ 714 by decide,
        show (621 : Nat) ≠ 714 by decide, show (713 : Nat) ≠ 714 by decide] at i4
      haveP hIsub := impE (impE (impE (impE i4 (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead)))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER assumeHead)
      exact incrWorm_congr (to900 (termBelow_consT (tbv 702) (tbv 620)))
        (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 622))) (to900v 711) (to900v 714)
        (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL assumeHead))
        (incrWorm_cons (tbv 702) (tbv 620) (tbv 622) hIsub)
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsWord (.var 700)) (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI ?_))))))
    exact allE_self 714 _ (allE_self 713 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _
      (impE (allE_self 700 _ (ofDerives hWInd)) assumeHead)))))
  have hI := inst_closed_fn6 (Γ := Γ) (fun u_ v_ w_ u'_ v'_ w'_ => .imp (IsWord u_) (F u_ v_ w_ u'_ v'_ w'_))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (hFB _ _ _ _ _ _))
    (fun _ _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [Form.subst, isWord_subst _ x hx9, hFSub _ _ _ _ _ _ x hx9])
    hu hv hw hu' hv' hw' hCl
  exact impE (impE (impE (impE (impE hI hWu) hAp) hIu) hIv) hAp'

theorem incrWorm_app {Γ : List Form} {u v w u' v' w' : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hu' : TermBelow 800 u') (hv' : TermBelow 800 v') (hw' : TermBelow 800 w')
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (hAp : Prov Γ (App u v w))
    (hIu : Prov Γ (IncrWorm u u')) (hIv : Prov Γ (IncrWorm v v')) (hIw : Prov Γ (IncrWorm w w')) :
    Prov Γ (App u' v' w') := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsWord (.var 700)) (.imp (IsWord (.var 710)) (.imp (App (.var 700) (.var 710) (.var 711))
        (.imp (IncrWorm (.var 700) (.var 712)) (.imp (IncrWorm (.var 710) (.var 713))
          (.imp (IncrWorm (.var 711) (.var 714)) (App (.var 712) (.var 713) (.var 714)))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _)
        (impI (impI (impI (impI (impI (impI ?_)))))))))))
    haveP hWu' := incrWorm_isWord (tbv 700) (tbv 712) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead assumeHead))
    refine exE 620
      (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))))
      (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (app_total 620 (by decide) (tbv 712) (tbv 713) (by simp [Term.vars]) (by simp [Term.vars]) hWu') ?_
    haveP hI6 := incrWorm_app_intro (tbv 700) (tbv 710) (tbv 711) (tbv 712) (tbv 713) (tbv 620)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)) assumeHead
    haveP hWw := app_isWord (tbv 700) (tbv 710) (tbv 711)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hEq := incrWorm_unique (tbv 711) (tbv 620) (tbv 714) hWw hI6 (weakHead assumeHead)
    exact app_congr (to900v 712) (to900v 713) (to900v 620) (to900v 712) (to900v 713) (to900v 714)
      (eqRefl _) (eqRefl _) hEq assumeHead
  have hI := inst_closed_fn6 (Γ := Γ) (fun u_ v_ w_ u'_ v'_ w'_ =>
      .imp (IsWord u_) (.imp (IsWord v_) (.imp (App u_ v_ w_)
        (.imp (IncrWorm u_ u'_) (.imp (IncrWorm v_ v'_) (.imp (IncrWorm w_ w'_) (App u'_ v'_ w'_)))))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (app_boundIn _ _ _)))))))
    (fun _ _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [Form.subst, isWord_subst _ x hx9, app_subst _ _ _ x hx9, incrWorm_subst _ _ x hx9])
    hu hv hw hu' hv' hw' hCl
  exact impE (impE (impE (impE (impE (impE hI hWu) hWv) hAp) hIu) hIv) hIw

theorem incrWorm_allGt_inv {Γ : List Form} {c w w' : Term}
    (hc : TermBelow 800 c) (hw : TermBelow 800 w) (hw' : TermBelow 800 w')
    (hW : Prov Γ (IsWord w)) (hI : Prov Γ (IncrWorm w w')) (hG : Prov Γ (AllGt (.succ c) w')) :
    Prov Γ (AllGt c w) := by
  let F (w_ c_ w'_ : Term) : Form := .imp (IncrWorm w_ w'_) (.imp (AllGt (.succ c_) w'_) (AllGt c_ w_))
  have hR := word_ind_fn2 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (allGt_boundIn _ _) (allGt_boundIn _ _)))
    (fun _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | h
      · rcases incrWorm_freeVars _ _ z h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
      · rcases allGt_freeVars _ _ z h with h | h
        · exact Or.inr (Or.inl (by simpa [Term.vars] using h))
        · exact Or.inr (Or.inr h)
      · rcases allGt_freeVars _ _ z h with h | h; exact Or.inr (Or.inl h); exact Or.inl h)
    (fun _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [F, Form.subst, incrWorm_subst _ _ v hv9, allGt_subst _ _ v hv9, Term.subst])
    (impI (impI (allGt_nil (tbv 710))))
    (by
      refine impI (impI ?_)
      haveP hEx := incrWorm_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      refine exE 620
        (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (freshInCtx_cons (by
              intro hm; simp only [F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨h | h | h, _⟩, _⟩
              · rcases incrWorm_freeVars _ _ 620 h with h | h <;> simp [Term.vars] at h
              · rcases allGt_freeVars _ _ 620 h with h | h <;> simp [Term.vars] at h
              · rcases allGt_freeVars _ _ 620 h with h | h <;> simp [Term.vars] at h)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) hEx ?_
      haveP hGt := allGt_elim_cons (termBelow_succ (tbv 710)) (termBelow_succ (tbv 702)) (tbv 620)
        (allGt_congr (to900 (termBelow_succ (tbv 710))) (to900v 711)
          (to900 (termBelow_succ (tbv 710))) (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 620)))
          (eqRefl _) (andEL assumeHead) (weakHead assumeHead))
      haveP hIH := inst_all_fn2 (F (.var 703))
        (fun _ _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (allGt_boundIn _ _) (allGt_boundIn _ _)))
        (fun z hz => by
          simp only [F, Form.freeVars, List.mem_append] at hz
          rcases hz with h | h | h
          · rcases incrWorm_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega
          · rcases allGt_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega
          · rcases allGt_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv _ => by
          have hv9 : v < 900 ∨ 906 ≤ v := by omega
          simp only [F, Form.subst, incrWorm_subst _ _ v hv9, allGt_subst _ _ v hv9, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 620) (weakHead (weakHead (weakHead assumeHead)))
      exact allGt_cons (tbv 710) (tbv 702) (tbv 703) (succLtCancel (andEL hGt))
        (impE (impE hIH (andER assumeHead)) (andER hGt)))
    hw hc hw' hW
  exact impE (impE hR hI) hG

theorem incrWorm_of_allGt0 {Γ : List Form} (yV : Nat) {w : Term}
    (hyV : yV < 800) (hw : TermBelow 800 w) (hy_w : yV ∉ w.vars)
    (hW : Prov Γ (IsWord w)) (hG : Prov Γ (AllGt .zero w)) :
    Prov Γ (.ex yV (.and (IsWord (.var yV)) (IncrWorm (.var yV) w))) := by
  let G (w_ y_ : Term) : Form := .and (IsWord y_) (IncrWorm y_ w_)
  have hCl : Prov [] (.all 700 (.imp (.and (IsWord (.var 700)) (AllGt .zero (.var 700)))
      (.ex 720 (G (.var 700) (.var 720))))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    haveP hR := word_ind_fn0 (fun x => .imp (AllGt .zero x) (.ex 820 (G x (.var 820))))
      (fun _ => allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (isWord_boundIn _) (incrWorm_boundIn _ _))))
      (fun _ z hz => by
        simp only [G, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
        rcases hz with h1 | ⟨h2 | h3, h20⟩
        · rcases allGt_freeVars _ _ z h1 with h | h; simp [Term.vars] at h; exact h
        · have := isWord_freeVars _ z h2; simp [Term.vars] at this; omega
        · rcases incrWorm_freeVars _ _ z h3 with h | h; simp [Term.vars] at h; omega; exact h)
      (fun _ v hv _ => by
        have hv9 : v < 900 ∨ 906 ≤ v := by omega
        have hne820 : (820 : Nat) ≠ v := by omega
        simp only [G, Form.ex, Form.and, Form.subst, hne820, ↓reduceIte,
          allGt_subst _ _ v hv9, isWord_subst _ v hv9, incrWorm_subst _ _ v hv9, Term.subst])
      (impI (by
        refine exI_below 820 .zero _ (allBoundIn_and (isWord_boundIn _) (incrWorm_boundIn _ _)) tb0 ?_
        simp only [G, Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte]
        exact andI isWord_nil incrWorm_nil))
      (by
        refine impI ?_
        haveP hGt := allGt_elim_cons tb0 (tbv 702) (tbv 703) assumeHead
        haveP hIH := impE (weakHead assumeHead) (andER hGt)
        refine casesNat 620 (.var 702) (by simp [Term.vars])
          (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (freshInCtx_cons (not_mem_freeVars_imp (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
            (incrWorm_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))))
          (botE (negE (ltIrrefl .zero) (ltRwR .zero assumeHead (weakHead (andEL hGt))))) ?_
        refine exE 820
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (not_mem_freeVars_imp (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (not_mem_freeVars_ex_self 820 _))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
          (not_mem_freeVars_ex_self 820 _) (weakHead hIH) ?_
        refine exE 621
          (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
              (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                (freshInCtx_cons (not_mem_freeVars_imp (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                  (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
            (incrWorm_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))))
          (ex_alias_intro 621 (.var 820) (by simp [Term.vars])) ?_
        refine exI_below 820 (consT (.var 620) (.var 621)) _ (allBoundIn_and (isWord_boundIn _) (incrWorm_boundIn _ _))
          (termBelow_consT (tbv 620) (tbv 621)) ?_
        simp only [G, Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)),
          consT_subst, Term.subst, ↓reduceIte, show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide]
        exact andI (isWord_cons (tbv 620) (tbv 621)
            (isWord_congr (to900v 820) (to900v 621) (eqSymm assumeHead) (andEL (weakHead assumeHead))))
          (incrWorm_congr (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 (termBelow_consT (termBelow_succ (tbv 620)) (tbv 703)))
            (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (eqRefl _) (cons_congr (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _))
            (incrWorm_cons (tbv 620) (tbv 621) (tbv 703)
              (incrWorm_congr (to900v 820) (to900v 703) (to900v 621) (to900v 703) (eqSymm assumeHead) (eqRefl _) (andER (weakHead assumeHead))))))
      (tbv 700) (andEL assumeHead)
    haveP h820 := impE hR (andER assumeHead)
    refine exE 820 (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))) h820 ?_
    refine exE 620 (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))))
      (ex_alias_intro 620 (.var 820) (by simp [Term.vars])) ?_
    refine exI_below 720 (.var 620) _ (allBoundIn_and (isWord_boundIn _) (incrWorm_boundIn _ _)) (tbv 620) ?_
    simp only [G, Form.and, Form.subst, isWord_subst _ 720 (Or.inl (by decide)), incrWorm_subst _ _ 720 (Or.inl (by decide)),
      Term.subst, ↓reduceIte, show (700 : Nat) ≠ 720 by decide]
    exact andI (isWord_congr (to900v 820) (to900v 620) (eqSymm assumeHead) (andEL (weakHead assumeHead)))
      (incrWorm_congr (to900v 820) (to900v 700) (to900v 620) (to900v 700) (eqSymm assumeHead) (eqRefl _) (andER (weakHead assumeHead)))
  exact inst_closed_ex_fn1 (fun x => .and (IsWord x) (AllGt .zero x)) G
    (fun _ => allBoundIn_and (isWord_boundIn _) (allGt_boundIn _ _))
    (fun _ _ => allBoundIn_and (isWord_boundIn _) (incrWorm_boundIn _ _))
    (fun _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.and, Form.subst, isWord_subst _ v hv9, allGt_subst _ _ v hv9, Term.subst])
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [G, Form.and, Form.subst, isWord_subst _ v hv9, incrWorm_subst _ _ v hv9])
    (fun _ _ z hz => by
      simp only [G, Form.and, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact Or.inr (isWord_freeVars _ z h1)
      · exact (incrWorm_freeVars _ _ z h2).symm)
    yV hyV hw hy_w hCl (andI hW hG)

/-- If `AllGt 0 u`, `AllGt 0 B`, `App u (0 :: v) w`, and `App B r w`, then
    `∃ r_u, IsWord r_u ∧ App B r_u u ∧ App r_u (0 :: v) r`. -/
theorem app_split_allGt0_rhs {Γ : List Form} (ruV : Nat) {B u v w r : Term}
    (hruV : ruV < 800) (hB : TermBelow 800 B) (hu : TermBelow 800 u)
    (hv : TermBelow 800 v) (hw : TermBelow 800 w) (hr : TermBelow 800 r)
    (hru_nf : ruV ∉ B.vars ∧ ruV ∉ u.vars ∧ ruV ∉ v.vars ∧ ruV ∉ w.vars ∧ ruV ∉ r.vars)
    (hWB : Prov Γ (IsWord B)) (hWu : Prov Γ (IsWord u))
    (hGu : Prov Γ (AllGt .zero u)) (hGB : Prov Γ (AllGt .zero B))
    (hApU : Prov Γ (App u (consT .zero v) w)) (hApB : Prov Γ (App B r w)) :
    Prov Γ (.ex ruV (.and (IsWord (.var ruV)) (.and (App B (.var ruV) u) (App (.var ruV) (consT .zero v) r)))) := by
  let body (B_ u_ v_ r_ ru_ : Term) : Form :=
    .and (IsWord ru_) (.and (App B_ ru_ u_) (App ru_ (consT .zero v_) r_))
  let F (B_ u_ v_ w_ r_ : Term) : Form :=
    .imp (IsWord u_) (.imp (AllGt .zero u_) (.imp (AllGt .zero B_)
      (.imp (App u_ (consT .zero v_) w_) (.imp (App B_ r_ w_) (.ex 720 (body B_ u_ v_ r_ (.var 720)))))))
  have hFB : ∀ B_ u_ v_ w_ r_, AllBoundIn 720 906 (F B_ u_ v_ w_ r_) := fun _ _ _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allGt_boundIn _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allGt_boundIn _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
                (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)))))))))
  have hFSub : ∀ B_ u_ v_ w_ r_ x, (x < 720 ∨ 906 ≤ x) → ∀ s,
      (F B_ u_ v_ w_ r_).subst x s = F (B_.subst x s) (u_.subst x s) (v_.subst x s) (w_.subst x s) (r_.subst x s) :=
    fun _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [F, body, Form.ex, Form.and, Form.subst, show (720 : Nat) ≠ x by omega, ↓reduceIte,
        isWord_subst _ x hx9, allGt_subst _ _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]
  let P (B_ : Term) : Form := .all 710 (.all 711 (.all 712 (.all 713 (F B_ (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hPsub : ∀ s, (P (.var 700)).subst 700 s = P s := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, ↓reduceIte,
      hFSub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hWInd : Prov [] (.all 700 (.imp (IsWord (.var 700)) (P (.var 700)))) := by
    refine word_ind (P (.var 700)) (ctxBelow_nil 700)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _))))))
      (fun z hz => by
        simp only [P, F, body, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
        rcases hz with ⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | ⟨h6 | h7 | h8, h20⟩, _⟩, _⟩, _⟩, _⟩
        · have := isWord_freeVars _ z h1; simp [Term.vars] at this; omega
        · rcases allGt_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h <;> omega
        · rcases allGt_freeVars _ _ z h3 with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ z h4 with h | h | h
          · simp [Term.vars] at h; omega
          · exfalso; exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega) h
          · simp [Term.vars] at h; omega
        · rcases app_freeVars _ _ _ z h5 with h | h | h <;> simp [Term.vars] at h <;> omega
        · have := isWord_freeVars _ z h6; simp [Term.vars] at this; omega
        · rcases app_freeVars _ _ _ z h7 with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ z h8 with h | h | h
          · simp [Term.vars] at h; omega
          · exfalso; exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega) h
          · simp [Term.vars] at h; omega) ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _)
        (impI (impI (impI (impI (impI ?_))))))))
      haveP hEq := app_elim_nil (tbv 713) (tbv 712) assumeHead
      refine exI_below 720 (.var 710) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (tbv 710) ?_
      simp only [body, Form.and, Form.subst, isWord_subst _ 720 (Or.inl (by decide)), app_subst _ _ _ 720 (Or.inl (by decide)),
        consT_subst, Term.subst, ↓reduceIte, show (710 : Nat) ≠ 720 by decide, show (711 : Nat) ≠ 720 by decide, show (713 : Nat) ≠ 720 by decide]
      exact andI (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (andI (app_nil (tbv 710)) (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
          (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 713) (eqRefl _) (eqRefl _) hEq (weakHead assumeHead)))
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFrIH : ∀ z, (710 ≤ z ∧ z ≤ 713) ∨ (620 ≤ z ∧ z ≤ 624) → FreshInCtx z [P (.var 703), IsWord (.var 703)] := fun z hz =>
        freshInCtx_cons (by
          intro hm; simp only [P, F, body, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | ⟨h6 | h7 | h8, h20⟩, _⟩, _⟩, _⟩, _⟩
          · have := isWord_freeVars _ z h1; simp [Term.vars] at this; omega
          · rcases allGt_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h <;> omega
          · rcases allGt_freeVars _ _ z h3 with h | h <;> simp [Term.vars] at h <;> omega
          · rcases app_freeVars _ _ _ z h4 with h | h | h
            · simp [Term.vars] at h; omega
            · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega) h
            · simp [Term.vars] at h; omega
          · rcases app_freeVars _ _ _ z h5 with h | h | h <;> simp [Term.vars] at h <;> omega
          · have := isWord_freeVars _ z h6; simp [Term.vars] at this; omega
          · rcases app_freeVars _ _ _ z h7 with h | h | h <;> simp [Term.vars] at h <;> omega
          · rcases app_freeVars _ _ _ z h8 with h | h | h
            · simp [Term.vars] at h; omega
            · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega) h
            · simp [Term.vars] at h; omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrIH 710 (Or.inl (by omega))) (allI 711 (hFrIH 711 (Or.inl (by omega)))
        (allI 712 (hFrIH 712 (Or.inl (by omega))) (allI 713 (hFrIH 713 (Or.inl (by omega)))
          (impI (impI (impI (impI (impI ?_))))))))
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 624 → FreshInCtx z [
          App (consT (.var 702) (.var 703)) (.var 713) (.var 712), App (.var 710) (consT .zero (.var 711)) (.var 712),
          AllGt .zero (consT (.var 702) (.var 703)), AllGt .zero (.var 710), IsWord (.var 710), P (.var 703), IsWord (.var 703)] := fun z hlo hhi =>
        freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (hFrIH z (Or.inr (by omega)))))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 624 → z ∉ (Form.ex 720 (body (consT (.var 702) (.var 703)) (.var 710) (.var 711) (.var 713) (.var 720))).freeVars := fun z _ _ =>
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))))
      haveP hGtB := allGt_elim_cons tb0 (tbv 702) (tbv 703) (weakHead (weakHead assumeHead))
      haveP hExB := app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 713) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) hExB ?_
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 624 → FreshInCtx z (Form.and (.eq (.var 712) (consT (.var 702) (.var 620))) (App (.var 703) (.var 713) (.var 620)) ::
          [App (consT (.var 702) (.var 703)) (.var 713) (.var 712), App (.var 710) (consT .zero (.var 711)) (.var 712),
           AllGt .zero (consT (.var 702) (.var 703)), AllGt .zero (.var 710), IsWord (.var 710), P (.var 703), IsWord (.var 703)]) := fun z hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · haveP hW0 := app_elim_nil (termBelow_consT tb0 (tbv 711)) (tbv 712)
          (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            (to900 tb0) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
        haveP h0eq := cons_injL (eqTrans (eqSymm (andEL (weakHead assumeHead))) hW0)
        exact botE (negE (ltIrrefl .zero) (ltRwR .zero h0eq (weakHead (weakHead (andEL hGtB)))))
      · haveP hGtU := allGt_elim_cons tb0 (tbv 621) (tbv 622)
          (allGt_congr (to900 tb0) (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 621) (tbv 622)))
            (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        haveP hExU := app_elim_cons 623 (by decide) (tbv 621) (tbv 622) (termBelow_consT tb0 (tbv 711)) (tbv 712)
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
          (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
        refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (isWord_not_free (by simp [Term.vars]))) (hFr1 623 (by omega) (by omega))) (hGNF 623 (by omega) (by omega)) hExU ?_
        haveP hCs := cons_inj (eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) (andEL assumeHead))
        haveP hApU' := app_congr (to900v 622) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 623)
          (to900v 622) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 620)
          (eqRefl _) (eqRefl _) (eqSymm (andER hCs)) (andER assumeHead)
        haveP hIH0 : P (.var 703) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP i1 := allE_below (lo := 711) (hi := 906) 710 (.var 622) _
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _))))) (termBelow_var (by omega)) hIH0
        simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
          ↓reduceIte, hFSub _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 710 by decide] at i1
        haveP i2 := allE_self 711 _ i1
        haveP i3 := allE_below (lo := 713) (hi := 906) 712 (.var 620) _
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _))) (termBelow_var (by omega)) i2
        simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, ↓reduceIte, hFSub _ _ _ _ _ 712 (Or.inl (by decide)),
          Term.subst, show (703 : Nat) ≠ 712 by decide, show (622 : Nat) ≠ 712 by decide, show (711 : Nat) ≠ 712 by decide] at i3
        haveP i4 := allE_self 713 _ i3
        haveP hExR := impE (impE (impE (impE (impE i4 (andER (weakHead assumeHead))) (andER (weakHead hGtU)))
          (weakHead (weakHead (weakHead (andER hGtB))))) hApU') (andER (weakHead (weakHead assumeHead)))
        haveP hExR' := ex_rename_to (lo := 800) (hi := 906) 720 624
          (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _)))
          (Or.inl (by decide)) (by decide)
          (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
            (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
          (Or.inl (by decide)) hExR
        simp only [Form.and, Form.subst, isWord_subst _ 720 (Or.inl (by decide)), app_subst _ _ _ 720 (Or.inl (by decide)),
          consT_subst, Term.subst, ↓reduceIte, show (703 : Nat) ≠ 720 by decide, show (622 : Nat) ≠ 720 by decide,
          show (711 : Nat) ≠ 720 by decide, show (713 : Nat) ≠ 720 by decide] at hExR'
        refine exE 624
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (isWord_not_free (by simp [Term.vars]))) (hFr1 624 (by omega) (by omega))))
          (hGNF 624 (by omega) (by omega)) hExR' ?_
        refine exI_below 720 (.var 624) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (tbv 624) ?_
        simp only [body, Form.and, Form.subst, isWord_subst _ 720 (Or.inl (by decide)), app_subst _ _ _ 720 (Or.inl (by decide)),
          consT_subst, Term.subst, ↓reduceIte, show (702 : Nat) ≠ 720 by decide, show (703 : Nat) ≠ 720 by decide,
          show (710 : Nat) ≠ 720 by decide, show (711 : Nat) ≠ 720 by decide, show (713 : Nat) ≠ 720 by decide]
        exact andI (andEL assumeHead) (andI
          (app_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 624) (to900 (termBelow_consT (tbv 702) (tbv 622)))
            (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 624) (to900v 710)
            (eqRefl _) (eqRefl _) (eqTrans (cons_congr (weakHead (andEL hCs)) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead assumeHead)))))
            (app_cons (tbv 702) (tbv 703) (tbv 624) (tbv 622) (andEL (andER assumeHead))))
          (andER (andER assumeHead)))
  -- Instantiate hWInd at B, u, v, w, r and rename 720 -> ruV!
  have hBodySub : ∀ b' u' v' r' ru' x, (x < 900 ∨ 906 ≤ x) → ∀ s,
      (body b' u' v' r' ru').subst x s = body (b'.subst x s) (u'.subst x s) (v'.subst x s) (r'.subst x s) (ru'.subst x s) :=
    fun _ _ _ _ _ x hx _ => by simp only [body, Form.and, Form.subst, isWord_subst _ x hx, app_subst _ _ _ x hx, consT_subst, Term.subst]
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914
      (.imp (IsWord (.var 910)) (.imp (IsWord (.var 911)) (.imp (AllGt .zero (.var 911)) (.imp (AllGt .zero (.var 910))
        (.imp (App (.var 911) (consT .zero (.var 912)) (.var 913)) (.imp (App (.var 910) (.var 914) (.var 913))
          (.ex 915 (body (.var 910) (.var 911) (.var 912) (.var 914) (.var 915)))))))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _)
      (allI 913 (freshInCtx_nil _) (allI 914 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI ?_))))))))))
    have e0 := allE_ge906 (lo := 710) 700 910 _
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _))))))) (by omega) hWInd
    rw [Form.subst, isWord_subst _ 700 (Or.inl (by decide)), hPsub] at e0
    simp only [Term.subst, ↓reduceIte] at e0
    haveP e1 := allE_ge906 (lo := 711) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _))))) (by omega)
      (impE (ofDerives e0) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
      ↓reduceIte, hFSub _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 710 by decide] at e1
    haveP e2 := allE_ge906 (lo := 712) 711 912 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _))))
      (by omega) e1
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, ↓reduceIte,
      hFSub _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide] at e2
    haveP e3 := allE_ge906 (lo := 713) 712 913 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _ _))) (by omega) e2
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, ↓reduceIte, hFSub _ _ _ _ _ 712 (Or.inl (by decide)),
      Term.subst, show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide] at e3
    haveP e4 := allE_ge906 (lo := 720) 713 914 _ (hFB _ _ _ _ _) (by omega) e3
    simp only [hFSub _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 713 by decide, show (911 : Nat) ≠ 713 by decide, show (912 : Nat) ≠ 713 by decide, show (913 : Nat) ≠ 713 by decide] at e4
    haveP hEx := impE (impE (impE (impE (impE e4 (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead
    haveP hRen := ex_rename_to (lo := 800) (hi := 906) 720 915
      (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (Or.inl (by decide)) (by decide)
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
        (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
      (Or.inr (by decide)) hEx
    simpa only [body, Form.and, Form.subst, isWord_subst _ 720 (Or.inl (by decide)), app_subst _ _ _ 720 (Or.inl (by decide)),
      consT_subst, Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 720 by decide, show (911 : Nat) ≠ 720 by decide,
      show (912 : Nat) ≠ 720 by decide, show (914 : Nat) ≠ 720 by decide] using hRen
  have hBi : ∀ b' u' v' w' r', AllBoundIn 800 916 (.imp (IsWord b') (.imp (IsWord u') (.imp (AllGt .zero u') (.imp (AllGt .zero b')
      (.imp (App u' (consT .zero v') w') (.imp (App b' r' w') (.ex 915 (body b' u' v' r' (.var 915))))))))) := fun _ _ _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allGt_boundIn _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allGt_boundIn _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
                  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))))))))))
  have hExSub : ∀ b' u' v' r' x, (x < 900 ∨ 906 ≤ x) → x ≠ 915 → ∀ s,
      (Form.ex 915 (body b' u' v' r' (.var 915))).subst x s =
      Form.ex 915 (body (b'.subst x s) (u'.subst x s) (v'.subst x s) (r'.subst x s) (.var 915)) :=
    fun _ _ _ _ x hx h915 _ => by
      simp only [Form.ex, Form.subst, h915.symm, ↓reduceIte, hBodySub _ _ _ _ _ x hx, Term.subst]
  have i1 := allE_below (lo := 800) (hi := 916) 910 B _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hBi _ _ _ _ _))))) hB (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), allGt_subst _ _ 910 (Or.inr (by decide)), app_subst _ _ _ 910 (Or.inr (by decide)),
    hExSub _ _ _ _ 910 (Or.inr (by decide)) (by decide), consT_subst, Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 916) 911 u _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hBi _ _ _ _ _)))) hu i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    ↓reduceIte, isWord_subst _ 911 (Or.inr (by decide)), allGt_subst _ _ 911 (Or.inr (by decide)),
    app_subst _ _ _ 911 (Or.inr (by decide)), hExSub _ _ _ _ 911 (Or.inr (by decide)) (by decide), consT_subst, Term.subst,
    term_subst_of_not_free B 911 _ (termBelow_not_mem hB (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 916) 912 v _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hBi _ _ _ _ _))) hv i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide,
    ↓reduceIte, isWord_subst _ 912 (Or.inr (by decide)), allGt_subst _ _ 912 (Or.inr (by decide)),
    app_subst _ _ _ 912 (Or.inr (by decide)), hExSub _ _ _ _ 912 (Or.inr (by decide)) (by decide), consT_subst, Term.subst,
    term_subst_of_not_free B 912 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free u 912 _ (termBelow_not_mem hu (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 916) 913 w _
    (allBoundIn_all (by omega) (by omega) (hBi _ _ _ _ _)) hw i3
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, ↓reduceIte,
    isWord_subst _ 913 (Or.inr (by decide)), allGt_subst _ _ 913 (Or.inr (by decide)),
    app_subst _ _ _ 913 (Or.inr (by decide)), hExSub _ _ _ _ 913 (Or.inr (by decide)) (by decide), consT_subst, Term.subst,
    term_subst_of_not_free B 913 _ (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free u 913 _ (termBelow_not_mem hu (by omega)), term_subst_of_not_free v 913 _ (termBelow_not_mem hv (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 916) 914 r _ (hBi _ _ _ _ _) hr i4
  simp only [Form.subst, ↓reduceIte,
    isWord_subst _ 914 (Or.inr (by decide)), allGt_subst _ _ 914 (Or.inr (by decide)),
    app_subst _ _ _ 914 (Or.inr (by decide)), hExSub _ _ _ _ 914 (Or.inr (by decide)) (by decide), consT_subst, Term.subst,
    term_subst_of_not_free B 914 _ (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free u 914 _ (termBelow_not_mem hu (by omega)), term_subst_of_not_free v 914 _ (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 914 _ (termBelow_not_mem hw (by omega))] at i5
  have hEx := impE (impE (impE (impE (impE (impE i5 hWB) hWu) hGu) hGB) hApU) hApB
  have hRen := ex_rename_to (lo := 800) (hi := 906) 915 ruV
    (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (Or.inr (by decide)) (by omega)
    (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (app_not_free hru_nf.1 (by simp [Term.vars]; omega) hru_nf.2.1)
        (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) hru_nf.2.2.1) hru_nf.2.2.2.2)))
    (Or.inl hruV) hEx
  simpa only [Form.and, Form.subst, isWord_subst _ 915 (Or.inr (by decide)), app_subst _ _ _ 915 (Or.inr (by decide)),
    consT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free B 915 _ (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free u 915 _ (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 915 _ (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free r 915 _ (termBelow_not_mem hr (by omega))] using hRen

theorem allGt_mono {Γ : List Form} {c1 c2 w : Term}
    (hc1 : TermBelow 800 c1) (hc2 : TermBelow 800 c2) (hw : TermBelow 800 w)
    (hle : Prov Γ (.le c1 c2)) (hW : Prov Γ (IsWord w)) (hG : Prov Γ (AllGt c2 w)) :
    Prov Γ (AllGt c1 w) := by
  let F (w_ c1_ c2_ : Term) : Form := .imp (.le c1_ c2_) (.imp (AllGt c2_ w_) (AllGt c1_ w_))
  have hR := word_ind_fn2 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (allGt_boundIn _ _) (allGt_boundIn _ _)))
    (fun _ _ _ z hz => by
      simp only [F, Form.le, Form.freeVars, List.mem_append] at hz
      rcases hz with (h | h) | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simpa [Term.vars] using h))
      · rcases allGt_freeVars _ _ z h with h | h; exact Or.inr (Or.inr h); exact Or.inl h
      · rcases allGt_freeVars _ _ z h with h | h; exact Or.inr (Or.inl h); exact Or.inl h)
    (fun _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
      simp only [F, Form.le, Form.subst, allGt_subst _ _ v hv9, Term.subst])
    (impI (impI (allGt_nil (tbv 710))))
    (by
      refine impI (impI ?_)
      haveP hGt := allGt_elim_cons (tbv 711) (tbv 702) (tbv 703) assumeHead
      haveP hIH := inst_all_fn2 (F (.var 703))
        (fun _ _ => allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (allGt_boundIn _ _) (allGt_boundIn _ _)))
        (fun z hz => by
          simp only [F, Form.le, Form.freeVars, List.mem_append] at hz
          rcases hz with (h | h) | h | h
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
          · rcases allGt_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega
          · rcases allGt_freeVars _ _ z h with h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv _ => by
          have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
          simp only [F, Form.le, Form.subst, allGt_subst _ _ v hv9, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (weakHead (weakHead assumeHead))
      exact allGt_cons (tbv 710) (tbv 702) (tbv 703)
        (leLtTransCtx (weakHead assumeHead) (andEL hGt))
        (impE (impE hIH (weakHead assumeHead)) (andER hGt)))
    hw hc1 hc2 hW
  exact impE (impE hR hle) hG

theorem allGt0_sep_unique {Γ : List Form} {u h v r M : Term}
    (hu : TermBelow 800 u) (hh : TermBelow 800 h) (hv : TermBelow 800 v) (hr : TermBelow 800 r) (hM : TermBelow 800 M)
    (hWu : Prov Γ (IsWord u)) (hWh : Prov Γ (IsWord h))
    (hGu : Prov Γ (AllGt .zero u)) (hGh : Prov Γ (AllGt .zero h))
    (hApU : Prov Γ (App u (consT .zero v) M)) (hApH : Prov Γ (App h (consT .zero r) M)) :
    Prov Γ (.and (.eq u h) (.eq v r)) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713
      (.imp (IsWord (.var 700)) (.imp (IsWord (.var 710)) (.imp (AllGt .zero (.var 700)) (.imp (AllGt .zero (.var 710))
        (.imp (App (.var 700) (consT .zero (.var 711)) (.var 713))
          (.imp (App (.var 710) (consT .zero (.var 712)) (.var 713))
            (.and (.eq (.var 700) (.var 710)) (.eq (.var 711) (.var 712)))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI ?_))))))))))
    haveP hEx := app_split_allGt0_rhs 620 (by decide) (tbv 710) (tbv 700) (tbv 711) (tbv 713) (termBelow_consT tb0 (tbv 712))
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])⟩
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead))
      (weakHead assumeHead) assumeHead
    have hFr0 : ∀ z, 620 ≤ z → z ≤ 623 → FreshInCtx z [
        App (.var 710) (consT .zero (.var 712)) (.var 713), App (.var 700) (consT .zero (.var 711)) (.var 713),
        AllGt .zero (.var 710), AllGt .zero (.var 700), IsWord (.var 710), IsWord (.var 700)] := fun z _ _ =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
    have hGNF : ∀ z, 620 ≤ z → z ≤ 623 → z ∉ (Form.and (.eq (.var 700) (.var 710)) (.eq (.var 711) (.var 712))).freeVars := fun z _ _ =>
      not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) hEx ?_
    have hFr1 : ∀ z, 621 ≤ z → z ≤ 623 → FreshInCtx z (Form.and (IsWord (.var 620)) (.and (App (.var 710) (.var 620) (.var 700))
        (App (.var 620) (consT .zero (.var 711)) (consT .zero (.var 712)))) ::
        [App (.var 710) (consT .zero (.var 712)) (.var 713), App (.var 700) (consT .zero (.var 711)) (.var 713),
         AllGt .zero (.var 710), AllGt .zero (.var 700), IsWord (.var 710), IsWord (.var 700)]) := fun z _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)))))
        (hFr0 z (by omega) (by omega))
    refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 620) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
      (andEL assumeHead) ?_ ?_
    · haveP hUH := app_unique (tbv 710) tb0 (tbv 700) (tbv 710)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (app_congr (to900v 710) (to900v 620) (to900v 700) (to900v 710) (to900 tb0) (to900v 700)
          (eqRefl _) assumeHead (eqRefl _) (andEL (andER (weakHead assumeHead))))
        (app_nil_right (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      haveP hVR := cons_injR (app_elim_nil (termBelow_consT tb0 (tbv 711)) (termBelow_consT tb0 (tbv 712))
        (app_congr (to900v 620) (to900 (termBelow_consT tb0 (tbv 711))) (to900 (termBelow_consT tb0 (tbv 712)))
          (to900 tb0) (to900 (termBelow_consT tb0 (tbv 711))) (to900 (termBelow_consT tb0 (tbv 712)))
          assumeHead (eqRefl _) (eqRefl _) (andER (andER (weakHead assumeHead)))))
      exact andI hUH (eqSymm hVR)
    · haveP hGtRu := andER (allGt_app_inv tb0 (tbv 710) (tbv 620) (tbv 700)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (andEL (andER (weakHead assumeHead)))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hGtA := andEL (allGt_elim_cons tb0 (tbv 621) (tbv 622)
        (allGt_congr (to900 tb0) (to900v 620) (to900 tb0) (to900 (termBelow_consT (tbv 621) (tbv 622)))
          (eqRefl _) (andEL assumeHead) hGtRu))
      haveP hExC := app_elim_cons 623 (by decide) (tbv 621) (tbv 622) (termBelow_consT tb0 (tbv 711)) (termBelow_consT tb0 (tbv 712))
        (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
        (app_congr (to900v 620) (to900 (termBelow_consT tb0 (tbv 711))) (to900 (termBelow_consT tb0 (tbv 712)))
          (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT tb0 (tbv 711))) (to900 (termBelow_consT tb0 (tbv 712)))
          (andEL assumeHead) (eqRefl _) (eqRefl _) (andER (andER (weakHead assumeHead))))
      refine exE 623
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (isWord_not_free (by simp [Term.vars]))) (hFr1 623 (by omega) (by omega)))
        (hGNF 623 (by omega) (by omega)) hExC ?_
      haveP h0eq := cons_injL (andEL assumeHead)
      exact botE (negE (ltIrrefl .zero) (ltRwR .zero (eqSymm h0eq) (weakHead hGtA)))
  have hI := inst_closed_fn5 (Γ := Γ) (fun u' h' v' r' M' =>
      .imp (IsWord u') (.imp (IsWord h') (.imp (AllGt .zero u') (.imp (AllGt .zero h')
        (.imp (App u' (consT .zero v') M') (.imp (App h' (consT .zero r') M') (.and (.eq u' h') (.eq v' r'))))))))
    (fun _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allGt_boundIn _ _)
      (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))))))
    (fun _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      simp only [Form.and, Form.subst, isWord_subst _ x hx9, allGt_subst _ _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst])
    hu hh hv hr hM hCl
  exact impE (impE (impE (impE (impE (impE hI hWu) hWh) hGu) hGh) hApU) hApH

/-- Splitting `u ++ (0 :: v) = p ++ q` where `AllGt 0 u`: either `p` ends inside `u`, or `p` crosses `0`. -/
theorem app_split_allGt0_prefix {Γ : List Form} {p u v M q : Term}
    (hp : TermBelow 800 p) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hM : TermBelow 800 M) (hq : TermBelow 800 q)
    (hWp : Prov Γ (IsWord p)) (hWu : Prov Γ (IsWord u))
    (hGu : Prov Γ (AllGt .zero u)) (hApU : Prov Γ (App u (consT .zero v) M)) (hApP : Prov Γ (App p q M)) :
    Prov Γ (.or
      (.ex 820 (.and (IsWord (.var 820)) (.and (App p (.var 820) u) (App (.var 820) (consT .zero v) q))))
      (.ex 820 (.and (IsWord (.var 820)) (.and (App u (consT .zero (.var 820)) p) (App (.var 820) q v))))) := by
  let L (p_ u_ v_ q_ : Term) : Form :=
    .ex 820 (.and (IsWord (.var 820)) (.and (App p_ (.var 820) u_) (App (.var 820) (consT .zero v_) q_)))
  let R (p_ u_ v_ q_ : Term) : Form :=
    .ex 820 (.and (IsWord (.var 820)) (.and (App u_ (consT .zero (.var 820)) p_) (App (.var 820) q_ v_)))
  let F (p_ u_ v_ M_ q_ : Term) : Form :=
    .imp (IsWord u_) (.imp (AllGt .zero u_) (.imp (App u_ (consT .zero v_) M_) (.imp (App p_ q_ M_) (.or (L p_ u_ v_ q_) (R p_ u_ v_ q_)))))
  have hFB : ∀ p_ u_ v_ M_ q_, AllBoundIn 800 906 (F p_ u_ v_ M_ q_) := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_or
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))))))))
  have hFSub : ∀ p_ u_ v_ M_ q_ x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (F p_ u_ v_ M_ q_).subst x s = F (p_.subst x s) (u_.subst x s) (v_.subst x s) (M_.subst x s) (q_.subst x s) :=
    fun _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      have hne : (820 : Nat) ≠ x := by omega
      simp only [F, L, R, Form.or, Form.ex, Form.and, Form.subst, hne, ↓reduceIte,
        isWord_subst _ x hx9, allGt_subst _ _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]
  have hFFV : ∀ p_ u_ v_ M_ q_ z, z ∈ (F p_ u_ v_ M_ q_).freeVars →
      z ∈ p_.vars ∨ z ∈ u_.vars ∨ z ∈ v_.vars ∨ z ∈ M_.vars ∨ z ∈ q_.vars := fun _ _ _ _ _ z hz => by
    simp only [F, L, R, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | h2 | h3 | h4 | ⟨h5 | h6 | h7, h820⟩ | ⟨h8 | h9 | h10, h820⟩
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · rcases allGt_freeVars _ _ z h2 with h | h; simp [Term.vars] at h; exact Or.inr (Or.inl h)
    · rcases app_freeVars _ _ _ z h3 with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases (pairT_vars .zero _ z).mp h with h | h; simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases app_freeVars _ _ _ z h4 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have := isWord_freeVars _ z h5; simp [Term.vars] at this; exact absurd this h820
    · rcases app_freeVars _ _ _ z h6 with h | h | h
      · exact Or.inl h
      · simp [Term.vars] at h; exact absurd h h820
      · exact Or.inr (Or.inl h)
    · rcases app_freeVars _ _ _ z h7 with h | h | h
      · simp [Term.vars] at h; exact absurd h h820
      · rcases (pairT_vars .zero _ z).mp h with h | h; simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · have := isWord_freeVars _ z h8; simp [Term.vars] at this; exact absurd this h820
    · rcases app_freeVars _ _ _ z h9 with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases (pairT_vars .zero _ z).mp h with h | h; simp [Term.vars] at h; simp [Term.vars] at h; exact absurd h h820
      · exact Or.inl h
    · rcases app_freeVars _ _ _ z h10 with h | h | h
      · simp [Term.vars] at h; exact absurd h h820
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inl h))
  have hR := word_ind_fn4 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI (impI ?_)))
      haveP hMq := app_elim_nil (tbv 713) (tbv 712) assumeHead
      refine orIL (exI_below 820 (.var 710) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (tbv 710) ?_)
      simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
        consT_subst, Term.subst, ↓reduceIte, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide]
      exact andI (weakHead (weakHead (weakHead assumeHead)))
        (andI (app_nil (tbv 710))
          (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 713) (eqRefl _) (eqRefl _) hMq (weakHead assumeHead))))
    (by
      refine impI (impI (impI (impI ?_)))
      have hFrIH : ∀ z, 620 ≤ z → z ≤ 625 → FreshInCtx z [
          App (consT (.var 702) (.var 703)) (.var 713) (.var 712), App (.var 710) (consT .zero (.var 711)) (.var 712),
          AllGt .zero (.var 710), IsWord (.var 710),
          .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))),
          IsWord (.var 703)] := fun z _ _ =>
        freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (by
                  intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                  rcases hFFV _ _ _ _ _ z hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
      have hGNF : ∀ z, (620 ≤ z ∧ z ≤ 625) ∨ z = 820 →
          z ∉ (Form.or (L (consT (.var 702) (.var 703)) (.var 710) (.var 711) (.var 713))
                       (R (consT (.var 702) (.var 703)) (.var 710) (.var 711) (.var 713))).freeVars := fun z hz =>
        not_mem_freeVars_or
          (by rcases hz with h | rfl
              · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
                  (not_mem_freeVars_and (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))))
              · exact not_mem_freeVars_ex_self 820 _)
          (by rcases hz with h | rfl
              · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
                  (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))
                      (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                    (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
              · exact not_mem_freeVars_ex_self 820 _)
      haveP hExP := app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 713) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      refine exE 620 (hFrIH 620 (by omega) (by omega)) (hGNF 620 (Or.inl (by omega))) hExP ?_
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 625 → FreshInCtx z (Form.and (.eq (.var 712) (consT (.var 702) (.var 620))) (App (.var 703) (.var 713) (.var 620)) ::
          [App (consT (.var 702) (.var 703)) (.var 713) (.var 712), App (.var 710) (consT .zero (.var 711)) (.var 712),
           AllGt .zero (.var 710), IsWord (.var 710),
           .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))),
           IsWord (.var 703)]) := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrIH z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega))
        (hGNF 621 (Or.inl (by omega))) (hGNF 622 (Or.inl (by omega)))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
      · -- u = 0: M = 0 :: v = 702 :: 620, so 702 = 0 and 620 = v! R holds with pv = 703!
        haveP hM0 := app_elim_nil (termBelow_consT tb0 (tbv 711)) (tbv 712)
          (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            (to900 tb0) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
        haveP hCs := cons_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) hM0)
        refine orIR (exI_below 820 (.var 703) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (tbv 703) ?_)
        simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
          consT_subst, Term.subst, ↓reduceIte, show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide,
          show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide]
        exact andI (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (andI (app_congr (to900 tb0) (to900 (termBelow_consT tb0 (tbv 703))) (to900 (termBelow_consT tb0 (tbv 703)))
              (to900v 710) (to900 (termBelow_consT tb0 (tbv 703))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
              (eqSymm assumeHead) (eqRefl _) (cons_congr (eqSymm (andEL hCs)) (eqRefl _)) (app_nil (termBelow_consT tb0 (tbv 703))))
            (app_congr (to900v 703) (to900v 713) (to900v 620) (to900v 703) (to900v 713) (to900v 711)
              (eqRefl _) (eqRefl _) (andER hCs) (andER (weakHead assumeHead))))
      · -- u = 621 :: 622: match heads and recurse via IH!
        haveP hGtU := allGt_elim_cons tb0 (tbv 621) (tbv 622)
          (allGt_congr (to900 tb0) (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 621) (tbv 622)))
            (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        haveP hExU := app_elim_cons 623 (by decide) (tbv 621) (tbv 622) (termBelow_consT tb0 (tbv 711)) (tbv 712)
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
          (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 712)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
        refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (isWord_not_free (by simp [Term.vars]))) (hFr1 623 (by omega) (by omega))) (hGNF 623 (Or.inl (by omega))) hExU ?_
        haveP hCs := cons_inj (eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) (andEL assumeHead))
        haveP hApU' := app_congr (to900v 622) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 623)
          (to900v 622) (to900 (termBelow_consT tb0 (tbv 711))) (to900v 620) (eqRefl _) (eqRefl _) (eqSymm (andER hCs)) (andER assumeHead)
        haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ _ v hv _ => by
            have hne703 : (703 : Nat) ≠ v := by omega
            simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, hne703, ↓reduceIte])
          (tbv 622) (tbv 711) (tbv 620) (tbv 713)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hOr := impE (impE (impE (impE hIH (andER (weakHead assumeHead))) (andER (weakHead hGtU))) hApU')
          (andER (weakHead (weakHead assumeHead)))
        let Δ3 := Form.and (.eq (.var 712) (consT (.var 621) (.var 623))) (App (.var 622) (consT .zero (.var 711)) (.var 623)) ::
            Form.and (.eq (.var 710) (consT (.var 621) (.var 622))) (IsWord (.var 622)) ::
            Form.and (.eq (.var 712) (consT (.var 702) (.var 620))) (App (.var 703) (.var 713) (.var 620)) ::
            [App (consT (.var 702) (.var 703)) (.var 713) (.var 712), App (.var 710) (consT .zero (.var 711)) (.var 712),
             AllGt .zero (.var 710), IsWord (.var 710),
             .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))),
             IsWord (.var 703)]
        have hFr820 : FreshInCtx 820 Δ3 :=
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                (isWord_not_free (by simp [Term.vars])))
              (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                  (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
                (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
                  (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                    (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
                        (freshInCtx_cons (by
                          intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                          rcases hFFV _ _ _ _ _ 820 hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h)
                          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))))))
        have hFr624 : FreshInCtx 624 Δ3 :=
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (isWord_not_free (by simp [Term.vars]))) (hFr1 624 (by omega) (by omega)))
        refine orE hOr ?_ ?_
        · refine exE_as 820 624 assumeHead
            (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (by decide)
            (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) hFr820) (hGNF 820 (Or.inr rfl))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))) hFr624)
            (hGNF 624 (Or.inl (by omega)))
            (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) ?_
          haveP hB : Form.and (IsWord (.var 624)) (.and (App (.var 703) (.var 624) (.var 622)) (App (.var 624) (consT .zero (.var 711)) (.var 713))) := by
            simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
              consT_subst, Term.subst, ↓reduceIte, show (703 : Nat) ≠ 820 by decide, show (622 : Nat) ≠ 820 by decide,
              show (711 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide] using assumeHead
          refine orIL (exI_below 820 (.var 624) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (tbv 624) ?_)
          simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
            consT_subst, Term.subst, ↓reduceIte, show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide,
            show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide]
          exact andI (andEL hB) (andI
            (app_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 624) (to900 (termBelow_consT (tbv 702) (tbv 622)))
              (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 624) (to900v 710) (eqRefl _) (eqRefl _)
              (eqTrans (cons_congr (weakHead (weakHead (andEL hCs))) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))))
              (app_cons (tbv 702) (tbv 703) (tbv 624) (tbv 622) (andEL (andER hB))))
            (andER (andER hB)))
        · refine exE_as 820 624 assumeHead
            (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (by decide)
            (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) hFr820) (hGNF 820 (Or.inr rfl))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))) hFr624)
            (hGNF 624 (Or.inl (by omega)))
            (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
          haveP hB : Form.and (IsWord (.var 624)) (.and (App (.var 622) (consT .zero (.var 624)) (.var 703)) (App (.var 624) (.var 713) (.var 711))) := by
            simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
              consT_subst, Term.subst, ↓reduceIte, show (622 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide,
              show (713 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide] using assumeHead
          refine orIR (exI_below 820 (.var 624) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (tbv 624) ?_)
          simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
            consT_subst, Term.subst, ↓reduceIte, show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide,
            show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide]
          exact andI (andEL hB) (andI
            (app_congr (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT tb0 (tbv 624))) (to900 (termBelow_consT (tbv 621) (tbv 703)))
              (to900v 710) (to900 (termBelow_consT tb0 (tbv 624))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
              (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqRefl _) (cons_congr (eqSymm (weakHead (weakHead (andEL hCs)))) (eqRefl _))
              (app_cons (tbv 621) (tbv 622) (termBelow_consT tb0 (tbv 624)) (tbv 703) (andEL (andER hB))))
            (andER (andER hB))))
    hp hu hv hM hq hWp
  exact impE (impE (impE (impE hR hWu) hGu) hApU) hApP

/-- Splitting `u ++ (0 :: v) = p ++ B ++ r` when `AllGt 0 u` and `AllGt 0 B`:
    either `p ++ B` stays inside `u` (`u = pB ++ ru2 ∧ r = ru2 ++ 0 :: v`),
    or `p` crosses `0` (`p = u ++ 0 :: pv ∧ v = pv ++ B ++ r`). -/
theorem app_split_allGt0_block {Γ : List Form} {u v p B pB r M : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hp : TermBelow 800 p) (hB : TermBelow 800 B)
    (hpB : TermBelow 800 pB) (hr : TermBelow 800 r) (hM : TermBelow 800 M)
    (hWu : Prov Γ (IsWord u)) (hWp : Prov Γ (IsWord p)) (hWB : Prov Γ (IsWord B))
    (hGu : Prov Γ (AllGt .zero u)) (hGB : Prov Γ (AllGt .zero B))
    (hApU : Prov Γ (App u (consT .zero v) M)) (hApPB : Prov Γ (App p B pB)) (hApM : Prov Γ (App pB r M)) :
    Prov Γ (.or
      (.ex 820 (.and (IsWord (.var 820)) (.and (App pB (.var 820) u) (App (.var 820) (consT .zero v) r))))
      (.ex 820 (.and (IsWord (.var 820)) (.and (App u (consT .zero (.var 820)) p)
        (.ex 821 (.and (App (.var 820) B (.var 821)) (App (.var 821) r v))))))) := by
  let Res (u_ v_ p_ B_ pB_ r_ : Term) : Form :=
    .or (.ex 820 (.and (IsWord (.var 820)) (.and (App pB_ (.var 820) u_) (App (.var 820) (consT .zero v_) r_))))
        (.ex 820 (.and (IsWord (.var 820)) (.and (App u_ (consT .zero (.var 820)) p_)
          (.ex 821 (.and (App (.var 820) B_ (.var 821)) (App (.var 821) r_ v_))))))
  have hResB : ∀ u_ v_ p_ B_ pB_ r_, AllBoundIn 800 906 (Res u_ v_ p_ B_ pB_ r_) := fun _ _ _ _ _ _ =>
    allBoundIn_or
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))))))
  have hResSub : ∀ u_ v_ p_ B_ pB_ r_ x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (Res u_ v_ p_ B_ pB_ r_).subst x s = Res (u_.subst x s) (v_.subst x s) (p_.subst x s) (B_.subst x s) (pB_.subst x s) (r_.subst x s) :=
    fun _ _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      have hne0 : (820 : Nat) ≠ x := by omega
      have hne1 : (821 : Nat) ≠ x := by omega
      simp only [Res, Form.or, Form.ex, Form.and, Form.subst, hne0, hne1, ↓reduceIte,
        isWord_subst _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]
  -- Close over 6 vars (u=700, v=710, p=711, B=712, pB=713, r=714) and ∀ 715 for M!
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsWord (.var 700)) (.imp (IsWord (.var 711)) (.imp (IsWord (.var 712))
        (.imp (AllGt .zero (.var 700)) (.imp (AllGt .zero (.var 712))
          (.imp (App (.var 711) (.var 712) (.var 713))
            (.imp (.ex 822 (.and (App (.var 700) (consT .zero (.var 710)) (.var 822)) (App (.var 713) (.var 714) (.var 822))))
              (Res (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _)
        (impI (impI (impI (impI (impI (impI (impI ?_))))))))))))
    let Δ0 := [
        .ex 822 (.and (App (.var 700) (consT .zero (.var 710)) (.var 822)) (App (.var 713) (.var 714) (.var 822))),
        App (.var 711) (.var 712) (.var 713), AllGt .zero (.var 712), AllGt .zero (.var 700),
        IsWord (.var 712), IsWord (.var 711), IsWord (.var 700)]
    have hFr0 : ∀ z, (620 ≤ z ∧ z ≤ 625) ∨ (820 ≤ z ∧ z ≤ 822) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (by
          by_cases h822 : z = 822
          · subst h822; exact not_mem_freeVars_ex_self 822 _
          · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))
    have hGNF : ∀ z, (620 ≤ z ∧ z ≤ 625) ∨ (820 ≤ z ∧ z ≤ 822) →
        z ∉ (Res (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)).freeVars := fun z hz =>
      not_mem_freeVars_or
        (by by_cases h0 : z = 820
            · subst h0; exact not_mem_freeVars_ex_self 820 _
            · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
                (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))))))
        (by by_cases h0 : z = 820
            · subst h0; exact not_mem_freeVars_ex_self 820 _
            · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
                (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
                  (by by_cases h1 : z = 821
                      · subst h1; exact not_mem_freeVars_ex_self 821 _
                      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
                          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))
    refine exE_as 822 620 assumeHead (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _)) (by decide)
      (hFr0 822 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
      (hFr0 620 (Or.inl (by omega))) (hGNF 620 (Or.inl (by omega)))
      (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
        (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    haveP hMs : Form.and (App (.var 700) (consT .zero (.var 710)) (.var 620)) (App (.var 713) (.var 714) (.var 620)) := by
      simpa only [Form.and, Form.subst, app_subst _ _ _ 822 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 822 by decide, show (713 : Nat) ≠ 822 by decide, show (714 : Nat) ≠ 822 by decide] using assumeHead
    let Δ1 := (Form.and (App (.var 700) (consT .zero (.var 710)) (.var 822)) (App (.var 713) (.var 714) (.var 822))).subst 822 (.var 620) :: Δ0
    have hFr1 : ∀ z, (621 ≤ z ∧ z ≤ 625) ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
          simp only [Form.and, Form.subst, app_subst _ _ _ 822 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
            show (700 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 822 by decide, show (713 : Nat) ≠ 822 by decide, show (714 : Nat) ≠ 822 by decide]
          exact not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (hFr0 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
    -- Form Br = B ++ r (var 621)
    refine exE 621 (hFr1 621 (Or.inl (by omega))) (hGNF 621 (Or.inl (by omega)))
      (app_total 621 (by decide) (tbv 712) (tbv 714) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
    haveP hApPBr := app_assoc_800 (tbv 711) (tbv 712) (tbv 714) (tbv 713) (tbv 621) (tbv 620)
      (weakHead (weakHead (weakHead assumeHead))) (andER (weakHead hMs)) assumeHead
    haveP hSplit := app_split_allGt0_prefix (tbv 711) (tbv 700) (tbv 710) (tbv 620) (tbv 621)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (andEL (weakHead hMs)) hApPBr
    let Δ2 := App (.var 712) (.var 714) (.var 621) :: Δ1
    have hFr2 : ∀ z, (622 ≤ z ∧ z ≤ 625) ∨ z = 820 → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr1 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr rfl))
    refine orE hSplit ?_ ?_
    · -- Case 1: p ++ ru = u and ru ++ 0::v = Br
      refine exE_as 820 622 assumeHead
        (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (by decide)
        (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr2 820 (Or.inr rfl))) (hGNF 820 (Or.inr (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))) (hFr2 622 (Or.inl (by omega))))
        (hGNF 622 (Or.inl (by omega)))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) ?_
      haveP hRu : Form.and (IsWord (.var 622)) (.and (App (.var 711) (.var 622) (.var 700)) (App (.var 622) (consT .zero (.var 710)) (.var 621))) := by
        simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
          consT_subst, Term.subst, ↓reduceIte, show (711 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide,
          show (710 : Nat) ≠ 820 by decide, show (621 : Nat) ≠ 820 by decide] using assumeHead
      haveP hGuRu := andER (allGt_app_inv tb0 (tbv 711) (tbv 622) (tbv 700)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (andEL (andER hRu))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      haveP hExRu2 := app_split_allGt0_rhs 623 (by decide) (tbv 712) (tbv 622) (tbv 710) (tbv 621) (tbv 714)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (andEL hRu) hGuRu (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (andER (andER hRu)) (weakHead (weakHead assumeHead))
      refine exE 623
        (freshInCtx_cons (by
            simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
              consT_subst, Term.subst, ↓reduceIte, show (711 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide,
              show (710 : Nat) ≠ 820 by decide, show (621 : Nat) ≠ 820 by decide]
            exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
            (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))))
            (hFr2 623 (Or.inl (by omega)))))
        (hGNF 623 (Or.inl (by omega))) hExRu2 ?_
      haveP hApPBu := app_assoc_rev (tbv 711) (tbv 712) (tbv 623) (tbv 713) (tbv 622) (tbv 700)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (andER assumeHead)) (andEL (andER (weakHead hRu)))
      refine orIL (exI_below 820 (.var 623) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (tbv 623) ?_)
      simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
        consT_subst, Term.subst, ↓reduceIte, show (713 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide,
        show (710 : Nat) ≠ 820 by decide, show (714 : Nat) ≠ 820 by decide]
      exact andI (andEL assumeHead) (andI hApPBu (andER (andER assumeHead)))
    · -- Case 2: u ++ 0::pv = p and pv ++ Br = v
      refine exE_as 820 622 assumeHead
        (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (by decide)
        (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr2 820 (Or.inr rfl))) (hGNF 820 (Or.inr (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))) (hFr2 622 (Or.inl (by omega))))
        (hGNF 622 (Or.inl (by omega)))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      haveP hPv : Form.and (IsWord (.var 622)) (.and (App (.var 700) (consT .zero (.var 622)) (.var 711)) (App (.var 622) (.var 621) (.var 710))) := by
        simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
          consT_subst, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide,
          show (621 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide] using assumeHead
      refine exE 623
        (freshInCtx_cons (by
            simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
              consT_subst, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide,
              show (621 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide]
            exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
            (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
              (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
            (hFr2 623 (Or.inl (by omega)))))
        (hGNF 623 (Or.inl (by omega)))
        (app_total 623 (by decide) (tbv 622) (tbv 712) (by simp [Term.vars]) (by simp [Term.vars]) (andEL hPv)) ?_
      haveP hPvBr := app_assoc_rev (tbv 622) (tbv 712) (tbv 714) (tbv 623) (tbv 621) (tbv 710)
        assumeHead (weakHead (weakHead (weakHead assumeHead))) (andER (andER (weakHead hPv)))
      refine orIR (exI_below 820 (.var 622) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))))) (tbv 622) ?_)
      simp only [Form.ex, Form.and, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
        isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst,
        show (700 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide,
        show (714 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide]
      refine andI (andEL (weakHead hPv)) (andI (andEL (andER (weakHead hPv))) ?_)
      refine exI_below 821 (.var 623) _ (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _)) (tbv 623) ?_
      simp only [Form.subst, app_subst _ _ _ 821 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (622 : Nat) ≠ 821 by decide, show (712 : Nat) ≠ 821 by decide, show (714 : Nat) ≠ 821 by decide, show (710 : Nat) ≠ 821 by decide]
      exact andI assumeHead hPvBr
  have hI := inst_closed_fn6 (Γ := Γ) (fun u' v' p' B' pB' r' =>
      .imp (IsWord u') (.imp (IsWord p') (.imp (IsWord B') (.imp (AllGt .zero u') (.imp (AllGt .zero B')
        (.imp (App p' B' pB') (.imp (.ex 822 (.and (App u' (consT .zero v') (.var 822)) (App pB' r' (.var 822))))
          (Res u' v' p' B' pB' r'))))))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _)
      (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_imp (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (hResB _ _ _ _ _ _))))))))
    (fun _ _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      have hne2 : (822 : Nat) ≠ x := by omega
      simp only [Form.ex, Form.and, Form.subst, hne2, ↓reduceIte,
        isWord_subst _ x hx9, allGt_subst _ _ x hx9, app_subst _ _ _ x hx9, consT_subst, hResSub _ _ _ _ _ _ x hx, Term.subst])
    hu hv hp hB hpB hr hCl
  have hExM : Prov Γ (.ex 822 (.and (App u (consT .zero v) (.var 822)) (App pB r (.var 822)))) := by
    refine exI_below 822 M _ (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _)) hM ?_
    simp only [Form.and, Form.subst, app_subst _ _ _ 822 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
      term_subst_of_not_free u 822 _ (termBelow_not_mem hu (by omega)),
      term_subst_of_not_free v 822 _ (termBelow_not_mem hv (by omega)),
      term_subst_of_not_free pB 822 _ (termBelow_not_mem hpB (by omega)),
      term_subst_of_not_free r 822 _ (termBelow_not_mem hr (by omega))]
    exact andI hApU hApM
  exact impE (impE (impE (impE (impE (impE (impE hI hWu) hWp) hWB) hGu) hGB) hApPB) hExM

/-- If `a ++ pv = p`, `p0 ++ [b] = p`, and `pv ≠ 0`, then `pv = pv0 ++ [b]` for some `IsWord pv0`. -/
theorem prev_le_suffix {Γ : List Form} {a pv p0 b p : Term}
    (ha : TermBelow 800 a) (hpv : TermBelow 800 pv) (hp0 : TermBelow 800 p0) (hb : TermBelow 800 b) (hp : TermBelow 800 p)
    (hWa : Prov Γ (IsWord a)) (hWpv : Prov Γ (IsWord pv)) (hWp0 : Prov Γ (IsWord p0))
    (hne : Prov Γ (.neg (.eq pv .zero)))
    (hAp1 : Prov Γ (App a pv p)) (hAp2 : Prov Γ (App p0 (consT b .zero) p)) :
    Prov Γ (.ex 820 (.and (IsWord (.var 820)) (App (.var 820) (consT b .zero) pv))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713
      (.imp (IsWord (.var 700)) (.imp (IsWord (.var 710)) (.imp (IsWord (.var 711))
        (.imp (.neg (.eq (.var 710) .zero)) (.imp (App (.var 700) (.var 710) (.var 713))
          (.imp (App (.var 711) (consT (.var 712) .zero) (.var 713))
            (.ex 820 (.and (IsWord (.var 820)) (App (.var 820) (consT (.var 712) .zero) (.var 710))))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI ?_))))))))))
    let Δ0 := [
        App (.var 711) (consT (.var 712) .zero) (.var 713), App (.var 700) (.var 710) (.var 713),
        .neg (.eq (.var 710) .zero), IsWord (.var 711), IsWord (.var 710), IsWord (.var 700)]
    have hFr0 : ∀ z, 620 ≤ z → z ≤ 627 → FreshInCtx z Δ0 := fun z _ _ =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
    have hGNF : ∀ z, 620 ≤ z → z ≤ 627 → z ∉ (Form.ex 820 (.and (IsWord (.var 820)) (App (.var 820) (consT (.var 712) .zero) (.var 710)))).freeVars := fun z _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
        (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))
    -- rev a (620), rev pv (621), rev p0 (622)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
      (rev_total 620 (by decide) (tbv 700) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
    let Δ1 := Rev (.var 700) (.var 620) :: Δ0
    have hFr1 : ∀ z, 621 ≤ z → z ≤ 627 → FreshInCtx z Δ1 := fun z _ _ =>
      freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 z (by omega) (by omega))
    refine exE 621 (hFr1 621 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
      (rev_total 621 (by decide) (tbv 710) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
    let Δ2 := Rev (.var 710) (.var 621) :: Δ1
    have hFr2 : ∀ z, 622 ≤ z → z ≤ 627 → FreshInCtx z Δ2 := fun z _ _ =>
      freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr1 z (by omega) (by omega))
    refine exE 622 (hFr2 622 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
      (rev_total 622 (by decide) (tbv 711) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
    let Δ3 := Rev (.var 711) (.var 622) :: Δ2
    have hFr3 : ∀ z, 623 ≤ z → z ≤ 627 → FreshInCtx z Δ3 := fun z _ _ =>
      freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr2 z (by omega) (by omega))
    -- Rev p (b :: rev p0) and App (rev pv) (rev a) (b :: rev p0)
    haveP hRevP := rev_snoc (tbv 711) (tbv 712) (tbv 713) (tbv 622)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead assumeHead))) assumeHead
    haveP hApRev := rev_app_inv (tbv 700) (tbv 710) (tbv 713) (tbv 620) (tbv 621) (termBelow_consT (tbv 712) (tbv 622))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) hRevP
    haveP hW621 := rev_isWord (tbv 710) (tbv 621)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead assumeHead)
    refine isWord_cases 623 624 (by decide) (by decide) (by decide) (tbv 621) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr3 623 (by omega) (by omega)) (hFr3 624 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) (hGNF 624 (by omega) (by omega))
      hW621 ?_ ?_
    · -- rev pv = 0 -> pv = 0, contradiction!
      haveP hRev2 := rev_rev (tbv 710) (tbv 621)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (weakHead (weakHead assumeHead))
      haveP hPv0 := rev_unique tb0 (tbv 710) tb0 isWord_nil
        (rev_congr (to900v 621) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) hRev2) rev_nil
      exact botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hPv0)
    · -- rev pv = 623 :: 624 -> 623 = b, rev 624 (625) satisfies App 625 [b] pv!
      let Δ4 := Form.and (.eq (.var 621) (consT (.var 623) (.var 624))) (IsWord (.var 624)) :: Δ3
      have hFr4 : ∀ z, 625 ≤ z → z ≤ 627 → FreshInCtx z Δ4 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega))) (hFr3 z (by omega) (by omega))
      haveP hExC := app_elim_cons 625 (by decide) (tbv 623) (tbv 624) (tbv 620) (termBelow_consT (tbv 712) (tbv 622))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
        (app_congr (to900v 621) (to900v 620) (to900 (termBelow_consT (tbv 712) (tbv 622)))
          (to900 (termBelow_consT (tbv 623) (tbv 624))) (to900v 620) (to900 (termBelow_consT (tbv 712) (tbv 622)))
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hApRev))
      refine exE 625 (hFr4 625 (by omega) (by omega)) (hGNF 625 (by omega) (by omega)) hExC ?_
      haveP hBeq := cons_injL (andEL assumeHead)
      let Δ5 := Form.and (.eq (consT (.var 712) (.var 622)) (consT (.var 623) (.var 625))) (App (.var 624) (.var 620) (.var 625)) :: Δ4
      have hFr5 : ∀ z, 626 ≤ z → z ≤ 627 → FreshInCtx z Δ5 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr4 z (by omega) (by omega))
      refine exE 626 (hFr5 626 (by omega) (by omega)) (hGNF 626 (by omega) (by omega))
        (rev_total 626 (by decide) (tbv 624) (by simp [Term.vars]) (andER (weakHead assumeHead))) ?_
      haveP hW626 := rev_isWord (tbv 624) (tbv 626) (andER (weakHead (weakHead assumeHead))) assumeHead
      refine exE 627 (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr5 627 (by omega) (by omega)))
        (hGNF 627 (by omega) (by omega))
        (app_total 627 (by decide) (tbv 626) (termBelow_consT (tbv 712) tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hW626) ?_
      haveP hRev627 := rev_cons (tbv 712) (tbv 624) (tbv 626) (tbv 627) (andER (weakHead (weakHead (weakHead assumeHead)))) (weakHead assumeHead) assumeHead
      haveP hRevPv' := rev_congr (to900v 621) (to900v 710) (to900 (termBelow_consT (tbv 712) (tbv 624))) (to900v 710)
        (eqTrans (andEL (weakHead (weakHead (weakHead assumeHead)))) (cons_congr (eqSymm (weakHead (weakHead hBeq))) (eqRefl _))) (eqRefl _)
        (rev_rev (tbv 710) (tbv 621)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hEqPv := rev_unique (termBelow_consT (tbv 712) (tbv 624)) (tbv 627) (tbv 710)
        (isWord_cons (tbv 712) (tbv 624) (andER (weakHead (weakHead (weakHead assumeHead))))) hRev627 hRevPv'
      refine exI_below 820 (.var 626) _ (allBoundIn_and (isWord_boundIn _) (app_boundIn _ _ _)) (tbv 626) ?_
      simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
        consT_subst, Term.subst, ↓reduceIte, show (712 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide]
      exact andI (weakHead hW626) (app_congr (to900v 626) (to900 (termBelow_consT (tbv 712) tb0)) (to900v 627)
        (to900v 626) (to900 (termBelow_consT (tbv 712) tb0)) (to900v 710) (eqRefl _) (eqRefl _) hEqPv assumeHead)
  have hI := inst_closed_fn5 (Γ := Γ) (fun a' pv' p0' b' p' =>
      .imp (IsWord a') (.imp (IsWord pv') (.imp (IsWord p0') (.imp (.neg (.eq pv' .zero))
        (.imp (App a' pv' p') (.imp (App p0' (consT b' .zero) p')
          (.ex 820 (.and (IsWord (.var 820)) (App (.var 820) (consT b' .zero) pv')))))))))
    (fun _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _)
      (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (app_boundIn _ _ _)))))))))
    (fun _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      have hne0 : (820 : Nat) ≠ x := by omega
      simp only [Form.ex, Form.and, Form.subst, hne0, ↓reduceIte, isWord_subst _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst])
    ha hpv hp0 hb hp hCl
  exact impE (impE (impE (impE (impE (impE hI hWa) hWpv) hWp0) hne) hAp1) hAp2

/-! ## 3. Lexicographic Worm Order `WormLtLex` and `WormLeLex` -/

def wormLtLexBody : HornBody :=
  .or
    (.ex 800 (.ex 801
      (.pure (.eq (.var hornV) (pairT .zero (consT (.var 800) (.var 801)))))))
    (.or
      (.ex 800 (.ex 801 (.ex 802 (.ex 803
        (.pure (.and (.eq (.var hornV) (pairT (consT (.var 800) (.var 801)) (consT (.var 802) (.var 803))))
                     (.lt (.var 800) (.var 802))))))))
      (.ex 800 (.ex 801 (.ex 802
        (.and (.pure (.eq (.var hornV) (pairT (consT (.var 800) (.var 801)) (consT (.var 800) (.var 802)))))
              (.req (pairT (.var 801) (.var 802))))))))

theorem wormLtLexBody_valid : wormLtLexBody.Valid [] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT vars_in_bound_zero (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
  · exact valid_pure_and_qf
      (Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
        (vars_in_bound_pairT
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))))
      (valid_pure_lt (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_pairT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))

def WormLtLex (u v : Term) : Form := hornDerivable wormLtLexBody (pairT u v)

def WormLeLex (u v : Term) : Form := .or (WormLtLex u v) (.eq u v)

theorem wormLtLex_boundIn (u v : Term) : AllBoundIn 800 906 (WormLtLex u v) :=
  hornDerivable_boundIn wormLtLexBody_valid _

theorem wormLtLex_freeVars (u v : Term) (z : Nat) (h : z ∈ (WormLtLex u v).freeVars) :
    z ∈ u.vars ∨ z ∈ v.vars :=
  (pairT_vars u v z).mp (hornDerivable_freeVars wormLtLexBody_valid _ z h)

theorem wormLtLex_not_free {u v : Term} {z : Nat} (h1 : z ∉ u.vars) (h2 : z ∉ v.vars) :
    z ∉ (WormLtLex u v).freeVars := fun hm => (wormLtLex_freeVars u v z hm).elim h1 h2

theorem wormLtLex_subst (u v : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (WormLtLex u v).subst x s = WormLtLex (u.subst x s) (v.subst x s) := by
  simpa only [WormLtLex, PAKit.Code.pairT_subst] using hornDerivable_subst wormLtLexBody_valid (pairT u v) hx s

theorem wormLeLex_boundIn (u v : Term) : AllBoundIn 800 906 (WormLeLex u v) :=
  allBoundIn_or (wormLtLex_boundIn u v) (allBoundIn_eq _ _ u v)

theorem wormLeLex_freeVars (u v : Term) (z : Nat) (h : z ∈ (WormLeLex u v).freeVars) :
    z ∈ u.vars ∨ z ∈ v.vars := by
  simp only [WormLeLex, Form.or, Form.freeVars, List.mem_append] at h
  rcases h with h | h | h
  · exact wormLtLex_freeVars u v z h
  · exact Or.inl h
  · exact Or.inr h

theorem wormLeLex_not_free {u v : Term} {z : Nat} (h1 : z ∉ u.vars) (h2 : z ∉ v.vars) :
    z ∉ (WormLeLex u v).freeVars := fun hm => (wormLeLex_freeVars u v z hm).elim h1 h2

theorem wormLeLex_subst (u v : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (WormLeLex u v).subst x s = WormLeLex (u.subst x s) (v.subst x s) := by
  simp only [WormLeLex, Form.or, Form.subst, wormLtLex_subst u v x hx]

theorem wormLtLex_eval_subst (t : Term) :
    (wormLtLexBody.eval (hornDerivable wormLtLexBody)).subst hornV t =
    .or (.ex 800 (.ex 801 (.eq t (pairT .zero (consT (.var 800) (.var 801))))))
        (.or (.ex 800 (.ex 801 (.ex 802 (.ex 803
                (.and (.eq t (pairT (consT (.var 800) (.var 801)) (consT (.var 802) (.var 803))))
                      (.lt (.var 800) (.var 802)))))))
             (.ex 800 (.ex 801 (.ex 802
                (.and (.eq t (pairT (consT (.var 800) (.var 801)) (consT (.var 800) (.var 802))))
                      (WormLtLex (.var 801) (.var 802))))))) := by
  change (Form.or (.ex 800 (.ex 801 (.eq (.var hornV) (pairT .zero (consT (.var 800) (.var 801))))))
    (.or (.ex 800 (.ex 801 (.ex 802 (.ex 803
            (.and (.eq (.var hornV) (pairT (consT (.var 800) (.var 801)) (consT (.var 802) (.var 803))))
                  (.lt (.var 800) (.var 802)))))))
         (.ex 800 (.ex 801 (.ex 802
            (.and (.eq (.var hornV) (pairT (consT (.var 800) (.var 801)) (consT (.var 800) (.var 802))))
                  (WormLtLex (.var 801) (.var 802)))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show (800 : Nat) ≠ hornV by decide, show (801 : Nat) ≠ hornV by decide,
    show (802 : Nat) ≠ hornV by decide, show (803 : Nat) ≠ hornV by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consT_subst, wormLtLex_subst _ _ hornV (Or.inl (by decide)), Term.subst]

theorem wormLtLex_congr {Γ : List Form} {u1 v1 u2 v2 : Term}
    (hu1 : TermOutside 900 906 u1) (hV1 : TermOutside 900 906 v1)
    (hu2 : TermOutside 900 906 u2) (hV2 : TermOutside 900 906 v2)
    (eu : Prov Γ (.eq u1 u2)) (ev : Prov Γ (.eq v1 v2))
    (h : Prov Γ (WormLtLex u1 v1)) : Prov Γ (WormLtLex u2 v2) :=
  hornDerivable_congr_any wormLtLexBody_valid (WormOpsPA.termOutside_pairT hu1 hV1) (WormOpsPA.termOutside_pairT hu2 hV2)
    (pair_congr eu ev) h

theorem wormLeLex_congr {Γ : List Form} {u1 v1 u2 v2 : Term}
    (hu1 : TermOutside 900 906 u1) (hV1 : TermOutside 900 906 v1)
    (hu2 : TermOutside 900 906 u2) (hV2 : TermOutside 900 906 v2)
    (eu : Prov Γ (.eq u1 u2)) (ev : Prov Γ (.eq v1 v2))
    (h : Prov Γ (WormLeLex u1 v1)) : Prov Γ (WormLeLex u2 v2) :=
  orE h (orIL (wormLtLex_congr hu1 hV1 hu2 hV2 (weakHead eu) (weakHead ev) assumeHead))
    (orIR (eqTrans (eqSymm (weakHead eu)) (eqTrans assumeHead (weakHead ev))))

theorem wormLtLex_nil_cons {Γ : List Form} {b ys : Term}
    (hb : TermBelow 800 b) (hys : TermBelow 800 ys) :
    Prov Γ (WormLtLex .zero (consT b ys)) := by
  refine horn_intro wormLtLexBody_valid (termBelow_pairT tb0 (termBelow_consT hb hys)) ?_
  rw [wormLtLex_eval_subst]; refine orIL ?_
  refine exI_below 800 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hb ?_
  simp only [Form.ex, Form.subst, show (801 : Nat) ≠ 800 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free b 800 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free ys 800 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 801 ys _ (allBoundIn_eq _ _ _ _) hys ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free b 801 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free ys 801 _ (termBelow_not_mem hys (by omega))]
  exact eqRefl _

theorem wormLtLex_cons_lt {Γ : List Form} {a xs b ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hb : TermBelow 800 b) (hys : TermBelow 800 ys)
    (hlt : Prov Γ (.lt a b)) : Prov Γ (WormLtLex (consT a xs) (consT b ys)) := by
  refine horn_intro wormLtLexBody_valid (termBelow_pairT (termBelow_consT ha hxs) (termBelow_consT hb hys)) ?_
  rw [wormLtLex_eval_subst]; refine orIR (orIL ?_)
  refine exI_below 800 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _))))) ha ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide,
    show (803 : Nat) ≠ 800 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free a 800 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 800 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free b 800 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free ys 800 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 801 xs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)))) hxs ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free a 801 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 801 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free b 801 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free ys 801 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 802 b _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _))) hb ?_
  simp only [Form.subst, show (803 : Nat) ≠ 802 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free a 802 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 802 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free b 802 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free ys 802 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 803 ys _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)) hys ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free a 803 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 803 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free b 803 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free ys 803 _ (termBelow_not_mem hys (by omega))]
  exact andI (eqRefl _) hlt

theorem wormLtLex_cons_eq {Γ : List Form} {a xs ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hlt : Prov Γ (WormLtLex xs ys)) : Prov Γ (WormLtLex (consT a xs) (consT a ys)) := by
  refine horn_intro wormLtLexBody_valid (termBelow_pairT (termBelow_consT ha hxs) (termBelow_consT ha hys)) ?_
  rw [wormLtLex_eval_subst]; refine orIR (orIR ?_)
  refine exI_below 800 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (wormLtLex_boundIn _ _)))) ha ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consT_subst, wormLtLex_subst _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 800 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 800 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 800 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 801 xs _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (wormLtLex_boundIn _ _))) hxs ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst,
    wormLtLex_subst _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 801 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 801 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 801 _ (termBelow_not_mem hys (by omega))]
  refine exI_below 802 ys _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (wormLtLex_boundIn _ _)) hys ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst,
    wormLtLex_subst _ _ 802 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 802 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 802 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 802 _ (termBelow_not_mem hys (by omega))]
  exact andI (eqRefl _) hlt

theorem wormLtLex_not_nil_right {Γ : List Form} {u : Term} (hu : TermBelow 800 u) :
    Prov Γ (.neg (WormLtLex u .zero)) := by
  have hCl : Prov [] (.all 700 (.neg (WormLtLex (.var 700) .zero))) := by
    refine allI 700 (freshInCtx_nil _) (negI ?_)
    haveP hE := horn_elim wormLtLexBody_valid (termBelow_pairT (tbv 700) tb0) assumeHead
    rw [wormLtLex_eval_subst] at hE
    refine orE hE ?_ (orE assumeHead ?_ ?_)
    · refine exE2 800 801
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
        (by decide) (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var 800) (.var 801)) (eqSymm (andER (pair_inj assumeHead)))
    · refine Stair28ToHardy.WormOpsPA.exE4 800 801 802 803
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _)))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _)))))))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (not_mem_freeVars_eq_pair (not_mem_pairT_vars (by simp [Term.vars]) (by simp [Term.vars]))
                (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
              (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))
            (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (by decide) (by decide) (by decide) (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var 802) (.var 803)) (eqSymm (andER (pair_inj (andEL assumeHead))))
    · refine exE3 800 801 802
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (by decide) (by decide) (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var 800) (.var 802)) (eqSymm (andER (pair_inj (andEL assumeHead))))
  exact inst_closed_fn1 (fun u' => .neg (WormLtLex u' .zero))
    (fun _ => allBoundIn_neg (wormLtLex_boundIn _ _))
    (fun _ x hx _ => by simp only [Form.subst, wormLtLex_subst _ _ x (hx.imp (by omega) id), Term.subst]) hu hCl

theorem wormLtLex_elim_cons_cons {Γ : List Form} {a xs b ys : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hb : TermBelow 800 b) (hys : TermBelow 800 ys)
    (h : Prov Γ (WormLtLex (consT a xs) (consT b ys))) :
    Prov Γ (.or (.lt a b) (.and (.eq a b) (WormLtLex xs ys))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (WormLtLex (consT (.var 700) (.var 710)) (consT (.var 711) (.var 712)))
        (.or (.lt (.var 700) (.var 711)) (.and (.eq (.var 700) (.var 711)) (WormLtLex (.var 710) (.var 712))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI ?_))))
    haveP hE := horn_elim wormLtLexBody_valid (termBelow_pairT (termBelow_consT (tbv 700) (tbv 710)) (termBelow_consT (tbv 711) (tbv 712))) assumeHead
    rw [wormLtLex_eval_subst] at hE
    have hGNF : ∀ z, 800 ≤ z → z ≤ 803 →
        z ∉ (Form.or (.lt (.var 700) (.var 711)) (.and (.eq (.var 700) (.var 711)) (WormLtLex (.var 710) (.var 712)))).freeVars := fun z _ _ =>
      not_mem_freeVars_or (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega)
        (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    have hHNF : ∀ z, 800 ≤ z → z ≤ 803 → z ∉ (WormLtLex (consT (.var 700) (.var 710)) (consT (.var 711) (.var 712))).freeVars := fun z _ _ =>
      wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    refine orE hE ?_ (orE assumeHead ?_ ?_)
    · refine exE2 800 801
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (hHNF 800 (by omega) (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (hHNF 801 (by omega) (by omega)) (freshInCtx_nil _)))
        (hGNF 800 (by omega) (by omega)) (hGNF 801 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (cons_ne_zero (.var 700) (.var 710)) (andEL (pair_inj assumeHead)))
    · refine Stair28ToHardy.WormOpsPA.exE4 800 801 802 803
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))
          (freshInCtx_cons (hHNF 800 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))
          (freshInCtx_cons (hHNF 801 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))))
          (freshInCtx_cons (hHNF 802 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _)))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _)))))))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
              (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))
            (freshInCtx_cons (hHNF 803 (by omega) (by omega)) (freshInCtx_nil _))))
        (hGNF 800 (by omega) (by omega)) (hGNF 801 (by omega) (by omega)) (hGNF 802 (by omega) (by omega)) (hGNF 803 (by omega) (by omega)) assumeHead ?_
      haveP hp := pair_inj (andEL assumeHead)
      exact orIL (ltRwL (.var 711) (eqSymm (cons_injL (andEL hp))) (ltRwR (.var 800) (eqSymm (cons_injL (andER hp))) (andER assumeHead)))
    · refine exE3 800 801 802
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))
          (freshInCtx_cons (hHNF 800 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))
          (freshInCtx_cons (hHNF 801 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))))
          (freshInCtx_cons (hHNF 802 (by omega) (by omega)) (freshInCtx_nil _))))
        (hGNF 800 (by omega) (by omega)) (hGNF 801 (by omega) (by omega)) (hGNF 802 (by omega) (by omega)) assumeHead ?_
      haveP hp := pair_inj (andEL assumeHead)
      haveP hc1 := cons_inj (andEL hp)
      haveP hc2 := cons_inj (andER hp)
      exact orIR (andI (eqTrans (andEL hc1) (eqSymm (andEL hc2)))
        (wormLtLex_congr (to900v 801) (to900v 802) (to900v 710) (to900v 712)
          (eqSymm (andER hc1)) (eqSymm (andER hc2)) (andER assumeHead)))
  have hI := inst_closed_fn4 (Γ := Γ) (fun a' xs' b' ys' =>
      .imp (WormLtLex (consT a' xs') (consT b' ys')) (.or (.lt a' b') (.and (.eq a' b') (WormLtLex xs' ys'))))
    (fun _ _ _ _ => allBoundIn_imp (wormLtLex_boundIn _ _) (allBoundIn_or (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (wormLtLex_boundIn _ _))))
    (fun _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      simp only [Form.or, Form.and, Form.subst, wormLtLex_subst _ _ x hx9, consT_subst])
    ha hxs hb hys hCl
  exact impE hI h

theorem wormLtLex_irrefl {Γ : List Form} {w : Term} (hw : TermBelow 800 w) (hW : Prov Γ (IsWord w)) :
    Prov Γ (.neg (WormLtLex w w)) :=
  word_ind_fn0 (fun x => .neg (WormLtLex x x))
    (fun _ => allBoundIn_neg (wormLtLex_boundIn _ _))
    (fun _ z hz => (wormLtLex_freeVars _ _ z hz).elim id id)
    (fun _ x hx _ => by simp only [Form.subst, wormLtLex_subst _ _ x (hx.imp (by omega) id)])
    (wormLtLex_not_nil_right tb0)
    (negI (orE (wormLtLex_elim_cons_cons (tbv 702) (tbv 703) (tbv 702) (tbv 703) assumeHead)
      (negE (ltIrrefl (.var 702)) assumeHead)
      (negE (weakHead (weakHead assumeHead)) (andER assumeHead))))
    hw hW

theorem wormLtLex_trans {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (hWw : Prov Γ (IsWord w))
    (h1 : Prov Γ (WormLtLex u v)) (h2 : Prov Γ (WormLtLex v w)) :
    Prov Γ (WormLtLex u w) := by
  let F (u_ v_ w_ : Term) : Form :=
    .imp (IsWord v_) (.imp (IsWord w_) (.imp (WormLtLex u_ v_) (.imp (WormLtLex v_ w_) (WormLtLex u_ w_))))
  have hFB : ∀ u_ v_ w_, AllBoundIn 800 906 (F u_ v_ w_) := fun _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (wormLtLex_boundIn _ _)
      (allBoundIn_imp (wormLtLex_boundIn _ _) (wormLtLex_boundIn _ _))))
  have hFFV : ∀ u_ v_ w_ z, z ∈ (F u_ v_ w_).freeVars → z ∈ u_.vars ∨ z ∈ v_.vars ∨ z ∈ w_.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · exact Or.inr (Or.inr (isWord_freeVars _ z h2))
    · rcases wormLtLex_freeVars _ _ z h3 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases wormLtLex_freeVars _ _ z h4 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · rcases wormLtLex_freeVars _ _ z h5 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
  have hFSub : ∀ u_ v_ w_ x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (F u_ v_ w_).subst x s = F (u_.subst x s) (v_.subst x s) (w_.subst x s) := fun _ _ _ x hx _ => by
    have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
    simp only [F, Form.subst, isWord_subst _ x hx9, wormLtLex_subst _ _ x hx9]
  have hR := word_ind_fn2 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI (impI ?_)))
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars])
        (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (weakHead (weakHead assumeHead))
        (botE (negE (wormLtLex_not_nil_right (tbv 710)) (wormLtLex_congr (to900v 710) (to900v 711) (to900v 710) (to900 tb0) (eqRefl _) assumeHead (weakHead assumeHead)))) ?_
      exact wormLtLex_congr (to900 tb0) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 tb0) (to900v 711)
        (eqRefl _) (eqSymm (andEL assumeHead)) (wormLtLex_nil_cons (tbv 620) (tbv 621)))
    (by
      refine impI (impI (impI (impI ?_)))
      let Δ0 := [
          WormLtLex (.var 710) (.var 711), WormLtLex (consT (.var 702) (.var 703)) (.var 710),
          IsWord (.var 711), IsWord (.var 710), .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)]
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 623 → FreshInCtx z Δ0 := fun z _ _ =>
        freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ z hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega)
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 623 → z ∉ (WormLtLex (consT (.var 702) (.var 703)) (.var 711)).freeVars := fun z _ _ =>
        wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr0 620 (by omega) (by omega)) (hFr0 621 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
        (weakHead (weakHead (weakHead assumeHead)))
        (botE (negE (wormLtLex_not_nil_right (termBelow_consT (tbv 702) (tbv 703)))
          (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 tb0)
            (eqRefl _) assumeHead (weakHead (weakHead assumeHead))))) ?_
      let Δ1 := Form.and (.eq (.var 710) (consT (.var 620) (.var 621))) (IsWord (.var 621)) :: Δ0
      have hFr1 : ∀ z, 622 ≤ z → z ≤ 623 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 622 623 (by decide) (by decide) (by decide) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 622 (by omega) (by omega)) (hFr1 623 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) (hGNF 623 (by omega) (by omega))
        (weakHead (weakHead (weakHead assumeHead)))
        (botE (negE (wormLtLex_not_nil_right (tbv 710))
          (wormLtLex_congr (to900v 710) (to900v 711) (to900v 710) (to900 tb0) (eqRefl _) assumeHead (weakHead (weakHead assumeHead))))) ?_
      haveP h1e := wormLtLex_elim_cons_cons (tbv 702) (tbv 703) (tbv 620) (tbv 621)
        (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710)
          (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 620) (tbv 621)))
          (eqRefl _) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      haveP h2e := wormLtLex_elim_cons_cons (tbv 620) (tbv 621) (tbv 622) (tbv 623)
        (wormLtLex_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 (termBelow_consT (tbv 622) (tbv 623)))
          (andEL (weakHead assumeHead)) (andEL assumeHead) (weakHead (weakHead assumeHead)))
      haveP hGoal : WormLtLex (consT (.var 702) (.var 703)) (consT (.var 622) (.var 623)) :=
        orE h1e
          (orE (weakHead h2e)
            (wormLtLex_cons_lt (tbv 702) (tbv 703) (tbv 622) (tbv 623) (ltTransCtx (weakHead assumeHead) assumeHead))
            (wormLtLex_cons_lt (tbv 702) (tbv 703) (tbv 622) (tbv 623) (ltRwR (.var 702) (andEL assumeHead) (weakHead assumeHead))))
          (orE (weakHead h2e)
            (wormLtLex_cons_lt (tbv 702) (tbv 703) (tbv 622) (tbv 623) (ltRwL (.var 622) (eqSymm (andEL (weakHead assumeHead))) assumeHead))
            (by
              haveP hIH := inst_all_fn2 (F (.var 703)) (fun _ _ => hFB _ _ _)
                (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
                (fun _ _ v hv _ => by simp only [hFSub _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
                (tbv 621) (tbv 623)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              haveP hSub := impE (impE (impE (impE hIH (andER (weakHead (weakHead (weakHead assumeHead)))))
                (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))) (andER assumeHead)
              exact wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 702) (tbv 623)))
                (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 622) (tbv 623)))
                (eqRefl _) (cons_congr (eqTrans (andEL (weakHead assumeHead)) (andEL assumeHead)) (eqRefl _))
                (wormLtLex_cons_eq (tbv 702) (tbv 703) (tbv 623) hSub)))
      exact wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 622) (tbv 623)))
        (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 711) (eqRefl _) (eqSymm (andEL assumeHead)) hGoal)
    hu hv hw hWu
  exact impE (impE (impE (impE hR hWv) hWw) h1) h2

theorem wormLtLex_asym {Γ : List Form} {u v : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (h : Prov Γ (WormLtLex u v)) :
    Prov Γ (.neg (WormLtLex v u)) :=
  negI (negE (wormLtLex_irrefl hu (weakHead hWu))
    (wormLtLex_trans hu hv hu (weakHead hWu) (weakHead hWv) (weakHead hWu) (weakHead h) assumeHead))

theorem wormLtLex_trichotomy {Γ : List Form} {u v : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) :
    Prov Γ (.or (WormLtLex u v) (.or (.eq u v) (WormLtLex v u))) := by
  let F (u_ v_ : Term) : Form := .imp (IsWord v_) (.or (WormLtLex u_ v_) (.or (.eq u_ v_) (WormLtLex v_ u_)))
  have hFB : ∀ u_ v_, AllBoundIn 800 906 (F u_ v_) := fun _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_or (wormLtLex_boundIn _ _) (allBoundIn_or (allBoundIn_eq _ _ _ _) (wormLtLex_boundIn _ _)))
  have hFFV : ∀ u_ v_ z, z ∈ (F u_ v_).freeVars → z ∈ u_.vars ∨ z ∈ v_.vars := fun _ _ z hz => by
    simp only [F, Form.or, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | (h3 | h4) | h5
    · exact Or.inr (isWord_freeVars _ z h1)
    · exact wormLtLex_freeVars _ _ z h2
    · exact Or.inl h3
    · exact Or.inr h4
    · exact (wormLtLex_freeVars _ _ z h5).symm
  have hFSub : ∀ u_ v_ x, (x < 800 ∨ 906 ≤ x) → ∀ s, (F u_ v_).subst x s = F (u_.subst x s) (v_.subst x s) := fun _ _ x hx _ => by
    have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
    simp only [F, Form.or, Form.subst, isWord_subst _ x hx9, wormLtLex_subst _ _ x hx9]
  have hR := word_ind_fn1 (Γ := Γ) F hFB hFFV hFSub
    (impI (isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      (not_mem_freeVars_or (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
      (not_mem_freeVars_or (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
      assumeHead
      (orIR (orIL (eqSymm assumeHead)))
      (orIL (wormLtLex_congr (to900 tb0) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 tb0) (to900v 710)
        (eqRefl _) (eqSymm (andEL assumeHead)) (wormLtLex_nil_cons (tbv 620) (tbv 621))))))
    (by
      refine impI ?_
      have hFr : ∀ z, 620 ≤ z → z ≤ 621 → FreshInCtx z [IsWord (.var 710), .all 710 (F (.var 703) (.var 710)), IsWord (.var 703)] := fun z _ _ =>
        freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ z hm.1 with h | h <;> simp [Term.vars] at h <;> omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 621 →
          z ∉ (Form.or (WormLtLex (consT (.var 702) (.var 703)) (.var 710))
                (.or (.eq (consT (.var 702) (.var 703)) (.var 710)) (WormLtLex (.var 710) (consT (.var 702) (.var 703))))).freeVars := fun z _ _ =>
        not_mem_freeVars_or (wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (not_mem_freeVars_or (not_mem_freeVars_eq_pair (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (wormLtLex_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 620 (by omega) (by omega)) (hFr 621 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
        assumeHead
        (orIR (orIR (wormLtLex_congr (to900 tb0) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703)))
          (eqSymm assumeHead) (eqRefl _) (wormLtLex_nil_cons (tbv 702) (tbv 703))))) ?_
      refine leOrGt (.var 702) (.var 620) ?_ ?_
      · refine ltSuccE assumeHead
          (orIL (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 620) (tbv 621)))
            (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (eqRefl _) (eqSymm (andEL (weakHead (weakHead assumeHead))))
            (wormLtLex_cons_lt (tbv 702) (tbv 703) (tbv 620) (tbv 621) assumeHead))) ?_
        haveP hIH := inst_all_fn1 (F (.var 703)) (fun _ => hFB _ _)
          (fun _ v hv _ => by simp only [hFSub _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 621) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        refine orE (impE hIH (andER (weakHead (weakHead assumeHead)))) ?_ (orE assumeHead ?_ ?_)
        · exact orIL (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 702) (tbv 621)))
            (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (eqRefl _)
            (eqTrans (cons_congr (weakHead assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))))
            (wormLtLex_cons_eq (tbv 702) (tbv 703) (tbv 621) assumeHead))
        · exact orIR (orIL (eqTrans (cons_congr (weakHead (weakHead assumeHead)) assumeHead)
            (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        · exact orIR (orIR (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 621))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (eqTrans (cons_congr (weakHead (weakHead assumeHead)) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (eqRefl _)
            (wormLtLex_cons_eq (tbv 702) (tbv 621) (tbv 703) assumeHead)))
      · exact orIR (orIR (wormLtLex_congr (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
          (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703)))
          (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (wormLtLex_cons_lt (tbv 620) (tbv 621) (tbv 702) (tbv 703) assumeHead))))
    hu hv hWu
  exact impE hR hWv

theorem wormLeLex_refl {Γ : List Form} (u : Term) : Prov Γ (WormLeLex u u) := orIR (eqRefl u)

theorem wormLeLex_nil_left {Γ : List Form} {v : Term} (hv : TermBelow 800 v) (hWv : Prov Γ (IsWord v)) :
    Prov Γ (WormLeLex .zero v) :=
  orE (wormLtLex_trichotomy tb0 hv isWord_nil hWv)
    (orIL assumeHead)
    (orE assumeHead (orIR assumeHead) (botE (negE (wormLtLex_not_nil_right hv) assumeHead)))

theorem wormLtLe_trans {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (hWw : Prov Γ (IsWord w))
    (h1 : Prov Γ (WormLtLex u v)) (h2 : Prov Γ (WormLeLex v w)) : Prov Γ (WormLtLex u w) :=
  orE h2 (wormLtLex_trans hu hv hw (weakHead hWu) (weakHead hWv) (weakHead hWw) (weakHead h1) assumeHead)
    (wormLtLex_congr (to900 hu) (to900 hv) (to900 hu) (to900 hw) (eqRefl _) assumeHead (weakHead h1))

theorem wormLeLt_trans {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (hWw : Prov Γ (IsWord w))
    (h1 : Prov Γ (WormLeLex u v)) (h2 : Prov Γ (WormLtLex v w)) : Prov Γ (WormLtLex u w) :=
  orE h1 (wormLtLex_trans hu hv hw (weakHead hWu) (weakHead hWv) (weakHead hWw) assumeHead (weakHead h2))
    (wormLtLex_congr (to900 hv) (to900 hw) (to900 hu) (to900 hw) (eqSymm assumeHead) (eqRefl _) (weakHead h2))

theorem wormLeLex_trans {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (hWw : Prov Γ (IsWord w))
    (h1 : Prov Γ (WormLeLex u v)) (h2 : Prov Γ (WormLeLex v w)) : Prov Γ (WormLeLex u w) :=
  orE h1 (orIL (wormLtLe_trans hu hv hw (weakHead hWu) (weakHead hWv) (weakHead hWw) assumeHead (weakHead h2)))
    (wormLeLex_congr (to900 hv) (to900 hw) (to900 hu) (to900 hw) (eqSymm assumeHead) (eqRefl _) (weakHead h2))

theorem wormLtLex_app_left {Γ : List Form} {p u v pu pv : Term}
    (hp : TermBelow 800 p) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hpu : TermBelow 800 pu) (hpv : TermBelow 800 pv)
    (hWp : Prov Γ (IsWord p)) (hApU : Prov Γ (App p u pu)) (hApV : Prov Γ (App p v pv)) (hLt : Prov Γ (WormLtLex u v)) :
    Prov Γ (WormLtLex pu pv) := by
  let F (p_ u_ v_ pu_ pv_ : Term) : Form :=
    .imp (App p_ u_ pu_) (.imp (App p_ v_ pv_) (.imp (WormLtLex u_ v_) (WormLtLex pu_ pv_)))
  have hFB : ∀ a b c d e, AllBoundIn 800 906 (F a b c d e) := fun _ _ _ _ _ =>
    allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (wormLtLex_boundIn _ _) (wormLtLex_boundIn _ _)))
  have hFFV : ∀ a b c d e z, z ∈ (F a b c d e).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4
    · rcases app_freeVars _ _ _ z h1 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases app_freeVars _ _ _ z h2 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases wormLtLex_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    · rcases wormLtLex_freeVars _ _ z h4 with h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hFSub : ∀ a b c d e x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (F a b c d e).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) (e.subst x s) := fun _ _ _ _ _ x hx _ => by
    have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
    simp only [F, Form.subst, app_subst _ _ _ x hx9, wormLtLex_subst _ _ x hx9]
  have hR := word_ind_fn4 (Γ := Γ) F hFB hFFV hFSub
    (impI (impI (impI (wormLtLex_congr (to900v 710) (to900v 711) (to900v 712) (to900v 713)
      (eqSymm (app_elim_nil (tbv 710) (tbv 712) (weakHead (weakHead assumeHead))))
      (eqSymm (app_elim_nil (tbv 711) (tbv 713) (weakHead assumeHead))) assumeHead))))
    (by
      refine impI (impI (impI ?_))
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 621 → FreshInCtx z [
          WormLtLex (.var 710) (.var 711), App (consT (.var 702) (.var 703)) (.var 711) (.var 713),
          App (consT (.var 702) (.var 703)) (.var 710) (.var 712),
          .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)] := fun z _ _ =>
        freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ _ z hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 621 → z ∉ (WormLtLex (.var 712) (.var 713)).freeVars := fun z _ _ =>
        wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 712)
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr0 621 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega))
        (app_elim_cons 621 (by decide) (tbv 702) (tbv 703) (tbv 711) (tbv 713)
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))) ?_
      haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
        (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (tbv 620) (tbv 621) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hSub := impE (impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)) (weakHead (weakHead assumeHead))
      exact wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900 (termBelow_consT (tbv 702) (tbv 621)))
        (to900v 712) (to900v 713) (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL assumeHead))
        (wormLtLex_cons_eq (tbv 702) (tbv 620) (tbv 621) hSub))
    hp hu hv hpu hpv hWp
  exact impE (impE (impE hR hApU) hApV) hLt

theorem wormLeLex_app_left {Γ : List Form} {p u v pu pv : Term}
    (hp : TermBelow 800 p) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hpu : TermBelow 800 pu) (hpv : TermBelow 800 pv)
    (hWp : Prov Γ (IsWord p)) (hApU : Prov Γ (App p u pu)) (hApV : Prov Γ (App p v pv)) (hLe : Prov Γ (WormLeLex u v)) :
    Prov Γ (WormLeLex pu pv) :=
  orE hLe (orIL (wormLtLex_app_left hp hu hv hpu hpv (weakHead hWp) (weakHead hApU) (weakHead hApV) assumeHead))
    (orIR (app_unique hp hv hpu hpv (weakHead hWp)
      (app_congr (to900 hp) (to900 hu) (to900 hpu) (to900 hp) (to900 hv) (to900 hpu) (eqRefl _) assumeHead (eqRefl _) (weakHead hApU))
      (weakHead hApV)))

theorem wormLeLex_app_right {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (hAp : Prov Γ (App u v w)) :
    Prov Γ (WormLeLex u w) :=
  wormLeLex_app_left hu tb0 hv hu hw hWu (app_nil_right hu hWu) hAp (wormLeLex_nil_left hv hWv)

/-- If `AllGt 0 v` and `WormLtLex u v`, then `WormLtLex (u ++ 0 :: r) v`. -/
theorem wormLtLex_append_zero_lt_of_allGt0 {Γ : List Form} {u v r ur : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hr : TermBelow 800 r) (hur : TermBelow 800 ur)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v)) (hGv : Prov Γ (AllGt .zero v))
    (hLt : Prov Γ (WormLtLex u v)) (hAp : Prov Γ (App u (consT .zero r) ur)) :
    Prov Γ (WormLtLex ur v) := by
  let F (u_ v_ r_ ur_ : Term) : Form :=
    .imp (IsWord v_) (.imp (AllGt .zero v_) (.imp (WormLtLex u_ v_) (.imp (App u_ (consT .zero r_) ur_) (WormLtLex ur_ v_))))
  have hFB : ∀ a b c d, AllBoundIn 800 906 (F a b c d) := fun _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (wormLtLex_boundIn _ _)
      (allBoundIn_imp (app_boundIn _ _ _) (wormLtLex_boundIn _ _))))
  have hFFV : ∀ a b c d z, z ∈ (F a b c d).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · rcases allGt_freeVars _ _ z h2 with h | h; simp [Term.vars] at h; exact Or.inr (Or.inl h)
    · rcases wormLtLex_freeVars _ _ z h3 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases app_freeVars _ _ _ z h4 with h | h | h
      · exact Or.inl h
      · rcases (pairT_vars .zero _ z).mp h with h | h; simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases wormLtLex_freeVars _ _ z h5 with h | h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inl h)
  have hFSub : ∀ a b c d x, (x < 800 ∨ 906 ≤ x) → ∀ s, (F a b c d).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) :=
    fun _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      simp only [F, Form.subst, isWord_subst _ x hx9, allGt_subst _ _ x hx9, wormLtLex_subst _ _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]
  have hR := word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI (impI ?_)))
      haveP hUr := app_elim_nil (termBelow_consT tb0 (tbv 711)) (tbv 712) assumeHead
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (weakHead (weakHead (weakHead assumeHead)))
        (botE (negE (wormLtLex_not_nil_right tb0) (wormLtLex_congr (to900 tb0) (to900v 710) (to900 tb0) (to900 tb0) (eqRefl _) assumeHead (weakHead (weakHead assumeHead))))) ?_
      haveP hGt := allGt_elim_cons tb0 (tbv 620) (tbv 621)
        (allGt_congr (to900 tb0) (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 620) (tbv 621))) (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead))))
      exact wormLtLex_congr (to900 (termBelow_consT tb0 (tbv 711))) (to900 (termBelow_consT (tbv 620) (tbv 621)))
        (to900v 712) (to900v 710) (eqSymm (weakHead hUr)) (eqSymm (andEL assumeHead))
        (wormLtLex_cons_lt tb0 (tbv 711) (tbv 620) (tbv 621) (andEL hGt)))
    (by
      refine impI (impI (impI (impI ?_)))
      let Δ0 := [
          App (consT (.var 702) (.var 703)) (consT .zero (.var 711)) (.var 712),
          WormLtLex (consT (.var 702) (.var 703)) (.var 710), AllGt .zero (.var 710), IsWord (.var 710),
          .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 622 → FreshInCtx z Δ0 := fun z _ _ =>
        freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ z hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 622 → z ∉ (WormLtLex (.var 712) (.var 710)).freeVars := fun z _ _ =>
        wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (termBelow_consT tb0 (tbv 711)) (tbv 712)
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) assumeHead) ?_
      let Δ1 := Form.and (.eq (.var 712) (consT (.var 702) (.var 620))) (App (.var 703) (consT .zero (.var 711)) (.var 620)) :: Δ0
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 622 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (botE (negE (wormLtLex_not_nil_right (termBelow_consT (tbv 702) (tbv 703)))
          (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 tb0)
            (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
      haveP hGt := allGt_elim_cons tb0 (tbv 621) (tbv 622)
        (allGt_congr (to900 tb0) (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 621) (tbv 622)))
          (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hLe := wormLtLex_elim_cons_cons (tbv 702) (tbv 703) (tbv 621) (tbv 622)
        (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710)
          (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 621) (tbv 622)))
          (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead))))
      refine orE hLe
        (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900 (termBelow_consT (tbv 621) (tbv 622)))
          (to900v 712) (to900v 710) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL (weakHead assumeHead)))
          (wormLtLex_cons_lt (tbv 702) (tbv 620) (tbv 621) (tbv 622) assumeHead)) ?_
      haveP hIH := inst_all_fn3 (F (.var 703)) (fun _ _ _ => hFB _ _ _ _)
        (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv _ => by simp only [hFSub _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 622) (tbv 711) (tbv 620) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      haveP hSub := impE (impE (impE (impE hIH (andER (weakHead assumeHead))) (andER (weakHead hGt))) (andER assumeHead))
        (andER (weakHead (weakHead assumeHead)))
      exact wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900 (termBelow_consT (tbv 702) (tbv 622)))
        (to900v 712) (to900v 710) (eqSymm (andEL (weakHead (weakHead assumeHead))))
        (eqTrans (cons_congr (andEL assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead))))
        (wormLtLex_cons_eq (tbv 702) (tbv 620) (tbv 622) hSub))
    hu hv hr hur hWu
  exact impE (impE (impE (impE hR hWv) hGv) hLt) hAp

theorem incrWorm_ltLex {Γ : List Form} {u v u' v' : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hu' : TermBelow 800 u') (hv' : TermBelow 800 v')
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v))
    (hIu : Prov Γ (IncrWorm u u')) (hIv : Prov Γ (IncrWorm v v')) (hLt : Prov Γ (WormLtLex u v)) :
    Prov Γ (WormLtLex u' v') := by
  let F (u_ v_ u'_ v'_ : Term) : Form :=
    .imp (IsWord v_) (.imp (IncrWorm u_ u'_) (.imp (IncrWorm v_ v'_) (.imp (WormLtLex u_ v_) (WormLtLex u'_ v'_))))
  have hFB : ∀ a b c d, AllBoundIn 800 906 (F a b c d) := fun _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _)
      (allBoundIn_imp (wormLtLex_boundIn _ _) (wormLtLex_boundIn _ _))))
  have hFFV : ∀ a b c d z, z ∈ (F a b c d).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · rcases incrWorm_freeVars _ _ z h2 with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))
    · rcases incrWorm_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))
    · rcases wormLtLex_freeVars _ _ z h4 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases wormLtLex_freeVars _ _ z h5 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
  have hFSub : ∀ a b c d x, (x < 800 ∨ 906 ≤ x) → ∀ s, (F a b c d).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) :=
    fun _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      simp only [F, Form.subst, isWord_subst _ x hx9, incrWorm_subst _ _ x hx9, wormLtLex_subst _ _ x hx9]
  have hR := word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI (impI ?_)))
      haveP hU' := incrWorm_elim_nil (tbv 711) (weakHead (weakHead assumeHead))
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 622 → FreshInCtx z [WormLtLex .zero (.var 710), IncrWorm (.var 710) (.var 712), IncrWorm .zero (.var 711), IsWord (.var 710)] := fun z _ _ =>
        freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 622 → z ∉ (WormLtLex (.var 711) (.var 712)).freeVars := fun z _ _ =>
        wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr0 620 (by omega) (by omega)) (hFr0 621 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
        (weakHead (weakHead (weakHead assumeHead)))
        (botE (negE (wormLtLex_not_nil_right tb0) (wormLtLex_congr (to900 tb0) (to900v 710) (to900 tb0) (to900 tb0) (eqRefl _) assumeHead (weakHead assumeHead)))) ?_
      haveP hEx := incrWorm_elim_cons 622 (by decide) (tbv 620) (tbv 621) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (incrWorm_congr (to900v 710) (to900v 712) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 712) (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (isWord_not_free (by simp [Term.vars]))) (hFr0 622 (by omega) (by omega))) (hGNF 622 (by omega) (by omega)) hEx ?_
      exact wormLtLex_congr (to900 tb0) (to900 (termBelow_consT (termBelow_succ (tbv 620)) (tbv 622)))
        (to900v 711) (to900v 712) (eqSymm (weakHead (weakHead hU'))) (eqSymm (andEL assumeHead))
        (wormLtLex_nil_cons (termBelow_succ (tbv 620)) (tbv 622)))
    (by
      refine impI (impI (impI (impI ?_)))
      let Δ0 := [
          WormLtLex (consT (.var 702) (.var 703)) (.var 710), IncrWorm (.var 710) (.var 712),
          IncrWorm (consT (.var 702) (.var 703)) (.var 711), IsWord (.var 710),
          .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 623 → FreshInCtx z Δ0 := fun z _ _ =>
        freshInCtx_cons (wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ z hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 623 → z ∉ (WormLtLex (.var 711) (.var 712)).freeVars := fun z _ _ =>
        wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (incrWorm_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))) ?_
      let Δ1 := Form.and (.eq (.var 711) (consT (.succ (.var 702)) (.var 620))) (IncrWorm (.var 703) (.var 620)) :: Δ0
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 623 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (botE (negE (wormLtLex_not_nil_right (termBelow_consT (tbv 702) (tbv 703)))
          (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 tb0)
            (eqRefl _) assumeHead (weakHead (weakHead assumeHead))))) ?_
      haveP hExV := incrWorm_elim_cons 623 (by decide) (tbv 621) (tbv 622) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (incrWorm_congr (to900v 710) (to900v 712) (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900v 712)
          (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (isWord_not_free (by simp [Term.vars]))) (hFr1 623 (by omega) (by omega))) (hGNF 623 (by omega) (by omega)) hExV ?_
      haveP hLe := wormLtLex_elim_cons_cons (tbv 702) (tbv 703) (tbv 621) (tbv 622)
        (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710)
          (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 621) (tbv 622)))
          (eqRefl _) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      refine orE hLe
        (wormLtLex_congr (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 620))) (to900 (termBelow_consT (termBelow_succ (tbv 621)) (tbv 623)))
          (to900v 711) (to900v 712) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead assumeHead)))
          (wormLtLex_cons_lt (termBelow_succ (tbv 702)) (tbv 620) (termBelow_succ (tbv 621)) (tbv 623) (succLtSucc assumeHead))) ?_
      haveP hIH := inst_all_fn3 (F (.var 703)) (fun _ _ _ => hFB _ _ _ _)
        (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv _ => by simp only [hFSub _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 622) (tbv 620) (tbv 623) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      haveP hSub := impE (impE (impE (impE hIH (andER (weakHead (weakHead assumeHead))))
        (andER (weakHead (weakHead (weakHead assumeHead))))) (andER (weakHead assumeHead))) (andER assumeHead)
      exact wormLtLex_congr (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 620)))
        (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 623))) (to900v 711) (to900v 712)
        (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead)))))
        (eqTrans (cons_congr (congrSucc (andEL assumeHead)) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead))))
        (wormLtLex_cons_eq (termBelow_succ (tbv 702)) (tbv 620) (tbv 623) hSub))
    hu hv hu' hv' hWu
  exact impE (impE (impE (impE hR hWv) hIu) hIv) hLt

theorem allZero_of_leLex_allZero {Γ : List Form} {u v : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v)
    (hWu : Prov Γ (IsWord u)) (hLe : Prov Γ (WormLeLex u v)) (hZ : Prov Γ (AllZero v)) :
    Prov Γ (AllZero u) := by
  let F (u_ v_ : Term) : Form := .imp (WormLeLex u_ v_) (.imp (AllZero v_) (AllZero u_))
  have hFB : ∀ a b, AllBoundIn 800 906 (F a b) := fun _ _ =>
    allBoundIn_imp (wormLeLex_boundIn _ _) (allBoundIn_imp (allZero_boundIn _) (allZero_boundIn _))
  have hFFV : ∀ a b z, z ∈ (F a b).freeVars → z ∈ a.vars ∨ z ∈ b.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · exact wormLeLex_freeVars _ _ z h1
    · exact Or.inr (allZero_freeVars _ z h2)
    · exact Or.inl (allZero_freeVars _ z h3)
  have hFSub : ∀ a b x, (x < 800 ∨ 906 ≤ x) → ∀ s, (F a b).subst x s = F (a.subst x s) (b.subst x s) := fun _ _ x hx _ => by
    have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
    simp only [F, Form.subst, wormLeLex_subst _ _ x hx9, allZero_subst _ x hx9]
  have hR := word_ind_fn1 (Γ := Γ) F hFB hFFV hFSub
    (impI (impI allZero_nil))
    (by
      refine impI (impI ?_)
      refine orE (weakHead assumeHead) ?_
        (allZero_congr (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703))) (eqSymm assumeHead) (weakHead assumeHead))
      have hFr : ∀ z, 620 ≤ z → z ≤ 621 → FreshInCtx z [
          WormLtLex (consT (.var 702) (.var 703)) (.var 710), AllZero (.var 710),
          WormLeLex (consT (.var 702) (.var 703)) (.var 710), .all 710 (F (.var 703) (.var 710)), IsWord (.var 703)] := fun z _ _ =>
        freshInCtx_cons (wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (allZero_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (wormLeLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ z hm.1 with h | h <;> simp [Term.vars] at h <;> omega)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 621 → z ∉ (AllZero (consT (.var 702) (.var 703))).freeVars := fun z _ _ =>
        allZero_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 620 (by omega) (by omega)) (hFr 621 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
        (allZero_isWord (tbv 710) (weakHead assumeHead))
        (botE (negE (wormLtLex_not_nil_right (termBelow_consT (tbv 702) (tbv 703)))
          (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 tb0)
            (eqRefl _) assumeHead (weakHead assumeHead)))) ?_
      haveP hZc := allZero_elim_cons (tbv 620) (tbv 621)
        (allZero_congr (to900v 710) (to900 (termBelow_consT (tbv 620) (tbv 621))) (andEL assumeHead) (weakHead (weakHead assumeHead)))
      haveP hLe := wormLtLex_elim_cons_cons (tbv 702) (tbv 703) (tbv 620) (tbv 621)
        (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710)
          (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 620) (tbv 621)))
          (eqRefl _) (andEL assumeHead) (weakHead assumeHead))
      refine orE hLe
        (botE (negE (ltZeroCtx (.var 702)) (ltRwR (.var 702) (weakHead (andEL hZc)) assumeHead))) ?_
      haveP hIH := inst_all_fn1 (F (.var 703)) (fun _ => hFB _ _)
        (fun _ v hv _ => by simp only [hFSub _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 621) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      exact allZero_congr (to900 (termBelow_consT tb0 (tbv 703))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
        (cons_congr (eqSymm (eqTrans (andEL assumeHead) (weakHead (andEL hZc)))) (eqRefl _))
        (allZero_cons (tbv 703) (impE (impE hIH (orIL (andER assumeHead))) (weakHead (andER hZc)))))
    hu hv hWu
  exact impE (impE hR hLe) hZ

theorem le_stripped_of_le_app_allZero {Γ : List Form} {y m z cand : Term}
    (hy : TermBelow 800 y) (hm : TermBelow 800 m) (hz : TermBelow 800 z) (hc : TermBelow 800 cand)
    (hWy : Prov Γ (IsWord y)) (hWm : Prov Γ (IsWord m))
    (hEnd : Prov Γ (EndsNonZero m)) (hZz : Prov Γ (AllZero z))
    (hAp : Prov Γ (App y z cand)) (hLe : Prov Γ (WormLeLex m cand)) :
    Prov Γ (WormLeLex m y) := by
  let F (y_ m_ z_ cand_ : Term) : Form :=
    .imp (IsWord m_) (.imp (EndsNonZero m_) (.imp (AllZero z_) (.imp (App y_ z_ cand_)
      (.imp (WormLeLex m_ cand_) (.neg (WormLtLex y_ m_))))))
  have hFB : ∀ a b c d, AllBoundIn 800 906 (F a b c d) := fun _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (endsNonZero_boundIn _) (allBoundIn_imp (allZero_boundIn _)
      (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (wormLeLex_boundIn _ _) (allBoundIn_neg (wormLtLex_boundIn _ _))))))
  have hFFV : ∀ a b c d u, u ∈ (F a b c d).freeVars → u ∈ a.vars ∨ u ∈ b.vars ∨ u ∈ c.vars ∨ u ∈ d.vars := fun _ _ _ _ u hu => by
    simp only [F, Form.freeVars, List.mem_append] at hu
    rcases hu with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inr (Or.inl (isWord_freeVars _ u h1))
    · exact Or.inr (Or.inl (endsNonZero_freeVars _ u h2))
    · exact Or.inr (Or.inr (Or.inl (allZero_freeVars _ u h3)))
    · rcases app_freeVars _ _ _ u h4 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
    · rcases wormLeLex_freeVars _ _ u h5 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))
    · rcases wormLtLex_freeVars _ _ u h6 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  have hFSub : ∀ a b c d x, (x < 800 ∨ 906 ≤ x) → ∀ s, (F a b c d).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) :=
    fun _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      have hx8 : x < 830 ∨ (832 ≤ x ∧ x < 900) ∨ 906 ≤ x := (by omega)
      simp only [F, Form.subst, isWord_subst _ x hx9, endsNonZero_subst _ x hx8, allZero_subst _ x hx9,
        app_subst _ _ _ x hx9, wormLeLex_subst _ _ x hx9, wormLtLex_subst _ _ x hx9]
  have hNeg : Prov Γ (.neg (WormLtLex y m)) :=
    impE (impE (impE (impE (impE
      (word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub
        (by
          refine impI (impI (impI (impI (impI (negI ?_)))))
          haveP hZc := allZero_congr (to900v 711) (to900v 712) (eqSymm (app_elim_nil (tbv 711) (tbv 712) (weakHead (weakHead assumeHead))))
            (weakHead (weakHead (weakHead assumeHead)))
          exact negE (endsNonZero_not_allZero (tbv 710) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
            (allZero_of_leLex_allZero (tbv 710) (tbv 712) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead assumeHead) hZc))
        (by
          refine impI (impI (impI (impI (impI (negI ?_)))))
          let Δ0 := [
              WormLtLex (consT (.var 702) (.var 703)) (.var 710), WormLeLex (.var 710) (.var 712),
              App (consT (.var 702) (.var 703)) (.var 711) (.var 712), AllZero (.var 711), EndsNonZero (.var 710), IsWord (.var 710),
              .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
          have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u _ _ =>
            freshInCtx_cons (wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (freshInCtx_cons (wormLeLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (freshInCtx_cons (allZero_not_free (by simp [Term.vars]; omega))
                    (freshInCtx_cons (endsNonZero_not_free (by simp [Term.vars]; omega))
                      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                        (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
                          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))))
          refine exE 620 (hFr0 620 (by omega) (by omega)) (by decide)
            (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 711) (tbv 712)
              (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))) ?_
          let Δ1 := Form.and (.eq (.var 712) (consT (.var 702) (.var 620))) (App (.var 703) (.var 711) (.var 620)) :: Δ0
          have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u _ _ =>
            freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr0 u (by omega) (by omega))
          refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
            (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (by decide) (by decide)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (negE (wormLtLex_not_nil_right (termBelow_consT (tbv 702) (tbv 703)))
              (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 tb0)
                (eqRefl _) assumeHead (weakHead (weakHead assumeHead)))) ?_
          haveP hLtY := wormLtLex_elim_cons_cons (tbv 702) (tbv 703) (tbv 621) (tbv 622)
            (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 710)
              (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 621) (tbv 622)))
              (eqRefl _) (andEL assumeHead) (weakHead (weakHead assumeHead)))
          haveP hLeM := wormLeLex_congr (to900v 710) (to900v 712)
            (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT (tbv 702) (tbv 620)))
            (andEL assumeHead) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))
          -- Either 621 < 702 or (621 = 702 ∧ WormLeLex 622 620)
          haveP hLeSplit : Form.or (.lt (.var 621) (.var 702)) (.and (.eq (.var 621) (.var 702)) (WormLeLex (.var 622) (.var 620))) :=
            orE hLeM
              (orE (wormLtLex_elim_cons_cons (tbv 621) (tbv 622) (tbv 702) (tbv 620) assumeHead)
                (orIL assumeHead) (orIR (andI (andEL assumeHead) (orIL (andER assumeHead)))))
              (orIR (andI (cons_injL assumeHead) (orIR (cons_injR assumeHead))))
          refine orE hLtY
            (orE (weakHead hLeSplit) (negE (ltIrrefl (.var 702)) (ltTransCtx (weakHead assumeHead) assumeHead))
              (negE (ltIrrefl (.var 702)) (ltRwR (.var 702) (andEL assumeHead) (weakHead assumeHead))))
            (orE (weakHead hLeSplit) (negE (ltIrrefl (.var 702)) (ltRwL (.var 702) (eqSymm (andEL (weakHead assumeHead))) assumeHead)) ?_)
          -- Now 702 = 621, WormLtLex 703 622, WormLeLex 622 620!
          haveP h622ne : Form.neg (.eq (.var 622) .zero) := negI (negE (wormLtLex_not_nil_right (tbv 703))
            (wormLtLex_congr (to900v 703) (to900v 622) (to900v 703) (to900 tb0) (eqRefl _) assumeHead (andER (weakHead (weakHead assumeHead)))))
          haveP hEnd622 := endsNonZero_tail_of_cons (tbv 621) (tbv 622)
            (endsNonZero_congr (tbv 710) (termBelow_consT (tbv 621) (tbv 622)) (andEL (weakHead (weakHead assumeHead)))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) h622ne
          haveP hIH := inst_all_fn3 (F (.var 703)) (fun _ _ _ => hFB _ _ _ _)
            (fun u hu => by rcases hFFV _ _ _ _ u hu with h | h | h | h <;> simp [Term.vars] at h <;> omega)
            (fun _ _ _ v hv _ => by simp only [hFSub _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
            (tbv 622) (tbv 711) (tbv 620)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          exact negE (impE (impE (impE (impE (impE hIH (andER (weakHead (weakHead assumeHead)))) hEnd622)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (andER (weakHead (weakHead (weakHead assumeHead))))) (andER assumeHead))
            (andER (weakHead assumeHead)))
        hy hm hz hc hWy) hWm) hEnd) hZz) hAp) hLe
  exact orE (wormLtLex_trichotomy hm hy hWm hWy) (orIL assumeHead)
    (orE assumeHead (orIR assumeHead) (botE (negE (weakHead (weakHead hNeg)) assumeHead)))

theorem le_stripped_of_le_append_zeros {Γ : List Form} {m cand pad wn yn : Term}
    (hm : TermBelow 800 m) (hc : TermBelow 800 cand) (hp : TermBelow 800 pad) (hwn : TermBelow 800 wn) (hyn : TermBelow 800 yn)
    (hWm : Prov Γ (IsWord m)) (hWc : Prov Γ (IsWord cand))
    (hEnd : Prov Γ (EndsNonZero m)) (hLe : Prov Γ (WormLeLex m cand))
    (hZp : Prov Γ (AllZero pad)) (hAp : Prov Γ (App cand pad wn)) (hSt : Prov Γ (StripOf wn yn)) :
    Prov Γ (WormLeLex m yn) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713
      (.imp (IsWord (.var 700)) (.imp (IsWord (.var 710)) (.imp (EndsNonZero (.var 700)) (.imp (WormLeLex (.var 700) (.var 710))
        (.imp (AllZero (.var 711)) (.imp (App (.var 710) (.var 711) (.var 712)) (.imp (StripOf (.var 712) (.var 713))
          (WormLeLex (.var 700) (.var 713)))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))
    let Δ0 := [
        StripOf (.var 712) (.var 713), App (.var 710) (.var 711) (.var 712), AllZero (.var 711),
        WormLeLex (.var 700) (.var 710), EndsNonZero (.var 700), IsWord (.var 710), IsWord (.var 700)]
    have hFr0 : ∀ u, (620 ≤ u ∧ u ≤ 622) ∨ u = 832 → FreshInCtx u Δ0 := fun u _ =>
      freshInCtx_cons (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (allZero_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (wormLeLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (endsNonZero_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))
    have hGNF : ∀ u, (620 ≤ u ∧ u ≤ 622) ∨ u = 832 → u ∉ (WormLeLex (.var 700) (.var 713)).freeVars := fun u _ =>
      wormLeLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (Or.inl (by omega))) (hGNF 620 (Or.inl (by omega)))
      (stripOf_total 620 (by decide) (tbv 710) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
    let Δ1 := StripOf (.var 710) (.var 620) :: Δ0
    have hFr1 : ∀ u, (621 ≤ u ∧ u ≤ 622) ∨ u = 832 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by rcases hu with h | rfl; exact Or.inl (by omega); exact Or.inr rfl))
    haveP hNotZc : Form.neg (AllZero (.var 710)) := negI
      (negE (endsNonZero_not_allZero (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (allZero_of_leLex_allZero (tbv 700) (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead))
    refine orE assumeHead (botE (negE (weakHead hNotZc) (andEL assumeHead))) ?_
    refine exE_as 832 621 (andER assumeHead) (allBoundIn_and (allZero_boundIn _) (app_boundIn _ _ _)) (by decide)
      (freshInCtx_cons (not_mem_freeVars_and (endsNonZero_not_free (by simp [Term.vars])) (not_mem_freeVars_ex_self 832 _)) (hFr1 832 (Or.inr rfl)))
      (hGNF 832 (Or.inr rfl))
      (freshInCtx_cons (not_mem_freeVars_and (endsNonZero_not_free (by simp [Term.vars]))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
        (hFr1 621 (Or.inl (by omega))))
      (hGNF 621 (Or.inl (by omega)))
      (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    haveP hZ1 : Form.and (AllZero (.var 621)) (App (.var 620) (.var 621) (.var 710)) := by
      simpa only [Form.and, Form.subst, allZero_subst _ 832 (Or.inl (by decide)), app_subst _ _ _ 832 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (620 : Nat) ≠ 832 by decide, show (710 : Nat) ≠ 832 by decide] using assumeHead
    haveP hW620 := endsNonZero_isWord (tbv 620) (andEL (weakHead assumeHead))
    haveP hW621 := allZero_isWord (tbv 621) (andEL hZ1)
    haveP hLe620 := le_stripped_of_le_app_allZero (tbv 620) (tbv 700) (tbv 621) (tbv 710)
      hW620 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (andEL hZ1) (andER hZ1) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    -- Show StripOf 712 620 so 620 = 713!
    refine exE 622
      (freshInCtx_cons (by
          simp only [Form.and, Form.subst, allZero_subst _ 832 (Or.inl (by decide)), app_subst _ _ _ 832 (Or.inl (by decide)),
            Term.subst, ↓reduceIte, show (620 : Nat) ≠ 832 by decide, show (710 : Nat) ≠ 832 by decide]
          exact not_mem_freeVars_and (allZero_not_free (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_and (endsNonZero_not_free (by simp [Term.vars]))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (allZero_not_free (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
          (hFr1 622 (Or.inl (by omega)))))
      (hGNF 622 (Or.inl (by omega)))
      (app_total 622 (by decide) (tbv 621) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars]) hW621) ?_
    haveP hZ12 := allZero_app (tbv 621) (tbv 711) (tbv 622) (weakHead hW621)
      (allZero_isWord (tbv 711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (andEL (weakHead hZ1)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead
    haveP hAp622 := app_assoc_800 (tbv 620) (tbv 621) (tbv 711) (tbv 710) (tbv 622) (tbv 712)
      (andER (weakHead hZ1)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead
    haveP hSt620 := stripOf_intro_pos (tbv 712) (tbv 620) (tbv 622) (andEL (weakHead (weakHead assumeHead))) hZ12 hAp622
    haveP hEq := stripOf_unique (tbv 712) (tbv 620) (tbv 713) hSt620 (weakHead (weakHead (weakHead (weakHead assumeHead))))
    exact wormLeLex_congr (to900v 700) (to900v 620) (to900v 700) (to900v 713) (eqRefl _) hEq (weakHead hLe620)
  have hI := inst_closed_fn5 (Γ := Γ) (fun m' c' p' wn' yn' =>
      .imp (IsWord m') (.imp (IsWord c') (.imp (EndsNonZero m') (.imp (WormLeLex m' c')
        (.imp (AllZero p') (.imp (App c' p' wn') (.imp (StripOf wn' yn') (WormLeLex m' yn'))))))))
    (fun _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (endsNonZero_boundIn _)
      (allBoundIn_imp (wormLeLex_boundIn _ _) (allBoundIn_imp (allZero_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_imp (stripOf_boundIn _ _) (wormLeLex_boundIn _ _))))))))
    (fun _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      have hxe : x < 830 ∨ (832 ≤ x ∧ x < 900) ∨ 906 ≤ x := (by omega)
      have hxs : x < 830 ∨ (833 ≤ x ∧ x < 900) ∨ 906 ≤ x := (by omega)
      simp only [Form.subst, isWord_subst _ x hx9, endsNonZero_subst _ x hxe, wormLeLex_subst _ _ x hx9,
        allZero_subst _ x hx9, app_subst _ _ _ x hx9, stripOf_subst _ _ x hxs])
    hm hc hp hwn hyn hCl
  exact impE (impE (impE (impE (impE (impE (impE hI hWm) hWc) hEnd) hLe) hZp) hAp) hSt

/-- If `pred = rds ++ [c]`, `y = rds ++ [c+1]`, and `pred < m < y`, then `m = pred ++ r` for some nonempty word `r`. -/
theorem between_snoc_succ {Γ : List Form} {rds c pred y m : Term}
    (hrds : TermBelow 800 rds) (hc : TermBelow 800 c) (hpred : TermBelow 800 pred) (hy : TermBelow 800 y) (hm : TermBelow 800 m)
    (hWrds : Prov Γ (IsWord rds)) (hWm : Prov Γ (IsWord m))
    (hApP : Prov Γ (App rds (consT c .zero) pred)) (hApY : Prov Γ (App rds (consT (.succ c) .zero) y))
    (hLt1 : Prov Γ (WormLtLex pred m)) (hLt2 : Prov Γ (WormLtLex m y)) :
    Prov Γ (.ex 820 (.and (IsWord (.var 820)) (.and (.neg (.eq (.var 820) .zero)) (App pred (.var 820) m)))) := by
  let Res (pred_ m_ : Term) : Form :=
    .ex 820 (.and (IsWord (.var 820)) (.and (.neg (.eq (.var 820) .zero)) (App pred_ (.var 820) m_)))
  let F (rds_ c_ pred_ y_ m_ : Term) : Form :=
    .imp (IsWord m_) (.imp (App rds_ (consT c_ .zero) pred_) (.imp (App rds_ (consT (.succ c_) .zero) y_)
      (.imp (WormLtLex pred_ m_) (.imp (WormLtLex m_ y_) (Res pred_ m_)))))
  have hFB : ∀ a b c d e, AllBoundIn 800 906 (F a b c d e) := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (wormLtLex_boundIn _ _) (allBoundIn_imp (wormLtLex_boundIn _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (app_boundIn _ _ _))))))))
  have hFFV : ∀ a b c d e z, z ∈ (F a b c d e).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars :=
    fun _ _ _ _ _ z hz => by
      simp only [F, Res, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | h4 | h5 | ⟨h6 | (h7 | h8) | h9, h820⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (isWord_freeVars _ z h1))))
      · rcases app_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inl h
        · rcases (pairT_vars _ .zero z).mp h with h | h; exact Or.inr (Or.inl h); simp [Term.vars] at h
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases app_freeVars _ _ _ z h3 with h | h | h
        · exact Or.inl h
        · rcases (pairT_vars _ .zero z).mp h with h | h; exact Or.inr (Or.inl (by simpa [Term.vars] using h)); simp [Term.vars] at h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases wormLtLex_freeVars _ _ z h4 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases wormLtLex_freeVars _ _ z h5 with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr h))); exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · have := isWord_freeVars _ z h6; simp [Term.vars] at this; exact absurd this h820
      · simp [Term.vars] at h7; exact absurd h7 h820
      · simp [Term.vars] at h8
      · rcases app_freeVars _ _ _ z h9 with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · simp [Term.vars] at h; exact absurd h h820
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hFSub : ∀ a b c d e x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (F a b c d e).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) (e.subst x s) := fun _ _ _ _ _ x hx _ => by
    have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
    have hne0 : (820 : Nat) ≠ x := by omega
    simp only [F, Res, Form.ex, Form.and, Form.subst, hne0, ↓reduceIte,
      isWord_subst _ x hx9, app_subst _ _ _ x hx9, wormLtLex_subst _ _ x hx9, consT_subst, Term.subst]
  have hR := word_ind_fn4 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI (impI (impI ?_))))
      haveP hPeq := app_elim_nil (termBelow_consT (tbv 710) tb0) (tbv 711) (weakHead (weakHead (weakHead assumeHead)))
      haveP hYeq := app_elim_nil (termBelow_consT (termBelow_succ (tbv 710)) tb0) (tbv 712) (weakHead (weakHead assumeHead))
      have hFr : ∀ z, 620 ≤ z → z ≤ 621 → FreshInCtx z [
          WormLtLex (.var 713) (.var 712), WormLtLex (.var 711) (.var 713),
          App .zero (consT (.succ (.var 710)) .zero) (.var 712), App .zero (consT (.var 710) .zero) (.var 711), IsWord (.var 713)] := fun z _ _ =>
        freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
              (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 621 → z ∉ (Res (.var 711) (.var 713)).freeVars := fun z _ _ =>
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
      refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 713) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 620 (by omega) (by omega)) (hFr 621 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (botE (negE (wormLtLex_not_nil_right (tbv 711))
          (wormLtLex_congr (to900v 711) (to900v 713) (to900v 711) (to900 tb0) (eqRefl _) assumeHead (weakHead (weakHead assumeHead))))) ?_
      haveP hL1 := wormLtLex_elim_cons_cons (tbv 710) tb0 (tbv 620) (tbv 621)
        (wormLtLex_congr (to900v 711) (to900v 713) (to900 (termBelow_consT (tbv 710) tb0)) (to900 (termBelow_consT (tbv 620) (tbv 621)))
          (weakHead hPeq) (andEL assumeHead) (weakHead (weakHead assumeHead)))
      haveP hL2 := wormLtLex_elim_cons_cons (tbv 620) (tbv 621) (termBelow_succ (tbv 710)) tb0
        (wormLtLex_congr (to900v 713) (to900v 712) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 (termBelow_consT (termBelow_succ (tbv 710)) tb0))
          (andEL assumeHead) (weakHead hYeq) (weakHead assumeHead))
      haveP hLe : Form.le (.var 620) (.var 710) := orE hL2 assumeHead (botE (negE (wormLtLex_not_nil_right (tbv 621)) (andER assumeHead)))
      refine orE hL1 (botE (negE (ltIrrefl (.var 710)) (ltLeTransCtx assumeHead (weakHead hLe)))) ?_
      haveP h621ne : Form.neg (.eq (.var 621) .zero) := negI (negE (wormLtLex_not_nil_right tb0)
        (wormLtLex_congr (to900 tb0) (to900v 621) (to900 tb0) (to900 tb0) (eqRefl _) assumeHead (andER (weakHead assumeHead))))
      refine exI_below 820 (.var 621) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (app_boundIn _ _ _))) (tbv 621) ?_
      simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (711 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide]
      exact andI (andER (weakHead assumeHead)) (andI h621ne
        (app_congr (to900 (termBelow_consT (tbv 710) tb0)) (to900v 621) (to900 (termBelow_consT (tbv 710) (tbv 621)))
          (to900v 711) (to900v 621) (to900v 713) (eqSymm (weakHead (weakHead hPeq))) (eqRefl _)
          (eqTrans (cons_congr (andEL assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead))))
          (app_cons (tbv 710) tb0 (tbv 621) (tbv 621) (app_nil (tbv 621))))))
    (by
      refine impI (impI (impI (impI (impI ?_))))
      let Δ0 := [
          WormLtLex (.var 713) (.var 712), WormLtLex (.var 711) (.var 713),
          App (consT (.var 702) (.var 703)) (consT (.succ (.var 710)) .zero) (.var 712),
          App (consT (.var 702) (.var 703)) (consT (.var 710) .zero) (.var 711), IsWord (.var 713),
          .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)]
      have hFr0 : ∀ z, (620 ≤ z ∧ z ≤ 624) ∨ z = 820 → FreshInCtx z Δ0 := fun z _ =>
        freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
              (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ _ z hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
                    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))
      have hGNF : ∀ z, (620 ≤ z ∧ z ≤ 624) ∨ z = 820 → z ∉ (Res (.var 711) (.var 713)).freeVars := fun z hz => by
        rcases hz with h | rfl
        · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
              (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
        · exact not_mem_freeVars_ex_self 820 _
      refine exE 620 (hFr0 620 (Or.inl (by omega))) (hGNF 620 (Or.inl (by omega)))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (termBelow_consT (tbv 710) tb0) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
          (weakHead (weakHead (weakHead assumeHead)))) ?_
      let Δ1 := Form.and (.eq (.var 711) (consT (.var 702) (.var 620))) (App (.var 703) (consT (.var 710) .zero) (.var 620)) :: Δ0
      have hFr1 : ∀ z, (621 ≤ z ∧ z ≤ 624) ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
          (hFr0 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr rfl))
      refine exE 621 (hFr1 621 (Or.inl (by omega))) (hGNF 621 (Or.inl (by omega)))
        (app_elim_cons 621 (by decide) (tbv 702) (tbv 703) (termBelow_consT (termBelow_succ (tbv 710)) tb0) (tbv 712)
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
          (weakHead (weakHead (weakHead assumeHead)))) ?_
      let Δ2 := Form.and (.eq (.var 712) (consT (.var 702) (.var 621))) (App (.var 703) (consT (.succ (.var 710)) .zero) (.var 621)) :: Δ1
      have hFr2 : ∀ z, (622 ≤ z ∧ z ≤ 624) ∨ z = 820 → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
          (hFr1 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr rfl))
      refine isWord_cases 622 623 (by decide) (by decide) (by decide) (tbv 713) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr2 622 (Or.inl (by omega))) (hFr2 623 (Or.inl (by omega))) (hGNF 622 (Or.inl (by omega))) (hGNF 623 (Or.inl (by omega)))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (botE (negE (wormLtLex_not_nil_right (tbv 711))
          (wormLtLex_congr (to900v 711) (to900v 713) (to900v 711) (to900 tb0) (eqRefl _) assumeHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_
      haveP hL1 := wormLtLex_elim_cons_cons (tbv 702) (tbv 620) (tbv 622) (tbv 623)
        (wormLtLex_congr (to900v 711) (to900v 713) (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900 (termBelow_consT (tbv 622) (tbv 623)))
          (andEL (weakHead (weakHead assumeHead))) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hL2 := wormLtLex_elim_cons_cons (tbv 622) (tbv 623) (tbv 702) (tbv 621)
        (wormLtLex_congr (to900v 713) (to900v 712) (to900 (termBelow_consT (tbv 622) (tbv 623))) (to900 (termBelow_consT (tbv 702) (tbv 621)))
          (andEL assumeHead) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      refine orE hL1
        (orE (weakHead hL2) (botE (negE (ltIrrefl (.var 702)) (ltTransCtx (weakHead assumeHead) assumeHead)))
          (botE (negE (ltIrrefl (.var 702)) (ltRwR (.var 702) (andEL assumeHead) (weakHead assumeHead)))))
        (orE (weakHead hL2) (botE (negE (ltIrrefl (.var 702)) (ltRwL (.var 702) (eqSymm (andEL (weakHead assumeHead))) assumeHead))) ?_)
      haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
        (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 620) (tbv 621) (tbv 623)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      haveP hExR := impE (impE (impE (impE (impE hIH (andER (weakHead (weakHead assumeHead))))
        (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (andER (weakHead (weakHead (weakHead assumeHead))))) (andER (weakHead assumeHead))) (andER assumeHead)
      let Δ3 := Form.and (.eq (.var 622) (.var 702)) (WormLtLex (.var 623) (.var 621)) ::
        Form.and (.eq (.var 702) (.var 622)) (WormLtLex (.var 620) (.var 623)) ::
        Form.and (.eq (.var 713) (consT (.var 622) (.var 623))) (IsWord (.var 623)) :: Δ2
      have hFr3 : ∀ z, z = 624 ∨ z = 820 → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (isWord_not_free (by simp [Term.vars]; omega)))
              (hFr2 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr rfl))))
      refine exE_as 820 624 hExR
        (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (app_boundIn _ _ _))) (by decide)
        (hFr3 820 (Or.inr rfl)) (hGNF 820 (Or.inr rfl)) (hFr3 624 (Or.inl rfl)) (hGNF 624 (Or.inl (by omega)))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      haveP hB : Form.and (IsWord (.var 624)) (.and (.neg (.eq (.var 624) .zero)) (App (.var 620) (.var 624) (.var 623))) := by
        simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
          Term.subst, ↓reduceIte, show (620 : Nat) ≠ 820 by decide, show (623 : Nat) ≠ 820 by decide] using assumeHead
      refine exI_below 820 (.var 624) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (app_boundIn _ _ _))) (tbv 624) ?_
      simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (711 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide]
      exact andI (andEL hB) (andI (andEL (andER hB))
        (app_congr (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900v 624) (to900 (termBelow_consT (tbv 702) (tbv 623)))
          (to900v 711) (to900v 624) (to900v 713)
          (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (eqRefl _)
          (eqTrans (cons_congr (andEL (weakHead (weakHead assumeHead))) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (app_cons (tbv 702) (tbv 620) (tbv 624) (tbv 623) (andER (andER hB))))))
    hrds hc hpred hy hm hWrds
  exact impE (impE (impE (impE (impE hR hWm) hApP) hApY) hLt1) hLt2

/-! ## 4. Periodic Stream Dominance `DomByStream` and `domByStream_lt_tsc` -/

def domByStreamBody : HornBody :=
  .or (.ex 800 (.ex 801 (.pure (.eq (.var hornV) (tup3 (.var 800) (.var 801) .zero)))))
  (.or (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
          (.pure (.and (.eq (.var hornV) (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804))))
                       (.lt (.var 803) (.var 801)))))))))
  (.or (.ex 800 (.ex 801 (.ex 802
          (.and (.pure (.eq (.var hornV) (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))))
                (.req (tup3 (.var 800) (.var 800) (.var 802)))))))
       (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
          (.and (.pure (.eq (.var hornV) (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804)))))
                (.req (tup3 (.var 800) (consT (.var 802) (.var 803)) (.var 804)))))))))))

theorem domByStreamBody_valid : domByStreamBody.Valid [] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, ?_, ?_⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_tup3 (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)) vars_in_bound_zero)
  · exact valid_pure_and_qf
      (Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
        (vars_in_bound_tup3 (vars_in_bound_var (by decide))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))))
      (valid_pure_lt (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_tup3 (vars_in_bound_var (by decide))
        (vars_in_bound_consT (vars_in_bound_var (by decide)) vars_in_bound_zero)
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_tup3 (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_tup3 (vars_in_bound_var (by decide))
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_tup3 (vars_in_bound_var (by decide))
      (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide)))

def DomByStream (B0 cur r : Term) : Form := hornDerivable domByStreamBody (tup3 B0 cur r)

theorem domByStream_boundIn (B0 cur r : Term) : AllBoundIn 800 906 (DomByStream B0 cur r) :=
  hornDerivable_boundIn domByStreamBody_valid _

theorem domByStream_freeVars (B0 cur r : Term) (z : Nat) (h : z ∈ (DomByStream B0 cur r).freeVars) :
    z ∈ B0.vars ∨ z ∈ cur.vars ∨ z ∈ r.vars := by
  have hm := hornDerivable_freeVars domByStreamBody_valid _ z h
  rcases (pairT_vars B0 _ z).mp hm with h1 | h2
  · exact Or.inl h1
  · exact Or.inr ((pairT_vars cur r z).mp h2)

theorem domByStream_not_free {B0 cur r : Term} {z : Nat}
    (h1 : z ∉ B0.vars) (h2 : z ∉ cur.vars) (h3 : z ∉ r.vars) : z ∉ (DomByStream B0 cur r).freeVars := fun hm => by
  rcases domByStream_freeVars B0 cur r z hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem domByStream_subst (B0 cur r : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (DomByStream B0 cur r).subst x s = DomByStream (B0.subst x s) (cur.subst x s) (r.subst x s) := by
  simpa only [DomByStream, tup3, PAKit.Code.pairT_subst] using hornDerivable_subst domByStreamBody_valid (tup3 B0 cur r) hx s

theorem domByStream_eval_subst (t : Term) :
    (domByStreamBody.eval (hornDerivable domByStreamBody)).subst hornV t =
    .or (.ex 800 (.ex 801 (.eq t (tup3 (.var 800) (.var 801) .zero))))
    (.or (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
            (.and (.eq t (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804))))
                  (.lt (.var 803) (.var 801))))))))
    (.or (.ex 800 (.ex 801 (.ex 802
            (.and (.eq t (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802))))
                  (DomByStream (.var 800) (.var 800) (.var 802))))))
         (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
            (.and (.eq t (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
                  (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804)))))))))) := by
  change (Form.or (.ex 800 (.ex 801 (.eq (.var hornV) (tup3 (.var 800) (.var 801) .zero))))
    (.or (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
            (.and (.eq (.var hornV) (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804))))
                  (.lt (.var 803) (.var 801))))))))
    (.or (.ex 800 (.ex 801 (.ex 802
            (.and (.eq (.var hornV) (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802))))
                  (DomByStream (.var 800) (.var 800) (.var 802))))))
         (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
            (.and (.eq (.var hornV) (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
                  (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804))))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show (800 : Nat) ≠ hornV by decide, show (801 : Nat) ≠ hornV by decide, show (802 : Nat) ≠ hornV by decide,
    show (803 : Nat) ≠ hornV by decide, show (804 : Nat) ≠ hornV by decide, ↓reduceIte,
    tup3, PAKit.Code.pairT_subst, consT_subst, domByStream_subst _ _ _ hornV (Or.inl (by decide)), Term.subst]

theorem domByStream_congr {Γ : List Form} {b1 c1 r1 b2 c2 r2 : Term}
    (hb1 : TermOutside 900 906 b1) (hc1 : TermOutside 900 906 c1) (hr1 : TermOutside 900 906 r1)
    (hb2 : TermOutside 900 906 b2) (hc2 : TermOutside 900 906 c2) (hr2 : TermOutside 900 906 r2)
    (eb : Prov Γ (.eq b1 b2)) (ec : Prov Γ (.eq c1 c2)) (er : Prov Γ (.eq r1 r2))
    (h : Prov Γ (DomByStream b1 c1 r1)) : Prov Γ (DomByStream b2 c2 r2) :=
  hornDerivable_congr_any domByStreamBody_valid (termOutside_tup3 hb1 hc1 hr1) (termOutside_tup3 hb2 hc2 hr2)
    (tup3_congr eb ec er) h

theorem domByStream_nil {Γ : List Form} {B0 cur : Term} (hB : TermBelow 800 B0) (hc : TermBelow 800 cur) :
    Prov Γ (DomByStream B0 cur .zero) := by
  refine horn_intro domByStreamBody_valid (termBelow_tup3 hB hc tb0) ?_
  rw [domByStream_eval_subst]; refine orIL ?_
  refine exI_below 800 B0 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hB ?_
  simp only [Form.ex, Form.subst, show (801 : Nat) ≠ 800 by decide, ↓reduceIte, tup3, PAKit.Code.pairT_subst, Term.subst,
    term_subst_of_not_free B0 800 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free cur 800 _ (termBelow_not_mem hc (by omega))]
  refine exI_below 801 cur _ (allBoundIn_eq _ _ _ _) hc ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, Term.subst,
    term_subst_of_not_free B0 801 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free cur 801 _ (termBelow_not_mem hc (by omega))]
  exact eqRefl _

theorem domByStream_lt {Γ : List Form} {B0 a cur' x r' : Term}
    (hB : TermBelow 800 B0) (ha : TermBelow 800 a) (hc' : TermBelow 800 cur') (hx : TermBelow 800 x) (hr' : TermBelow 800 r')
    (hlt : Prov Γ (.lt x a)) : Prov Γ (DomByStream B0 (consT a cur') (consT x r')) := by
  refine horn_intro domByStreamBody_valid (termBelow_tup3 hB (termBelow_consT ha hc') (termBelow_consT hx hr')) ?_
  rw [domByStream_eval_subst]; refine orIR (orIL ?_)
  have hBi : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906
      (.and (.eq (tup3 B0 (consT a cur') (consT x r')) (tup3 t0 (consT t1 t2) (consT t3 t4))) (.lt t3 t1)) :=
    fun _ _ _ _ _ => allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)
  refine exI_below 800 B0 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))))) hB ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide,
    show (803 : Nat) ≠ 800 by decide, show (804 : Nat) ≠ 800 by decide, ↓reduceIte, tup3, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 800 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 800 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free cur' 800 _ (termBelow_not_mem hc' (by omega)), term_subst_of_not_free x 800 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free r' 800 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 801 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)))) ha ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide, show (804 : Nat) ≠ 801 by decide,
    ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 801 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 801 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free cur' 801 _ (termBelow_not_mem hc' (by omega)), term_subst_of_not_free x 801 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free r' 801 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 802 cur' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))) hc' ?_
  simp only [Form.subst, show (803 : Nat) ≠ 802 by decide, show (804 : Nat) ≠ 802 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 802 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 802 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free cur' 802 _ (termBelow_not_mem hc' (by omega)), term_subst_of_not_free x 802 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free r' 802 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 803 x _ (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)) hx ?_
  simp only [Form.subst, show (804 : Nat) ≠ 803 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 803 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 803 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free cur' 803 _ (termBelow_not_mem hc' (by omega)), term_subst_of_not_free x 803 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free r' 803 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 804 r' _ (hBi _ _ _ _ _) hr' ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 804 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 804 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free cur' 804 _ (termBelow_not_mem hc' (by omega)), term_subst_of_not_free x 804 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free r' 804 _ (termBelow_not_mem hr' (by omega))]
  exact andI (eqRefl _) hlt

theorem domByStream_eq_single {Γ : List Form} {B0 a r' : Term}
    (hB : TermBelow 800 B0) (ha : TermBelow 800 a) (hr' : TermBelow 800 r')
    (h : Prov Γ (DomByStream B0 B0 r')) : Prov Γ (DomByStream B0 (consT a .zero) (consT a r')) := by
  refine horn_intro domByStreamBody_valid (termBelow_tup3 hB (termBelow_consT ha tb0) (termBelow_consT ha hr')) ?_
  rw [domByStream_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_below 800 B0 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _)))) hB ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, ↓reduceIte,
    tup3, PAKit.Code.pairT_subst, consT_subst, domByStream_subst _ _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 800 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 800 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r' 800 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 801 a _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _))) ha ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst,
    domByStream_subst _ _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 801 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 801 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r' 801 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 802 r' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _)) hr' ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, domByStream_subst _ _ _ 802 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 802 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 802 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r' 802 _ (termBelow_not_mem hr' (by omega))]
  exact andI (eqRefl _) h

theorem domByStream_eq_cons {Γ : List Form} {B0 a b cur' r' : Term}
    (hB : TermBelow 800 B0) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc' : TermBelow 800 cur') (hr' : TermBelow 800 r')
    (h : Prov Γ (DomByStream B0 (consT b cur') r')) : Prov Γ (DomByStream B0 (consT a (consT b cur')) (consT a r')) := by
  refine horn_intro domByStreamBody_valid (termBelow_tup3 hB (termBelow_consT ha (termBelow_consT hb hc')) (termBelow_consT ha hr')) ?_
  rw [domByStream_eval_subst]; refine orIR (orIR (orIR ?_))
  have hBi : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906
      (.and (.eq (tup3 B0 (consT a (consT b cur')) (consT a r')) (tup3 t0 (consT t1 (consT t2 t3)) (consT t1 t4)))
            (DomByStream t0 (consT t2 t3) t4)) :=
    fun _ _ _ _ _ => allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _)
  refine exI_below 800 B0 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))))) hB ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide,
    show (803 : Nat) ≠ 800 by decide, show (804 : Nat) ≠ 800 by decide, ↓reduceIte, tup3, PAKit.Code.pairT_subst, consT_subst,
    domByStream_subst _ _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 800 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 800 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 800 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cur' 800 _ (termBelow_not_mem hc' (by omega)),
    term_subst_of_not_free r' 800 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 801 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)))) ha ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide, show (804 : Nat) ≠ 801 by decide,
    ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, domByStream_subst _ _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 801 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 801 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 801 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cur' 801 _ (termBelow_not_mem hc' (by omega)),
    term_subst_of_not_free r' 801 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 802 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _))) hb ?_
  simp only [Form.subst, show (803 : Nat) ≠ 802 by decide, show (804 : Nat) ≠ 802 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consT_subst, domByStream_subst _ _ _ 802 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 802 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 802 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 802 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cur' 802 _ (termBelow_not_mem hc' (by omega)),
    term_subst_of_not_free r' 802 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 803 cur' _ (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _)) hc' ?_
  simp only [Form.subst, show (804 : Nat) ≠ 803 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst,
    domByStream_subst _ _ _ 803 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 803 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 803 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 803 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cur' 803 _ (termBelow_not_mem hc' (by omega)),
    term_subst_of_not_free r' 803 _ (termBelow_not_mem hr' (by omega))]
  refine exI_below 804 r' _ (hBi _ _ _ _ _) hr' ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consT_subst, domByStream_subst _ _ _ 804 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 804 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free a 804 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 804 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cur' 804 _ (termBelow_not_mem hc' (by omega)),
    term_subst_of_not_free r' 804 _ (termBelow_not_mem hr' (by omega))]
  exact andI (eqRefl _) h

/-- Unified elimination of `DomByStream B0 cur (consT x r')`: unpacks into 3 clauses! -/
private theorem domByStream_elim_cons_raw {Γ : List Form} {B0 cur x r' : Term}
    (hB : TermBelow 800 B0) (hc : TermBelow 800 cur) (hx : TermBelow 800 x) (hr' : TermBelow 800 r')
    (h : Prov Γ (DomByStream B0 cur (consT x r'))) :
    Prov Γ (.ex 820 (.ex 821 (.and (.eq cur (consT (.var 820) (.var 821)))
      (.or (.lt x (.var 820))
        (.and (.eq x (.var 820))
          (.or (.and (.eq (.var 821) .zero) (DomByStream B0 B0 r'))
               (.and (.neg (.eq (.var 821) .zero)) (DomByStream B0 (.var 821) r')))))))) := by
  let Q (b_ c_ x_ r_ : Term) : Form :=
    .ex 820 (.ex 821 (.and (.eq c_ (consT (.var 820) (.var 821)))
      (.or (.lt x_ (.var 820))
        (.and (.eq x_ (.var 820))
          (.or (.and (.eq (.var 821) .zero) (DomByStream b_ b_ r_))
               (.and (.neg (.eq (.var 821) .zero)) (DomByStream b_ (.var 821) r_)))))))
  have hQB : ∀ b_ c_ x_ r_, AllBoundIn 800 906 (Q b_ c_ x_ r_) := fun _ _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (allBoundIn_lt _ _ _ _)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _))
          (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (domByStream_boundIn _ _ _)))))))
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (DomByStream (.var 700) (.var 710) (consT (.var 711) (.var 712))) (Q (.var 700) (.var 710) (.var 711) (.var 712))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI ?_))))
    haveP hE := horn_elim domByStreamBody_valid (termBelow_tup3 (tbv 700) (tbv 710) (termBelow_consT (tbv 711) (tbv 712))) assumeHead
    rw [domByStream_eval_subst] at hE
    have hHNF : ∀ z, 800 ≤ z → z ≤ 804 → z ∉ (DomByStream (.var 700) (.var 710) (consT (.var 711) (.var 712))).freeVars := fun z _ _ =>
      domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    have hQNF : ∀ z, (800 ≤ z ∧ z ≤ 804) ∨ (620 ≤ z ∧ z ≤ 622) → z ∉ (Q (.var 700) (.var 710) (.var 711) (.var 712)).freeVars := fun z hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (not_mem_freeVars_or (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega)
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_or
              (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
                (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
    have hC2NF : ∀ z, 803 ≤ z → z ≤ 804 →
        z ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
          (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))) (DomByStream (.var 800) (.var 800) (.var 802)))))).freeVars := fun z _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_tup3_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
    have hEx5 : ∀ z, 800 ≤ z → z ≤ 804 →
        z ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
          (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
          (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804)))))))).freeVars := fun z hlo hhi => by
      rcases (show z = 800 ∨ z = 801 ∨ z = 802 ∨ z = 803 ∨ z = 804 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact not_mem_freeVars_ex_self 800 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _))))))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 804 _))))))))
    have hEx3 : ∀ z, 800 ≤ z → z ≤ 804 →
        z ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
          (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))) (DomByStream (.var 800) (.var 800) (.var 802)))))).freeVars := fun z hlo hhi => by
      rcases (show z = 800 ∨ z = 801 ∨ z = 802 ∨ (803 ≤ z ∧ z ≤ 804) by omega) with rfl | rfl | rfl | h
      · exact not_mem_freeVars_ex_self 800 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))
      · exact hC2NF z h.1 h.2
    have hExLt : ∀ z, 800 ≤ z → z ≤ 804 →
        z ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
          (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804)))) (.lt (.var 803) (.var 801)))))))).freeVars := fun z hlo hhi => by
      rcases (show z = 800 ∨ z = 801 ∨ z = 802 ∨ z = 803 ∨ z = 804 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact not_mem_freeVars_ex_self 800 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _))))))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 804 _))))))))
    have hQBodyB : ∀ a b, AllBoundIn 800 906
        (.and (.eq (.var 710) (consT a b))
          (.or (.lt (.var 711) a)
            (.and (.eq (.var 711) a)
              (.or (.and (.eq b .zero) (DomByStream (.var 700) (.var 700) (.var 712)))
                   (.and (.neg (.eq b .zero)) (DomByStream (.var 700) b (.var 712))))))) := fun _ _ =>
      allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _))
          (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (domByStream_boundIn _ _ _)))))
    refine orE hE ?_ (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · -- Clause 0: consT 711 712 = 0 impossible
      refine exE2 800 801
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (hHNF 800 (by omega) (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (hHNF 801 (by omega) (by omega)) (freshInCtx_nil _)))
        (hQNF 800 (Or.inl (by omega))) (hQNF 801 (Or.inl (by omega))) assumeHead ?_
      exact botE (negE (cons_ne_zero (.var 711) (.var 712)) (andER (andER (tup3_inj assumeHead))))
    · -- Clause 1: x < a
      refine Stair28ToHardy.WormOpsPA.exE5 800 801 802 803 804
        (freshInCtx_cons (hExLt 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hExLt 800 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 800 (by omega) (by omega)) (hEx5 800 (by omega) (by omega)))) (freshInCtx_cons (hHNF 800 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (hExLt 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hExLt 801 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 801 (by omega) (by omega)) (hEx5 801 (by omega) (by omega)))) (freshInCtx_cons (hHNF 801 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (hExLt 802 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hExLt 802 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 802 (by omega) (by omega)) (hEx5 802 (by omega) (by omega)))) (freshInCtx_cons (hHNF 802 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (hExLt 803 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hExLt 803 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 803 (by omega) (by omega)) (hEx5 803 (by omega) (by omega)))) (freshInCtx_cons (hHNF 803 (by omega) (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (hExLt 804 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hExLt 804 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 804 (by omega) (by omega)) (hEx5 804 (by omega) (by omega)))) (freshInCtx_cons (hHNF 804 (by omega) (by omega)) (freshInCtx_nil _))))
        (hQNF 800 (Or.inl (by omega))) (hQNF 801 (Or.inl (by omega))) (hQNF 802 (Or.inl (by omega))) (hQNF 803 (Or.inl (by omega))) (hQNF 804 (Or.inl (by omega)))
        assumeHead ?_
      haveP ht := tup3_inj (andEL assumeHead)
      haveP hlt := ltRwL (.var 801) (eqSymm (cons_injL (andER (andER ht)))) (andER assumeHead)
      have hFrU : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u [
          Form.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804)))) (.lt (.var 803) (.var 801)),
          .ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804)))) (.lt (.var 803) (.var 801))))))),
          .or (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804)))) (.lt (.var 803) (.var 801))))))))
            (.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
              (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))) (DomByStream (.var 800) (.var 800) (.var 802))))))
              (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
                (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
                (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804))))))))),
          DomByStream (.var 700) (.var 710) (consT (.var 711) (.var 712))] := fun u _ _ => by
        have hLtB : u ∉ (Form.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804)))) (.lt (.var 803) (.var 801))).freeVars :=
          not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (not_mem_tup3_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega)
        have hC2B : u ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))) (DomByStream (.var 800) (.var 800) (.var 802)))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (not_mem_tup3_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
        have hC3B : u ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
            (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804)))))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (not_mem_tup3_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            (domByStream_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))))))))))))
        exact freshInCtx_cons hLtB (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hLtB))))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hLtB)))))))))) (not_mem_freeVars_or hC2B hC3B))
            (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (freshInCtx_nil _))))
      refine exE 620 (hFrU 620 (by omega) (by omega)) (hQNF 620 (Or.inr (by omega))) (ex_alias_intro 620 (.var 801) (by simp [Term.vars])) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFrU 621 (by omega) (by omega)))
        (hQNF 621 (Or.inr (by omega))) (ex_alias_intro 621 (.var 802) (by simp [Term.vars])) ?_
      refine exI_below 820 (.var 620) _ (allBoundIn_ex (by omega) (by omega) (hQBodyB _ _)) (tbv 620) ?_
      simp only [Form.ex, Form.and, Form.or, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
        consT_subst, domByStream_subst _ _ _ 820 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide]
      refine exI_below 821 (.var 621) _ (hQBodyB _ _) (tbv 621) ?_
      simp only [Form.subst, ↓reduceIte, consT_subst, domByStream_subst _ _ _ 821 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 821 by decide, show (710 : Nat) ≠ 821 by decide, show (711 : Nat) ≠ 821 by decide, show (712 : Nat) ≠ 821 by decide, show (620 : Nat) ≠ 821 by decide]
      exact andI (eqTrans (andEL (andER (weakHead (weakHead ht)))) (cons_congr (eqSymm (weakHead assumeHead)) (eqSymm assumeHead)))
        (orIL (ltRwR (.var 711) (eqSymm (weakHead assumeHead)) (weakHead (weakHead hlt))))
    · -- Clause 2: cur = [a], x = a, DomByStream B0 B0 r'
      refine exE3 800 801 802
        (freshInCtx_cons (hEx3 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 800 (by omega) (by omega)) (hEx5 800 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 800 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 800 (by omega) (by omega)) (hEx5 800 (by omega) (by omega)))) (freshInCtx_cons (hHNF 800 (by omega) (by omega)) (freshInCtx_nil _)))))
        (freshInCtx_cons (hEx3 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 801 (by omega) (by omega)) (hEx5 801 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 801 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 801 (by omega) (by omega)) (hEx5 801 (by omega) (by omega)))) (freshInCtx_cons (hHNF 801 (by omega) (by omega)) (freshInCtx_nil _)))))
        (freshInCtx_cons (hEx3 802 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 802 (by omega) (by omega)) (hEx5 802 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 802 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 802 (by omega) (by omega)) (hEx5 802 (by omega) (by omega)))) (freshInCtx_cons (hHNF 802 (by omega) (by omega)) (freshInCtx_nil _)))))
        (hQNF 800 (Or.inl (by omega))) (hQNF 801 (Or.inl (by omega))) (hQNF 802 (Or.inl (by omega))) assumeHead ?_
      haveP ht := tup3_inj (andEL assumeHead)
      haveP hrc := cons_inj (andER (andER ht))
      haveP hD := domByStream_congr (to900v 800) (to900v 800) (to900v 802) (to900v 700) (to900v 700) (to900v 712)
        (eqSymm (andEL ht)) (eqSymm (andEL ht)) (eqSymm (andER hrc)) (andER assumeHead)
      refine exI_below 820 (.var 711) _ (allBoundIn_ex (by omega) (by omega) (hQBodyB _ _)) (tbv 711) ?_
      simp only [Form.ex, Form.and, Form.or, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
        consT_subst, domByStream_subst _ _ _ 820 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide]
      refine exI_below 821 .zero _ (hQBodyB _ _) tb0 ?_
      simp only [Form.subst, ↓reduceIte, consT_subst, domByStream_subst _ _ _ 821 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 821 by decide, show (710 : Nat) ≠ 821 by decide, show (711 : Nat) ≠ 821 by decide, show (712 : Nat) ≠ 821 by decide]
      exact andI (eqTrans (andEL (andER ht)) (cons_congr (eqSymm (andEL hrc)) (eqRefl _)))
        (orIR (andI (eqRefl _) (orIL (andI (eqRefl _) hD))))
    · -- Clause 3: cur = a :: b :: cs, x = a, DomByStream B0 (b :: cs) r'
      refine Stair28ToHardy.WormOpsPA.exE5 800 801 802 803 804
        (freshInCtx_cons (hEx5 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 800 (by omega) (by omega)) (hEx5 800 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 800 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 800 (by omega) (by omega)) (hEx5 800 (by omega) (by omega)))) (freshInCtx_cons (hHNF 800 (by omega) (by omega)) (freshInCtx_nil _)))))
        (freshInCtx_cons (hEx5 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 801 (by omega) (by omega)) (hEx5 801 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 801 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 801 (by omega) (by omega)) (hEx5 801 (by omega) (by omega)))) (freshInCtx_cons (hHNF 801 (by omega) (by omega)) (freshInCtx_nil _)))))
        (freshInCtx_cons (hEx5 802 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 802 (by omega) (by omega)) (hEx5 802 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 802 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 802 (by omega) (by omega)) (hEx5 802 (by omega) (by omega)))) (freshInCtx_cons (hHNF 802 (by omega) (by omega)) (freshInCtx_nil _)))))
        (freshInCtx_cons (hEx5 803 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 803 (by omega) (by omega)) (hEx5 803 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 803 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 803 (by omega) (by omega)) (hEx5 803 (by omega) (by omega)))) (freshInCtx_cons (hHNF 803 (by omega) (by omega)) (freshInCtx_nil _)))))
        (freshInCtx_cons (hEx5 804 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hEx3 804 (by omega) (by omega)) (hEx5 804 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (hExLt 804 (by omega) (by omega)) (not_mem_freeVars_or (hEx3 804 (by omega) (by omega)) (hEx5 804 (by omega) (by omega)))) (freshInCtx_cons (hHNF 804 (by omega) (by omega)) (freshInCtx_nil _)))))
        (hQNF 800 (Or.inl (by omega))) (hQNF 801 (Or.inl (by omega))) (hQNF 802 (Or.inl (by omega))) (hQNF 803 (Or.inl (by omega))) (hQNF 804 (Or.inl (by omega)))
        assumeHead ?_
      haveP ht := tup3_inj (andEL assumeHead)
      haveP hrc := cons_inj (andER (andER ht))
      have hFr620 : FreshInCtx 620 [
          Form.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
            (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804)),
          .ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
            (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804))))))),
          .or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
              (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))) (DomByStream (.var 800) (.var 800) (.var 802))))))
            (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
              (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
              (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804)))))))),
          .or (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
              (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804)))) (.lt (.var 803) (.var 801))))))))
            (.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
                (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))) (DomByStream (.var 800) (.var 800) (.var 802))))))
              (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
                (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
                (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804))))))))),
          DomByStream (.var 700) (.var 710) (consT (.var 711) (.var 712))] := by
        have hC3b : 620 ∉ (Form.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (consT (.var 802) (.var 803))) (consT (.var 801) (.var 804))))
            (DomByStream (.var 800) (consT (.var 802) (.var 803)) (.var 804))).freeVars :=
          not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (not_mem_tup3_vars (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
            (domByStream_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
        have hC3e : 620 ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 _))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hC3b)))))))))
        have hC2e : 620 ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) .zero) (consT (.var 801) (.var 802)))) (DomByStream (.var 800) (.var 800) (.var 802)))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (not_mem_tup3_vars (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
            (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))
        have hLte : 620 ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (tup3 (.var 700) (.var 710) (consT (.var 711) (.var 712)))
            (tup3 (.var 800) (consT (.var 801) (.var 802)) (consT (.var 803) (.var 804)))) (.lt (.var 803) (.var 801)))))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (not_mem_tup3_vars (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
            (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h)))))))))))
        exact freshInCtx_cons hC3b (freshInCtx_cons hC3e (freshInCtx_cons (not_mem_freeVars_or hC2e hC3e)
          (freshInCtx_cons (not_mem_freeVars_or hLte (not_mem_freeVars_or hC2e hC3e))
            (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (freshInCtx_nil _)))))
      refine exE 620 hFr620 (hQNF 620 (Or.inr (by omega)))
        (ex_alias_intro 620 (consT (.var 802) (.var 803)) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP hD := domByStream_congr (to900v 800) (termOutside_consT (to900v 802) (to900v 803)) (to900v 804)
        (to900v 700) (to900v 620) (to900v 712)
        (eqSymm (andEL (weakHead ht))) (eqSymm assumeHead) (eqSymm (andER (weakHead hrc))) (andER (weakHead assumeHead))
      haveP hNe0 : Form.neg (.eq (.var 620) .zero) := negI (negE (cons_ne_zero (.var 802) (.var 803)) (eqTrans (eqSymm (weakHead assumeHead)) assumeHead))
      refine exI_below 820 (.var 711) _ (allBoundIn_ex (by omega) (by omega) (hQBodyB _ _)) (tbv 711) ?_
      simp only [Form.ex, Form.and, Form.or, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
        consT_subst, domByStream_subst _ _ _ 820 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide]
      refine exI_below 821 (.var 620) _ (hQBodyB _ _) (tbv 620) ?_
      simp only [Form.subst, ↓reduceIte, consT_subst, domByStream_subst _ _ _ 821 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 821 by decide, show (710 : Nat) ≠ 821 by decide, show (711 : Nat) ≠ 821 by decide, show (712 : Nat) ≠ 821 by decide]
      exact andI (eqTrans (andEL (andER (weakHead ht))) (cons_congr (eqSymm (andEL (weakHead hrc))) (eqSymm assumeHead)))
        (orIR (andI (eqRefl _) (orIR (andI hNe0 hD))))
  have hI := inst_closed_fn4 (Γ := Γ) (fun b' c' x' r'' => .imp (DomByStream b' c' (consT x' r'')) (Q b' c' x' r''))
    (fun _ _ _ _ => allBoundIn_imp (domByStream_boundIn _ _ _) (hQB _ _ _ _))
    (fun _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
      have hne0 : (820 : Nat) ≠ v := by omega
      have hne1 : (821 : Nat) ≠ v := by omega
      simp only [Q, Form.ex, Form.and, Form.or, Form.subst, hne0, hne1, ↓reduceIte,
        domByStream_subst _ _ _ v hv9, consT_subst, Term.subst])
    hB hc hx hr' hCl
  exact impE hI h

theorem domByStream_elim_nil_cur {Γ : List Form} {B0 x r' : Term}
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hr' : TermBelow 800 r')
    (h : Prov Γ (DomByStream B0 .zero (consT x r'))) : Prov Γ .bot := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.imp (DomByStream (.var 700) .zero (consT (.var 710) (.var 711))) .bot)))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI ?_)))
    haveP hE := domByStream_elim_cons_raw (tbv 700) tb0 (tbv 710) (tbv 711) assumeHead
    refine exE2 820 821
      (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (freshInCtx_nil _))
      (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (freshInCtx_nil _))
      (by decide) (by decide) hE ?_
    exact negE (cons_ne_zero (.var 820) (.var 821)) (eqSymm (andEL assumeHead))
  exact impE (inst_closed_fn3 (Γ := Γ) (fun b' x' r'' => .imp (DomByStream b' .zero (consT x' r'')) .bot)
    (fun _ _ _ => allBoundIn_imp (domByStream_boundIn _ _ _) (fun _ h => nomatch h))
    (fun _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [Form.bot, Form.subst, domByStream_subst _ _ _ v hv9, consT_subst, Term.subst])
    hB hx hr' hCl) h

theorem domByStream_elim_cons_single {Γ : List Form} {B0 a x r' : Term}
    (hB : TermBelow 800 B0) (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hr' : TermBelow 800 r')
    (h : Prov Γ (DomByStream B0 (consT a .zero) (consT x r'))) :
    Prov Γ (.or (.lt x a) (.and (.eq x a) (DomByStream B0 B0 r'))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (DomByStream (.var 700) (consT (.var 710) .zero) (consT (.var 711) (.var 712)))
        (.or (.lt (.var 711) (.var 710)) (.and (.eq (.var 711) (.var 710)) (DomByStream (.var 700) (.var 700) (.var 712))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI ?_))))
    haveP hE := domByStream_elim_cons_raw (tbv 700) (termBelow_consT (tbv 710) tb0) (tbv 711) (tbv 712) assumeHead
    have hFr : ∀ z, 820 ≤ z → z ≤ 821 → FreshInCtx z [DomByStream (.var 700) (consT (.var 710) .zero) (consT (.var 711) (.var 712))] := fun z _ _ =>
      freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
        (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (freshInCtx_nil _)
    have hGNF : ∀ z, 820 ≤ z → z ≤ 821 →
        z ∉ (Form.or (.lt (.var 711) (.var 710)) (.and (.eq (.var 711) (.var 710)) (DomByStream (.var 700) (.var 700) (.var 712)))).freeVars := fun z _ _ =>
      not_mem_freeVars_or (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega)
        (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine exE2 820 821 (hFr 820 (by omega) (by omega)) (hFr 821 (by omega) (by omega))
      (hGNF 820 (by omega) (by omega)) (hGNF 821 (by omega) (by omega)) hE ?_
    haveP hcs := cons_inj (andEL assumeHead)
    refine orE (andER assumeHead)
      (orIL (ltRwR (.var 711) (eqSymm (weakHead (andEL hcs))) assumeHead)) ?_
    exact orE (andER assumeHead)
      (orIR (andI (eqTrans (andEL (weakHead assumeHead)) (eqSymm (weakHead (weakHead (andEL hcs))))) (andER assumeHead)))
      (botE (negE (andEL assumeHead) (eqSymm (weakHead (weakHead (andER hcs))))))
  exact impE (inst_closed_fn4 (Γ := Γ) (fun b' a' x' r'' =>
      .imp (DomByStream b' (consT a' .zero) (consT x' r'')) (.or (.lt x' a') (.and (.eq x' a') (DomByStream b' b' r''))))
    (fun _ _ _ _ => allBoundIn_imp (domByStream_boundIn _ _ _) (allBoundIn_or (allBoundIn_lt _ _ _ _)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _))))
    (fun _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
      simp only [Form.or, Form.and, Form.subst, domByStream_subst _ _ _ v hv9, consT_subst, Term.subst])
    hB ha hx hr' hCl) h

theorem domByStream_elim_cons_cons {Γ : List Form} {B0 a b cs x r' : Term}
    (hB : TermBelow 800 B0) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hcs : TermBelow 800 cs)
    (hx : TermBelow 800 x) (hr' : TermBelow 800 r')
    (h : Prov Γ (DomByStream B0 (consT a (consT b cs)) (consT x r'))) :
    Prov Γ (.or (.lt x a) (.and (.eq x a) (DomByStream B0 (consT b cs) r'))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (DomByStream (.var 700) (consT (.var 710) (consT (.var 711) (.var 712))) (consT (.var 713) (.var 714)))
        (.or (.lt (.var 713) (.var 710)) (.and (.eq (.var 713) (.var 710)) (DomByStream (.var 700) (consT (.var 711) (.var 712)) (.var 714))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI ?_))))))
    haveP hE := domByStream_elim_cons_raw (tbv 700) (termBelow_consT (tbv 710) (termBelow_consT (tbv 711) (tbv 712))) (tbv 713) (tbv 714) assumeHead
    have hFr : ∀ z, 820 ≤ z → z ≤ 821 → FreshInCtx z [DomByStream (.var 700) (consT (.var 710) (consT (.var 711) (.var 712))) (consT (.var 713) (.var 714))] := fun z _ _ =>
      freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (freshInCtx_nil _)
    have hGNF : ∀ z, 820 ≤ z → z ≤ 821 →
        z ∉ (Form.or (.lt (.var 713) (.var 710)) (.and (.eq (.var 713) (.var 710)) (DomByStream (.var 700) (consT (.var 711) (.var 712)) (.var 714)))).freeVars := fun z _ _ =>
      not_mem_freeVars_or (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega)
        (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (domByStream_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
    refine exE2 820 821 (hFr 820 (by omega) (by omega)) (hFr 821 (by omega) (by omega))
      (hGNF 820 (by omega) (by omega)) (hGNF 821 (by omega) (by omega)) hE ?_
    haveP hcs := cons_inj (andEL assumeHead)
    refine orE (andER assumeHead)
      (orIL (ltRwR (.var 713) (eqSymm (weakHead (andEL hcs))) assumeHead)) ?_
    exact orE (andER assumeHead)
      (botE (negE (cons_ne_zero (.var 711) (.var 712)) (eqTrans (weakHead (weakHead (andER hcs))) (andEL assumeHead))))
      (orIR (andI (eqTrans (andEL (weakHead assumeHead)) (eqSymm (weakHead (weakHead (andEL hcs)))))
        (domByStream_congr (to900v 700) (to900v 821) (to900v 714) (to900v 700) (to900 (termBelow_consT (tbv 711) (tbv 712))) (to900v 714)
          (eqRefl _) (eqSymm (weakHead (weakHead (andER hcs)))) (eqRefl _) (andER assumeHead))))
  exact impE (inst_closed_fn6 (Γ := Γ) (fun b' a' b2' cs' x' r'' =>
      .imp (DomByStream b' (consT a' (consT b2' cs')) (consT x' r''))
        (.or (.lt x' a') (.and (.eq x' a') (DomByStream b' (consT b2' cs') r''))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (domByStream_boundIn _ _ _) (allBoundIn_or (allBoundIn_lt _ _ _ _)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (domByStream_boundIn _ _ _))))
    (fun _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
      simp only [Form.or, Form.and, Form.subst, domByStream_subst _ _ _ v hv9, consT_subst])
    hB ha hb hcs hx hr' hCl) h

theorem domByStream_zero_allZero {Γ : List Form} {r : Term} (hr : TermBelow 800 r)
    (hWr : Prov Γ (IsWord r)) (hZ : Prov Γ (AllZero r)) :
    Prov Γ (DomByStream (consT .zero .zero) (consT .zero .zero) r) :=
  impE (word_ind_fn0 (fun x => .imp (AllZero x) (DomByStream (consT .zero .zero) (consT .zero .zero) x))
    (fun _ => allBoundIn_imp (allZero_boundIn _) (domByStream_boundIn _ _ _))
    (fun _ z hz => by
      simp only [Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact allZero_freeVars _ z h1
      · rcases domByStream_freeVars _ _ _ z h2 with h | h | h
        · exfalso; exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
        · exfalso; exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
        · exact h)
    (fun _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
      simp only [Form.subst, allZero_subst _ v hv9, domByStream_subst _ _ _ v hv9, consT_subst, Term.subst])
    (impI (domByStream_nil (termBelow_consT tb0 tb0) (termBelow_consT tb0 tb0)))
    (impI (by
      haveP hZc := allZero_elim_cons (tbv 702) (tbv 703) assumeHead
      exact domByStream_congr (to900 (termBelow_consT tb0 tb0)) (to900 (termBelow_consT tb0 tb0)) (to900 (termBelow_consT tb0 (tbv 703)))
        (to900 (termBelow_consT tb0 tb0)) (to900 (termBelow_consT tb0 tb0)) (to900 (termBelow_consT (tbv 702) (tbv 703)))
        (eqRefl _) (eqRefl _) (cons_congr (eqSymm (andEL hZc)) (eqRefl _))
        (domByStream_eq_single (termBelow_consT tb0 tb0) tb0 (tbv 703) (impE (weakHead assumeHead) (andER hZc)))))
    hr hWr) hZ

theorem domByStream_of_allGt0_head_zero {Γ : List Form} {B0 cur v : Term}
    (hB : TermBelow 800 B0) (hc : TermBelow 800 cur) (hv : TermBelow 800 v)
    (hWc : Prov Γ (IsWord cur)) (hne : Prov Γ (.neg (.eq cur .zero))) (hGc : Prov Γ (AllGt .zero cur)) :
    Prov Γ (DomByStream B0 cur (consT .zero v)) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711
      (.imp (IsWord (.var 710)) (.imp (.neg (.eq (.var 710) .zero)) (.imp (AllGt .zero (.var 710))
        (DomByStream (.var 700) (.var 710) (consT .zero (.var 711))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    have hFr : ∀ z, 620 ≤ z → z ≤ 621 → FreshInCtx z [AllGt .zero (.var 710), .neg (.eq (.var 710) .zero), IsWord (.var 710)] := fun z _ _ =>
      freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, 620 ≤ z → z ≤ 621 → z ∉ (DomByStream (.var 700) (.var 710) (consT .zero (.var 711))).freeVars := fun z _ _ =>
      domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))
    refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 620 (by omega) (by omega)) (hFr 621 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
      (weakHead (weakHead assumeHead)) (botE (negE (weakHead (weakHead assumeHead)) assumeHead)) ?_
    haveP hGt := allGt_elim_cons tb0 (tbv 620) (tbv 621)
      (allGt_congr (to900 tb0) (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 620) (tbv 621))) (eqRefl _) (andEL assumeHead) (weakHead assumeHead))
    exact domByStream_congr (to900v 700) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 (termBelow_consT tb0 (tbv 711)))
      (to900v 700) (to900v 710) (to900 (termBelow_consT tb0 (tbv 711)))
      (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _)
      (domByStream_lt (tbv 700) (tbv 620) (tbv 621) tb0 (tbv 711) (andEL hGt))
  exact impE (impE (impE (inst_closed_fn3 (Γ := Γ) (fun b' c' v' =>
      .imp (IsWord c') (.imp (.neg (.eq c' .zero)) (.imp (AllGt .zero c') (DomByStream b' c' (consT .zero v')))))
    (fun _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (allGt_boundIn _ _) (domByStream_boundIn _ _ _))))
    (fun _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      simp only [Form.subst, isWord_subst _ x hx9, allGt_subst _ _ x hx9, domByStream_subst _ _ _ x hx9, consT_subst, Term.subst])
    hB hc hv hCl) hWc) hne) hGc

theorem domByStream_of_prefix {Γ : List Form} {u rest cur B0 : Term}
    (hu : TermBelow 800 u) (hrest : TermBelow 800 rest) (hcur : TermBelow 800 cur) (hB : TermBelow 800 B0)
    (hWu : Prov Γ (IsWord u)) (hWrest : Prov Γ (IsWord rest)) (hAp : Prov Γ (App u rest cur)) :
    Prov Γ (DomByStream B0 cur u) := by
  let F (u_ r_ c_ b_ : Term) : Form := .imp (IsWord r_) (.imp (App u_ r_ c_) (DomByStream b_ c_ u_))
  have hFB : ∀ a b c d, AllBoundIn 800 906 (F a b c d) := fun _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (domByStream_boundIn _ _ _))
  have hFFV : ∀ a b c d z, z ∈ (F a b c d).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · rcases app_freeVars _ _ _ z h2 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    · rcases domByStream_freeVars _ _ _ z h3 with h | h | h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h
  have hFSub : ∀ a b c d x, (x < 800 ∨ 906 ≤ x) → ∀ s, (F a b c d).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) :=
    fun _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      simp only [F, Form.subst, isWord_subst _ x hx9, app_subst _ _ _ x hx9, domByStream_subst _ _ _ x hx9]
  have hR := word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub
    (impI (impI (domByStream_nil (tbv 712) (tbv 711))))
    (by
      refine impI (impI ?_)
      let Δ0 := [App (consT (.var 702) (.var 703)) (.var 710) (.var 711), IsWord (.var 710),
        .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 622 → FreshInCtx z Δ0 := fun z _ _ =>
        freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ z hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 622 → z ∉ (DomByStream (.var 712) (.var 711) (consT (.var 702) (.var 703))).freeVars := fun z _ _ =>
        domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead) ?_
      haveP hW620 := app_isWord (tbv 703) (tbv 710) (tbv 620)
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead)) (andER assumeHead)
      let Δ1 := Form.and (.eq (.var 711) (consT (.var 702) (.var 620))) (App (.var 703) (.var 710) (.var 620)) :: Δ0
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 622 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 620) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) hW620 ?_ ?_
      · haveP h703 := andEL (app_eq_nil_800 (tbv 703) (tbv 710)
          (app_congr (to900v 703) (to900v 710) (to900v 620) (to900v 703) (to900v 710) (to900 tb0) (eqRefl _) (eqRefl _) assumeHead (andER (weakHead assumeHead))))
        exact domByStream_congr (to900v 712) (to900 (termBelow_consT (tbv 702) tb0)) (to900 (termBelow_consT (tbv 702) tb0))
          (to900v 712) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
          (eqRefl _) (eqTrans (cons_congr (eqRefl _) (eqSymm assumeHead)) (eqSymm (andEL (weakHead assumeHead))))
          (cons_congr (eqRefl _) (eqSymm h703)) (domByStream_eq_single (tbv 712) (tbv 702) tb0 (domByStream_nil (tbv 712) (tbv 712)))
      · haveP hIH := inst_all_fn3 (F (.var 703)) (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv _ => by simp only [hFSub _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (termBelow_consT (tbv 621) (tbv 622)) (tbv 712) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hSub := impE (impE hIH (weakHead (weakHead (weakHead assumeHead))))
          (app_congr (to900v 703) (to900v 710) (to900v 620) (to900v 703) (to900v 710) (to900 (termBelow_consT (tbv 621) (tbv 622)))
            (eqRefl _) (eqRefl _) (andEL assumeHead) (andER (weakHead assumeHead)))
        exact domByStream_congr (to900v 712) (to900 (termBelow_consT (tbv 702) (termBelow_consT (tbv 621) (tbv 622))))
          (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 712) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
          (eqRefl _) (eqTrans (cons_congr (eqRefl _) (eqSymm (andEL assumeHead))) (eqSymm (andEL (weakHead assumeHead)))) (eqRefl _)
          (domByStream_eq_cons (tbv 712) (tbv 702) (tbv 621) (tbv 622) (tbv 703) hSub))
    hu hrest hcur hB hWu
  exact impE (impE hR hWrest) hAp

theorem domByStream_prepend_period {Γ : List Form} {cur w cw B0 : Term}
    (hcur : TermBelow 800 cur) (hw : TermBelow 800 w) (hcw : TermBelow 800 cw) (hB : TermBelow 800 B0)
    (hWc : Prov Γ (IsWord cur)) (hne : Prov Γ (.neg (.eq cur .zero)))
    (hAp : Prov Γ (App cur w cw)) (hD : Prov Γ (DomByStream B0 B0 w)) :
    Prov Γ (DomByStream B0 cur cw) := by
  let F (c_ w_ cw_ b_ : Term) : Form :=
    .imp (.neg (.eq c_ .zero)) (.imp (App c_ w_ cw_) (.imp (DomByStream b_ b_ w_) (DomByStream b_ c_ cw_)))
  have hFB : ∀ a b c d, AllBoundIn 800 906 (F a b c d) := fun _ _ _ _ =>
    allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (domByStream_boundIn _ _ _) (domByStream_boundIn _ _ _)))
  have hFFV : ∀ a b c d z, z ∈ (F a b c d).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with (h | h) | h2 | h3 | h4
    · exact Or.inl h
    · simp [Term.vars] at h
    · rcases app_freeVars _ _ _ z h2 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    · rcases domByStream_freeVars _ _ _ z h3 with h | h | h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inl h)
    · rcases domByStream_freeVars _ _ _ z h4 with h | h | h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))
  have hFSub : ∀ a b c d x, (x < 800 ∨ 906 ≤ x) → ∀ s, (F a b c d).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) :=
    fun _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
      simp only [F, Form.subst, app_subst _ _ _ x hx9, domByStream_subst _ _ _ x hx9, Term.subst]
  have hR := word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub
    (impI (impI (impI (botE (negE (weakHead (weakHead assumeHead)) (eqRefl .zero))))))
    (by
      refine impI (impI (impI ?_))
      let Δ0 := [DomByStream (.var 712) (.var 712) (.var 710), App (consT (.var 702) (.var 703)) (.var 710) (.var 711),
        .neg (.eq (consT (.var 702) (.var 703)) .zero), .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 622 → FreshInCtx z Δ0 := fun z _ _ =>
        freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_append] at hm; rcases hm with h | h; exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h; simp [Term.vars] at h)
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ z hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 622 → z ∉ (DomByStream (.var 712) (consT (.var 702) (.var 703)) (.var 711)).freeVars := fun z _ _ =>
        domByStream_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)) ?_
      let Δ1 := Form.and (.eq (.var 711) (consT (.var 702) (.var 620))) (App (.var 703) (.var 710) (.var 620)) :: Δ0
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 622 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 703) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · haveP h620 := app_elim_nil (tbv 710) (tbv 620)
          (app_congr (to900v 703) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (andER (weakHead assumeHead)))
        exact domByStream_congr (to900v 712) (to900 (termBelow_consT (tbv 702) tb0)) (to900 (termBelow_consT (tbv 702) (tbv 710)))
          (to900v 712) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 711)
          (eqRefl _) (cons_congr (eqRefl _) (eqSymm assumeHead))
          (eqTrans (cons_congr (eqRefl _) (eqSymm h620)) (eqSymm (andEL (weakHead assumeHead))))
          (domByStream_eq_single (tbv 712) (tbv 702) (tbv 710) (weakHead (weakHead assumeHead)))
      · haveP hIH := inst_all_fn3 (F (.var 703)) (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv _ => by simp only [hFSub _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (tbv 620) (tbv 712) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        haveP hNe703 : Form.neg (.eq (.var 703) .zero) := negI (negE (cons_ne_zero (.var 621) (.var 622)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))
        haveP hSub := domByStream_congr (to900v 712) (to900v 703) (to900v 620)
          (to900v 712) (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900v 620) (eqRefl _) (andEL assumeHead) (eqRefl _)
          (impE (impE (impE hIH hNe703) (andER (weakHead assumeHead))) (weakHead (weakHead assumeHead)))
        exact domByStream_congr (to900v 712) (to900 (termBelow_consT (tbv 702) (termBelow_consT (tbv 621) (tbv 622))))
          (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900v 712) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 711)
          (eqRefl _) (cons_congr (eqRefl _) (eqSymm (andEL assumeHead))) (eqSymm (andEL (weakHead assumeHead)))
          (domByStream_eq_cons (tbv 712) (tbv 702) (tbv 621) (tbv 622) (tbv 620) hSub))
    hcur hw hcw hB hWc
  exact impE (impE (impE hR hne) hAp) hD

theorem domByStream_append_zero {Γ : List Form} {r B0 cur v rv : Term}
    (hr : TermBelow 800 r) (hB : TermBelow 800 B0) (hc : TermBelow 800 cur) (hv : TermBelow 800 v) (hrv : TermBelow 800 rv)
    (hWr : Prov Γ (IsWord r)) (hWB : Prov Γ (IsWord B0)) (hWc : Prov Γ (IsWord cur))
    (hBne : Prov Γ (.neg (.eq B0 .zero))) (hcne : Prov Γ (.neg (.eq cur .zero)))
    (hGB : Prov Γ (AllGt .zero B0)) (hGc : Prov Γ (AllGt .zero cur))
    (hD : Prov Γ (DomByStream B0 cur r)) (hAp : Prov Γ (App r (consT .zero v) rv)) :
    Prov Γ (DomByStream B0 cur rv) := by
  let F (r_ b_ c_ v_ rv_ : Term) : Form :=
    .imp (IsWord b_) (.imp (IsWord c_) (.imp (.neg (.eq b_ .zero)) (.imp (.neg (.eq c_ .zero))
      (.imp (AllGt .zero b_) (.imp (AllGt .zero c_) (.imp (DomByStream b_ c_ r_) (.imp (App r_ (consT .zero v_) rv_)
        (DomByStream b_ c_ rv_))))))))
  have hFB : ∀ a b c d e, AllBoundIn 800 906 (F a b c d e) := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (allGt_boundIn _ _)
        (allBoundIn_imp (domByStream_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (domByStream_boundIn _ _ _))))))))
  have hFFV : ∀ a b c d e z, z ∈ (F a b c d e).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars :=
    fun _ _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | (h3 | h3) | (h4 | h4) | h5 | h6 | h7 | h8 | h9
      · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
      · exact Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h2)))
      · exact Or.inr (Or.inl h3)
      · simp [Term.vars] at h3
      · exact Or.inr (Or.inr (Or.inl h4))
      · simp [Term.vars] at h4
      · rcases allGt_freeVars _ _ z h5 with h | h; simp [Term.vars] at h; exact Or.inr (Or.inl h)
      · rcases allGt_freeVars _ _ z h6 with h | h; simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inl h))
      · rcases domByStream_freeVars _ _ _ z h7 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h
      · rcases app_freeVars _ _ _ z h8 with h | h | h
        · exact Or.inl h
        · rcases (pairT_vars .zero _ z).mp h with h | h; simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases domByStream_freeVars _ _ _ z h9 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hFSub : ∀ a b c d e x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (F a b c d e).subst x s = F (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) (e.subst x s) := fun _ _ _ _ _ x hx _ => by
    have hx9 : x < 900 ∨ 906 ≤ x := (by omega)
    simp only [F, Form.subst, isWord_subst _ x hx9, allGt_subst _ _ x hx9, domByStream_subst _ _ _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]
  have hR := word_ind_fn4 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI (impI (impI (impI (impI (impI ?_)))))))
      haveP hEq := app_elim_nil (termBelow_consT tb0 (tbv 712)) (tbv 713) assumeHead
      exact domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT tb0 (tbv 712)))
        (to900v 710) (to900v 711) (to900v 713) (eqRefl _) (eqRefl _) (eqSymm hEq)
        (domByStream_of_allGt0_head_zero (tbv 710) (tbv 711) (tbv 712)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
          (weakHead (weakHead assumeHead))))
    (by
      refine impI (impI (impI (impI (impI (impI (impI (impI ?_)))))))
      let Δ0 := [App (consT (.var 702) (.var 703)) (consT .zero (.var 712)) (.var 713),
        DomByStream (.var 710) (.var 711) (consT (.var 702) (.var 703)), AllGt .zero (.var 711), AllGt .zero (.var 710),
        .neg (.eq (.var 711) .zero), .neg (.eq (.var 710) .zero), IsWord (.var 711), IsWord (.var 710),
        .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)]
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 624 → FreshInCtx z Δ0 := fun z _ _ =>
        freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega))
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                  (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
                    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                        (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ _ z hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
                          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 624 → z ∉ (DomByStream (.var 710) (.var 711) (.var 713)).freeVars := fun z _ _ =>
        domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (termBelow_consT tb0 (tbv 712)) (tbv 713)
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) assumeHead) ?_
      let Δ1 := Form.and (.eq (.var 713) (consT (.var 702) (.var 620))) (App (.var 703) (consT .zero (.var 712)) (.var 620)) :: Δ0
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 624 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead)) ?_
      haveP hGc := allGt_elim_cons tb0 (tbv 621) (tbv 622)
        (allGt_congr (to900 tb0) (to900v 711) (to900 tb0) (to900 (termBelow_consT (tbv 621) (tbv 622))) (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      let Δ2 := Form.and (.eq (.var 711) (consT (.var 621) (.var 622))) (IsWord (.var 622)) :: Δ1
      have hFr2 : ∀ z, 623 ≤ z → z ≤ 624 → FreshInCtx z Δ2 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega))) (hFr1 z (by omega) (by omega))
      refine isWord_cases 623 624 (by decide) (by decide) (by decide) (tbv 622) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr2 623 (by omega) (by omega)) (hFr2 624 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) (andER assumeHead) ?_ ?_
      · haveP hDe := domByStream_elim_cons_single (tbv 710) (tbv 621) (tbv 702) (tbv 703)
          (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900v 710) (to900 (termBelow_consT (tbv 621) tb0)) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (cons_congr (eqRefl _) assumeHead)) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        refine orE hDe
          (domByStream_congr (to900v 710) (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT (tbv 702) (tbv 620)))
            (to900v 710) (to900v 711) (to900v 713) (eqRefl _) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead)))))
            (domByStream_lt (tbv 710) (tbv 621) (tbv 622) (tbv 702) (tbv 620) assumeHead)) ?_
        haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (tbv 710) (tbv 712) (tbv 620)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
        haveP hSub := impE (impE (impE (impE (impE (impE (impE (impE hIH
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (andER assumeHead)) (andER (weakHead (weakHead (weakHead assumeHead))))
        exact domByStream_congr (to900v 710) (to900 (termBelow_consT (tbv 621) tb0)) (to900 (termBelow_consT (tbv 621) (tbv 620)))
          (to900v 710) (to900v 711) (to900v 713) (eqRefl _)
          (eqTrans (cons_congr (eqRefl _) (eqSymm (weakHead assumeHead))) (eqSymm (andEL (weakHead (weakHead assumeHead)))))
          (eqTrans (cons_congr (eqSymm (andEL assumeHead)) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (domByStream_eq_single (tbv 710) (tbv 621) (tbv 620) hSub)
      · haveP hDe := domByStream_elim_cons_cons (tbv 710) (tbv 621) (tbv 623) (tbv 624) (tbv 702) (tbv 703)
          (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900v 710) (to900 (termBelow_consT (tbv 621) (termBelow_consT (tbv 623) (tbv 624)))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (cons_congr (eqRefl _) (andEL assumeHead))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        refine orE hDe
          (domByStream_congr (to900v 710) (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT (tbv 702) (tbv 620)))
            (to900v 710) (to900v 711) (to900v 713) (eqRefl _) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead)))))
            (domByStream_lt (tbv 710) (tbv 621) (tbv 622) (tbv 702) (tbv 620) assumeHead)) ?_
        haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (termBelow_consT (tbv 623) (tbv 624)) (tbv 712) (tbv 620)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
        haveP hSub := impE (impE (impE (impE (impE (impE (impE (impE hIH
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (isWord_cons (tbv 623) (tbv 624) (andER (weakHead assumeHead))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (cons_ne_zero (.var 623) (.var 624)))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (allGt_congr (to900 tb0) (to900v 622) (to900 tb0) (to900 (termBelow_consT (tbv 623) (tbv 624))) (eqRefl _) (andEL (weakHead assumeHead)) (weakHead (weakHead (andER hGc)))))
          (andER assumeHead)) (andER (weakHead (weakHead (weakHead assumeHead))))
        exact domByStream_congr (to900v 710) (to900 (termBelow_consT (tbv 621) (termBelow_consT (tbv 623) (tbv 624))))
          (to900 (termBelow_consT (tbv 621) (tbv 620))) (to900v 710) (to900v 711) (to900v 713) (eqRefl _)
          (eqTrans (cons_congr (eqRefl _) (eqSymm (andEL (weakHead assumeHead)))) (eqSymm (andEL (weakHead (weakHead assumeHead)))))
          (eqTrans (cons_congr (eqSymm (andEL assumeHead)) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (domByStream_eq_cons (tbv 710) (tbv 621) (tbv 623) (tbv 624) (tbv 620) hSub))
    hr hB hc hv hrv hWr
  exact impE (impE (impE (impE (impE (impE (impE (impE hR hWB) hWc) hBne) hcne) hGB) hGc) hD) hAp

/-- If `AllGt 0 u`, `WormLtLex x u`, `cur = u ++ [0]`, and `rv = x` or `rv = x ++ 0 :: v`,
    then `DomByStream B0 cur rv`. -/
theorem domByStream_of_ltLex {Γ : List Form} {u x cur B0 rv : Term}
    (hu : TermBelow 800 u) (hx : TermBelow 800 x) (hcur : TermBelow 800 cur) (hB : TermBelow 800 B0) (hrv : TermBelow 800 rv)
    (hWu : Prov Γ (IsWord u)) (hWx : Prov Γ (IsWord x)) (hGu : Prov Γ (AllGt .zero u))
    (hLt : Prov Γ (WormLtLex x u)) (hApC : Prov Γ (App u (consT .zero .zero) cur))
    (hRv : Prov Γ (.or (.eq rv x) (.ex 820 (App x (consT .zero (.var 820)) rv)))) :
    Prov Γ (DomByStream B0 cur rv) := by
  let F (u_ x_ c_ b_ rv_ : Term) : Form :=
    .imp (IsWord x_) (.imp (AllGt .zero u_) (.imp (WormLtLex x_ u_) (.imp (App u_ (consT .zero .zero) c_)
      (.imp (.or (.eq rv_ x_) (.ex 820 (App x_ (consT .zero (.var 820)) rv_))) (DomByStream b_ c_ rv_)))))
  have hFB : ∀ a b c d e, AllBoundIn 800 906 (F a b c d e) := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (wormLtLex_boundIn _ _)
      (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (allBoundIn_or (allBoundIn_eq _ _ _ _)
        (allBoundIn_ex (by omega) (by omega) (app_boundIn _ _ _))) (domByStream_boundIn _ _ _)))))
  have hFFV : ∀ a b c d e z, z ∈ (F a b c d e).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars :=
    fun _ _ _ _ _ z hz => by
      simp only [F, Form.or, Form.ex, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | h4 | (((h5 | h5) | ⟨h6, h820⟩) | h7)
      · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
      · rcases allGt_freeVars _ _ z h2 with h | h; simp [Term.vars] at h; exact Or.inl h
      · rcases wormLtLex_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inl h); exact Or.inl h
      · rcases app_freeVars _ _ _ z h4 with h | h | h
        · exact Or.inl h
        · exfalso; exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
      · exact Or.inr (Or.inl h5)
      · rcases app_freeVars _ _ _ z h6 with h | h | h
        · exact Or.inr (Or.inl h)
        · rcases (pairT_vars .zero _ z).mp h with h | h; simp [Term.vars] at h; simp [Term.vars] at h; exact absurd h h820
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases domByStream_freeVars _ _ _ z h7 with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hFSub : ∀ a b c d e v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv _ => by
    have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
    have hne : (820 : Nat) ≠ v := by omega
    simp only [F, Form.or, Form.ex, Form.subst, hne, ↓reduceIte,
      isWord_subst _ v hv9, allGt_subst _ _ v hv9, wormLtLex_subst _ _ v hv9, app_subst _ _ _ v hv9, domByStream_subst _ _ _ v hv9, consT_subst, Term.subst]
  have hR := word_ind_fn4 (Γ := Γ) F hFB hFFV hFSub
    (impI (impI (impI (impI (impI (botE (negE (wormLtLex_not_nil_right (tbv 710)) (weakHead (weakHead assumeHead)))))))))
    (by
      refine impI (impI (impI (impI (impI ?_))))
      let Δ0 := [Form.or (.eq (.var 713) (.var 710)) (.ex 820 (App (.var 710) (consT .zero (.var 820)) (.var 713))),
        App (consT (.var 702) (.var 703)) (consT .zero .zero) (.var 711), WormLtLex (.var 710) (consT (.var 702) (.var 703)),
        AllGt .zero (consT (.var 702) (.var 703)), IsWord (.var 710),
        .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)]
      have hFr0 : ∀ z, (620 ≤ z ∧ z ≤ 626) ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (by rcases hz with h | rfl
                · exact not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
                · exact not_mem_freeVars_ex_self 820 _))
          (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
            (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ _ z hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
                    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))
      have hGNF : ∀ z, (620 ≤ z ∧ z ≤ 626) ∨ z = 820 → z ∉ (DomByStream (.var 712) (.var 711) (.var 713)).freeVars := fun z _ =>
        domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      haveP hGtU := allGt_elim_cons tb0 (tbv 702) (tbv 703) (weakHead (weakHead (weakHead assumeHead)))
      refine exE 620 (hFr0 620 (Or.inl (by omega))) (hGNF 620 (Or.inl (by omega)))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (termBelow_consT tb0 tb0) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (weakHead assumeHead)) ?_
      -- cur' = 620 is nonempty (App 703 [0] 620)
      haveP hW620 := app_isWord (tbv 703) (termBelow_consT tb0 tb0) (tbv 620)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (isWord_cons tb0 tb0 isWord_nil) (andER assumeHead)
      let Δ1 := Form.and (.eq (.var 711) (consT (.var 702) (.var 620))) (App (.var 703) (consT .zero .zero) (.var 620)) :: Δ0
      have hFr1 : ∀ z, (621 ≤ z ∧ z ≤ 626) ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
          (hFr0 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr rfl))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (Or.inl (by omega))) (hFr1 622 (Or.inl (by omega))) (hGNF 621 (Or.inl (by omega))) (hGNF 622 (Or.inl (by omega)))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · -- x = 0: rv = 0 (nil) or rv = 0 :: v (lt since 0 < 702)
        refine orE (weakHead (weakHead assumeHead))
          (domByStream_congr (to900v 712) (to900v 711) (to900 tb0) (to900v 712) (to900v 711) (to900v 713)
            (eqRefl _) (eqRefl _) (eqSymm (eqTrans assumeHead (weakHead assumeHead))) (domByStream_nil (tbv 712) (tbv 711))) ?_
        let Δ2 := Form.eq (.var 710) .zero :: Δ1
        have hFr2 : ∀ z, z = 623 ∨ z = 820 → FreshInCtx z Δ2 := fun z hz =>
          freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
            (hFr1 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr rfl))
        refine exE_as 820 623 assumeHead (app_boundIn _ _ _) (by decide)
          (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr2 820 (Or.inr rfl))) (hGNF 820 (Or.inr rfl))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) (hFr2 623 (Or.inl rfl)))
          (hGNF 623 (Or.inl (by omega)))
          (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) ?_
        haveP hAp0 : App (.var 710) (consT .zero (.var 623)) (.var 713) := by
          simpa only [app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
            show (710 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide] using assumeHead
        haveP hRv0 := app_elim_nil (termBelow_consT tb0 (tbv 623)) (tbv 713)
          (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 623))) (to900v 713)
            (to900 tb0) (to900 (termBelow_consT tb0 (tbv 623))) (to900v 713) (weakHead (weakHead assumeHead)) (eqRefl _) (eqRefl _) hAp0)
        exact domByStream_congr (to900v 712) (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900 (termBelow_consT tb0 (tbv 623)))
          (to900v 712) (to900v 711) (to900v 713) (eqRefl _) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm hRv0)
          (domByStream_lt (tbv 712) (tbv 702) (tbv 620) tb0 (tbv 623) (weakHead (weakHead (weakHead (weakHead (andEL hGtU))))))
      · -- x = 621 :: 622: unpack rv = 621 :: rv' (var 623) with rv' = 622 ∨ ∃ 820, App 622 (0 :: 820) rv'!
        let Δ2 := Form.and (.eq (.var 710) (consT (.var 621) (.var 622))) (IsWord (.var 622)) :: Δ1
        have hFr2 : ∀ z, (623 ≤ z ∧ z ≤ 626) ∨ z = 820 → FreshInCtx z Δ2 := fun z hz =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (isWord_not_free (by simp [Term.vars]; omega))) (hFr1 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr rfl))
        haveP hExRv : Form.ex 623 (.and (.eq (.var 713) (consT (.var 621) (.var 623)))
            (.or (.eq (.var 623) (.var 622)) (.ex 820 (App (.var 622) (consT .zero (.var 820)) (.var 623))))) := by
          refine orE (weakHead (weakHead assumeHead)) ?_ ?_
          · refine exI_below 623 (.var 622) _ (allBoundIn_and (allBoundIn_eq _ _ _ _)
              (allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_ex (by omega) (by omega) (app_boundIn _ _ _)))) (tbv 622) ?_
            simp only [Form.and, Form.or, Form.ex, Form.subst, show (820 : Nat) ≠ 623 by decide, ↓reduceIte,
              consT_subst, app_subst _ _ _ 623 (Or.inl (by decide)), Term.subst,
              show (713 : Nat) ≠ 623 by decide, show (621 : Nat) ≠ 623 by decide, show (622 : Nat) ≠ 623 by decide]
            exact andI (eqTrans assumeHead (andEL (weakHead assumeHead))) (orIL (eqRefl _))
          · have hExGNF : ∀ z, z = 624 ∨ z = 625 ∨ z = 820 →
                z ∉ (Form.ex 623 (.and (.eq (.var 713) (consT (.var 621) (.var 623)))
                  (.or (.eq (.var 623) (.var 622)) (.ex 820 (App (.var 622) (consT .zero (.var 820)) (.var 623)))))).freeVars := fun z hz =>
              not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
                (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                (not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (by rcases hz with rfl | rfl | rfl
                      · exact not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
                      · exact not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
                      · exact not_mem_freeVars_ex_self 820 _))))
            refine exE_as 820 624 assumeHead (app_boundIn _ _ _) (by decide)
              (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr2 820 (Or.inr rfl))) (hExGNF 820 (Or.inr (Or.inr rfl)))
              (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) (hFr2 624 (Or.inl (by omega))))
              (hExGNF 624 (Or.inl rfl))
              (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) ?_
            haveP hApV : App (.var 710) (consT .zero (.var 624)) (.var 713) := by
              simpa only [app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
                show (710 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide] using assumeHead
            haveP hExC := app_elim_cons 625 (by decide) (tbv 621) (tbv 622) (termBelow_consT tb0 (tbv 624)) (tbv 713)
              (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
              (app_congr (to900v 710) (to900 (termBelow_consT tb0 (tbv 624))) (to900v 713)
                (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT tb0 (tbv 624))) (to900v 713)
                (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (eqRefl _) hApV)
            have hFr625Head : 625 ∉ ((App (.var 710) (consT .zero (.var 820)) (.var 713)).subst 820 (.var 624)).freeVars := by
              simp only [app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
                show (710 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide]
              exact app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
            refine exE 625
              (freshInCtx_cons hFr625Head
                (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) (hFr2 625 (Or.inl (by omega)))))
              (hExGNF 625 (Or.inr (Or.inl rfl))) hExC ?_
            refine exI_below 623 (.var 625) _ (allBoundIn_and (allBoundIn_eq _ _ _ _)
              (allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_ex (by omega) (by omega) (app_boundIn _ _ _)))) (tbv 625) ?_
            simp only [Form.and, Form.or, Form.ex, Form.subst, show (820 : Nat) ≠ 623 by decide, ↓reduceIte,
              consT_subst, app_subst _ _ _ 623 (Or.inl (by decide)), Term.subst,
              show (713 : Nat) ≠ 623 by decide, show (621 : Nat) ≠ 623 by decide, show (622 : Nat) ≠ 623 by decide]
            refine andI (andEL assumeHead) (orIR (exI_below 820 (.var 624) _ (app_boundIn _ _ _) (tbv 624) ?_))
            simp only [app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
              show (622 : Nat) ≠ 820 by decide, show (625 : Nat) ≠ 820 by decide]
            exact andER assumeHead
        refine exE 623 (hFr2 623 (Or.inl (by omega))) (hGNF 623 (Or.inl (by omega))) hExRv ?_
        haveP hLe := wormLtLex_elim_cons_cons (tbv 621) (tbv 622) (tbv 702) (tbv 703)
          (wormLtLex_congr (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        refine orE hLe
          (domByStream_congr (to900v 712) (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900 (termBelow_consT (tbv 621) (tbv 623)))
            (to900v 712) (to900v 711) (to900v 713) (eqRefl _) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead assumeHead)))
            (domByStream_lt (tbv 712) (tbv 702) (tbv 620) (tbv 621) (tbv 623) assumeHead)) ?_
        haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 622) (tbv 620) (tbv 712) (tbv 623)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        haveP hSub := impE (impE (impE (impE (impE hIH (andER (weakHead (weakHead assumeHead))))
          (weakHead (weakHead (weakHead (weakHead (andER hGtU)))))) (andER assumeHead))
          (andER (weakHead (weakHead (weakHead assumeHead))))) (andER (weakHead assumeHead))
        -- Split cur' = 620 via isWord_cases (620 ≠ 0 because App 703 [0] 620!)
        let Δ3 := Form.and (.eq (.var 621) (.var 702)) (WormLtLex (.var 622) (.var 703)) ::
          Form.and (.eq (.var 713) (consT (.var 621) (.var 623)))
            (.or (.eq (.var 623) (.var 622)) (.ex 820 (App (.var 622) (consT .zero (.var 820)) (.var 623)))) :: Δ2
        have hFr3 : ∀ z, 624 ≤ z → z ≤ 625 → FreshInCtx z Δ3 := fun z _ _ =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                (not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))))))
              (hFr2 z (Or.inl (by omega))))
        refine isWord_cases 624 625 (by decide) (by decide) (by decide) (tbv 620) (by simp [Term.vars]) (by simp [Term.vars])
          (hFr3 624 (by omega) (by omega)) (hFr3 625 (by omega) (by omega)) (hGNF 624 (Or.inl (by omega))) (hGNF 625 (Or.inl (by omega)))
          (weakHead (weakHead (weakHead hW620))) ?_ ?_
        · haveP h0 := andER (app_eq_nil_800 (tbv 703) (termBelow_consT tb0 tb0)
            (app_congr (to900v 703) (to900 (termBelow_consT tb0 tb0)) (to900v 620) (to900v 703) (to900 (termBelow_consT tb0 tb0)) (to900 tb0)
              (eqRefl _) (eqRefl _) assumeHead (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          exact botE (negE (cons_ne_zero .zero .zero) h0)
        · exact domByStream_congr (to900v 712) (to900 (termBelow_consT (tbv 702) (termBelow_consT (tbv 624) (tbv 625))))
            (to900 (termBelow_consT (tbv 702) (tbv 623))) (to900v 712) (to900v 711) (to900v 713) (eqRefl _)
            (eqTrans (cons_congr (eqRefl _) (eqSymm (andEL assumeHead))) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
            (eqTrans (cons_congr (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead assumeHead)))))
            (domByStream_eq_cons (tbv 712) (tbv 702) (tbv 624) (tbv 625) (tbv 623)
              (domByStream_congr (to900v 712) (to900v 620) (to900v 623) (to900v 712) (to900 (termBelow_consT (tbv 624) (tbv 625))) (to900v 623)
                (eqRefl _) (andEL assumeHead) (eqRefl _) (weakHead hSub))))
    hu hx hcur hB hrv hWu
  exact impE (impE (impE (impE (impE hR hWx) hGu) hLt) hApC) hRv

theorem incrWorm_domByStream {Γ : List Form} {r B0 cur B0' cur' r' : Term}
    (hr : TermBelow 800 r) (hB : TermBelow 800 B0) (hc : TermBelow 800 cur)
    (hB' : TermBelow 800 B0') (hc' : TermBelow 800 cur') (hr' : TermBelow 800 r')
    (hWr : Prov Γ (IsWord r)) (hWB : Prov Γ (IsWord B0)) (hWc : Prov Γ (IsWord cur))
    (hD : Prov Γ (DomByStream B0 cur r))
    (hIB : Prov Γ (IncrWorm B0 B0')) (hIc : Prov Γ (IncrWorm cur cur')) (hIr : Prov Γ (IncrWorm r r')) :
    Prov Γ (DomByStream B0' cur' r') := by
  let F (r_ b_ c_ b'_ c'_ : Term) : Form :=
    .imp (IsWord b_) (.imp (IsWord c_) (.imp (DomByStream b_ c_ r_) (.imp (IncrWorm b_ b'_) (.imp (IncrWorm c_ c'_)
      (.all 820 (.imp (IncrWorm r_ (.var 820)) (DomByStream b'_ c'_ (.var 820))))))))
  have hFB : ∀ a b c d e, AllBoundIn 800 906 (F a b c d e) := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (domByStream_boundIn _ _ _)
      (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (incrWorm_boundIn _ _) (domByStream_boundIn _ _ _)))))))
  have hFFV : ∀ a b c d e z, z ∈ (F a b c d e).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars :=
    fun _ _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | h4 | h5 | ⟨h6 | h7, h820⟩
      · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
      · exact Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h2)))
      · rcases domByStream_freeVars _ _ _ z h3 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h
      · rcases incrWorm_freeVars _ _ z h4 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases incrWorm_freeVars _ _ z h5 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases incrWorm_freeVars _ _ z h6 with h | h; exact Or.inl h; simp [Term.vars] at h; exact absurd h h820
      · rcases domByStream_freeVars _ _ _ z h7 with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · simp [Term.vars] at h; exact absurd h h820
  have hFSub : ∀ a b c d e v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv _ => by
    have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
    have hne : (820 : Nat) ≠ v := by omega
    simp only [F, Form.subst, hne, ↓reduceIte, isWord_subst _ v hv9, domByStream_subst _ _ _ v hv9, incrWorm_subst _ _ v hv9, Term.subst]
  have hR := word_ind_fn4 (Γ := Γ) F hFB hFFV hFSub
    (impI (impI (impI (impI (impI (allI 820
      (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))))
      (impI (by
        have hFr620 : FreshInCtx 620 [IncrWorm .zero (.var 820), IncrWorm (.var 711) (.var 713), IncrWorm (.var 710) (.var 712),
            DomByStream (.var 710) (.var 711) .zero, IsWord (.var 711), IsWord (.var 710)] :=
          freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))))
        refine exE 620 hFr620 (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (ex_alias_intro 620 (.var 820) (by simp [Term.vars])) ?_
        haveP h0 := incrWorm_elim_nil (tbv 620) (incrWorm_congr (to900 tb0) (to900v 820) (to900 tb0) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
        exact domByStream_congr (to900v 712) (to900v 713) (to900 tb0) (to900v 712) (to900v 713) (to900v 820)
          (eqRefl _) (eqRefl _) (eqTrans (eqSymm h0) assumeHead) (domByStream_nil (tbv 712) (tbv 713))))))))))
    (by
      refine impI (impI (impI (impI (impI ?_))))
      let Δ0 := [IncrWorm (.var 711) (.var 713), IncrWorm (.var 710) (.var 712),
        DomByStream (.var 710) (.var 711) (consT (.var 702) (.var 703)), IsWord (.var 711), IsWord (.var 710),
        .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)]
      have hFr0 : ∀ z, (620 ≤ z ∧ z ≤ 627) ∨ z = 820 → FreshInCtx z Δ0 := fun z _ =>
        freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ _ z hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
                    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))
      refine allI 820 (hFr0 820 (Or.inr rfl)) (impI ?_)
      let Δa := IncrWorm (consT (.var 702) (.var 703)) (.var 820) :: Δ0
      have hFra : ∀ z, 620 ≤ z → z ≤ 627 → FreshInCtx z Δa := fun z _ _ =>
        freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (hFr0 z (Or.inl (by omega)))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 627 → z ∉ (DomByStream (.var 712) (.var 713) (.var 820)).freeVars := fun z _ _ =>
        domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFra 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_alias_intro 620 (.var 820) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var 820) :: Δa
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 627 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFra z (by omega) (by omega))
      haveP hExR' := incrWorm_elim_cons 621 (by decide) (tbv 702) (tbv 703) (tbv 620) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (incrWorm_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 820) (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 620)
          (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
      refine exE 621 (hFr1 621 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) hExR' ?_
      let Δ2 := Form.and (.eq (.var 620) (consT (.succ (.var 702)) (.var 621))) (IncrWorm (.var 703) (.var 621)) :: Δ1
      have hFr2 : ∀ z, 622 ≤ z → z ≤ 627 → FreshInCtx z Δ2 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr1 z (by omega) (by omega))
      refine isWord_cases 622 623 (by decide) (by decide) (by decide) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr2 622 (by omega) (by omega)) (hFr2 623 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) (hGNF 623 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (botE (domByStream_elim_nil_cur (tbv 710) (tbv 702) (tbv 703)
          (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 702) (tbv 703))) (eqRefl _) assumeHead (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) ?_
      let Δ3 := Form.and (.eq (.var 711) (consT (.var 622) (.var 623))) (IsWord (.var 623)) :: Δ2
      have hFr3 : ∀ z, 624 ≤ z → z ≤ 627 → FreshInCtx z Δ3 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega))) (hFr2 z (by omega) (by omega))
      haveP hExC' := incrWorm_elim_cons 624 (by decide) (tbv 622) (tbv 623) (tbv 713) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (incrWorm_congr (to900v 711) (to900v 713) (to900 (termBelow_consT (tbv 622) (tbv 623))) (to900v 713)
          (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      refine exE 624 (hFr3 624 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) hExC' ?_
      let Δ4 := Form.and (.eq (.var 713) (consT (.succ (.var 622)) (.var 624))) (IncrWorm (.var 623) (.var 624)) :: Δ3
      have hFr4 : ∀ z, 625 ≤ z → z ≤ 627 → FreshInCtx z Δ4 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr3 z (by omega) (by omega))
      refine isWord_cases 625 626 (by decide) (by decide) (by decide) (tbv 623) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr4 625 (by omega) (by omega)) (hFr4 626 (by omega) (by omega)) (hGNF 625 (by omega) (by omega)) (hGNF 626 (by omega) (by omega))
        (andER (weakHead assumeHead)) ?_ ?_
      · haveP h624 := incrWorm_elim_nil (tbv 624)
          (incrWorm_congr (to900v 623) (to900v 624) (to900 tb0) (to900v 624) assumeHead (eqRefl _) (andER (weakHead assumeHead)))
        haveP hDe := domByStream_elim_cons_single (tbv 710) (tbv 622) (tbv 702) (tbv 703)
          (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900v 710) (to900 (termBelow_consT (tbv 622) tb0)) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (eqRefl _) (eqTrans (andEL (weakHead (weakHead assumeHead))) (cons_congr (eqRefl _) assumeHead)) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        refine orE hDe
          (domByStream_congr (to900v 712) (to900 (termBelow_consT (termBelow_succ (tbv 622)) (tbv 624)))
            (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 621))) (to900v 712) (to900v 713) (to900v 820)
            (eqRefl _) (eqSymm (andEL (weakHead (weakHead assumeHead))))
            (eqTrans (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (domByStream_lt (tbv 712) (termBelow_succ (tbv 622)) (tbv 624) (termBelow_succ (tbv 702)) (tbv 621) (succLtSucc assumeHead))) ?_
        haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (tbv 710) (tbv 712) (tbv 712)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
        haveP hAll := impE (impE (impE (impE (impE hIH
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (andER assumeHead))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        haveP hAllI := allE_below (lo := 800) (hi := 906) 820 (.var 621) _ (allBoundIn_imp (incrWorm_boundIn _ _) (domByStream_boundIn _ _ _)) (tbv 621) hAll
        simp only [Form.subst, incrWorm_subst _ _ 820 (Or.inl (by decide)), domByStream_subst _ _ _ 820 (Or.inl (by decide)),
          Term.subst, ↓reduceIte, show (703 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide] at hAllI
        haveP hSub := impE hAllI (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        exact domByStream_congr (to900v 712) (to900 (termBelow_consT (termBelow_succ (tbv 622)) tb0))
          (to900 (termBelow_consT (termBelow_succ (tbv 622)) (tbv 621))) (to900v 712) (to900v 713) (to900v 820) (eqRefl _)
          (eqTrans (cons_congr (eqRefl _) (eqSymm (weakHead h624))) (eqSymm (andEL (weakHead (weakHead assumeHead)))))
          (eqTrans (cons_congr (congrSucc (eqSymm (andEL assumeHead))) (eqRefl _))
            (eqTrans (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (domByStream_eq_single (tbv 712) (termBelow_succ (tbv 622)) (tbv 621) hSub)
      · haveP hEx627 := incrWorm_elim_cons 627 (by decide) (tbv 625) (tbv 626) (tbv 624) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (incrWorm_congr (to900v 623) (to900v 624) (to900 (termBelow_consT (tbv 625) (tbv 626))) (to900v 624)
            (andEL assumeHead) (eqRefl _) (andER (weakHead assumeHead)))
        refine exE 627 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (isWord_not_free (by simp [Term.vars]))) (hFr4 627 (by omega) (by omega))) (hGNF 627 (by omega) (by omega)) hEx627 ?_
        haveP hDe := domByStream_elim_cons_cons (tbv 710) (tbv 622) (tbv 625) (tbv 626) (tbv 702) (tbv 703)
          (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900v 710) (to900 (termBelow_consT (tbv 622) (termBelow_consT (tbv 625) (tbv 626)))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (eqRefl _) (eqTrans (andEL (weakHead (weakHead (weakHead assumeHead)))) (cons_congr (eqRefl _) (andEL (weakHead assumeHead)))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        refine orE hDe
          (domByStream_congr (to900v 712) (to900 (termBelow_consT (termBelow_succ (tbv 622)) (tbv 624)))
            (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 621))) (to900v 712) (to900v 713) (to900v 820)
            (eqRefl _) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead)))))
            (eqTrans (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
            (domByStream_lt (tbv 712) (termBelow_succ (tbv 622)) (tbv 624) (termBelow_succ (tbv 702)) (tbv 621) (succLtSucc assumeHead))) ?_
        haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (termBelow_consT (tbv 625) (tbv 626)) (tbv 712) (termBelow_consT (termBelow_succ (tbv 625)) (tbv 627))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
        haveP hAll := impE (impE (impE (impE (impE hIH
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
          (isWord_cons (tbv 625) (tbv 626) (andER (weakHead (weakHead assumeHead)))))
          (andER assumeHead))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (incrWorm_cons (tbv 625) (tbv 626) (tbv 627) (andER (weakHead assumeHead)))
        haveP hAllI := allE_below (lo := 800) (hi := 906) 820 (.var 621) _ (allBoundIn_imp (incrWorm_boundIn _ _) (domByStream_boundIn _ _ _)) (tbv 621) hAll
        simp only [Form.subst, incrWorm_subst _ _ 820 (Or.inl (by decide)), domByStream_subst _ _ _ 820 (Or.inl (by decide)),
          consT_subst, Term.subst, ↓reduceIte, show (703 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide,
          show (625 : Nat) ≠ 820 by decide, show (627 : Nat) ≠ 820 by decide] at hAllI
        haveP hSub := impE hAllI (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        exact domByStream_congr (to900v 712) (to900 (termBelow_consT (termBelow_succ (tbv 622)) (termBelow_consT (termBelow_succ (tbv 625)) (tbv 627))))
          (to900 (termBelow_consT (termBelow_succ (tbv 622)) (tbv 621))) (to900v 712) (to900v 713) (to900v 820) (eqRefl _)
          (eqTrans (cons_congr (eqRefl _) (eqSymm (andEL (weakHead assumeHead)))) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (eqTrans (cons_congr (congrSucc (eqSymm (andEL assumeHead))) (eqRefl _))
            (eqTrans (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (domByStream_eq_cons (tbv 712) (termBelow_succ (tbv 622)) (termBelow_succ (tbv 625)) (tbv 627) (tbv 621) hSub))
    hr hB hc hB' hc' hWr
  have hAll := impE (impE (impE (impE (impE hR hWB) hWc) hD) hIB) hIc
  have hAllI := allE_below (lo := 800) (hi := 906) 820 r' _ (allBoundIn_imp (incrWorm_boundIn _ _) (domByStream_boundIn _ _ _)) hr' hAll
  simp only [Form.subst, incrWorm_subst _ _ 820 (Or.inl (by decide)), domByStream_subst _ _ _ 820 (Or.inl (by decide)),
    Term.subst, ↓reduceIte, term_subst_of_not_free r 820 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free B0' 820 _ (termBelow_not_mem hB' (by omega)), term_subst_of_not_free cur' 820 _ (termBelow_not_mem hc' (by omega))] at hAllI
  exact impE hAllI hIr

/-- Every output of `TruncStreamCycle` is a `consT` (nonempty). -/
theorem tsc_ne_nil_ex {Γ : List Form} {B0 cur j out : Term}
    (hB : TermBelow 800 B0) (hc : TermBelow 800 cur) (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (hWc : Prov Γ (IsWord cur)) (hT : Prov Γ (TruncStreamCycle B0 cur j out)) :
    Prov Γ (.ex 820 (.ex 821 (.eq out (consT (.var 820) (.var 821))))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (IsWord (.var 710)) (.imp (TruncStreamCycle (.var 700) (.var 710) (.var 711) (.var 712))
        (.ex 820 (.ex 821 (.eq (.var 712) (consT (.var 820) (.var 821))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI ?_)))))
    let Δ0 := [TruncStreamCycle (.var 700) (.var 710) (.var 711) (.var 712), IsWord (.var 710)]
    have hFr0 : ∀ z, 620 ≤ z → z ≤ 625 → FreshInCtx z Δ0 := fun z _ _ =>
      freshInCtx_cons (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, 620 ≤ z → z ≤ 625 → z ∉ (Form.ex 820 (.ex 821 (.eq (.var 712) (consT (.var 820) (.var 821))))).freeVars := fun z _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
    refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 620 (by omega) (by omega)) (hFr0 621 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
      (weakHead assumeHead)
      (botE (tsc_elim_nil (tbv 700) (tbv 711) (tbv 712)
        (tsc_congr (to900v 700) (to900v 710) (to900v 711) (to900v 712) (to900v 700) (to900 tb0) (to900v 711) (to900v 712)
          (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)))) ?_
    haveP hTc := tsc_elim_cons 622 623 (by decide) (by decide) (by decide) (tbv 700) (tbv 620) (tbv 621) (tbv 711) (tbv 712)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (tsc_congr (to900v 700) (to900v 710) (to900v 711) (to900v 712) (to900v 700) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 711) (to900v 712)
        (eqRefl _) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
    let Δ1 := Form.and (.eq (.var 710) (consT (.var 620) (.var 621))) (IsWord (.var 621)) :: Δ0
    have hFr1 : ∀ z, 622 ≤ z → z ≤ 623 → FreshInCtx z Δ1 := fun z _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (isWord_not_free (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
    refine orE hTc ?_ (orE assumeHead ?_ ?_)
    · refine exI_below 820 (.var 711) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) (tbv 711) ?_
      simp only [Form.ex, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte, consT_subst, Term.subst, show (712 : Nat) ≠ 820 by decide]
      refine exI_below 821 .zero _ (allBoundIn_eq _ _ _ _) tb0 ?_
      simp only [Form.subst, ↓reduceIte, consT_subst, Term.subst, show (712 : Nat) ≠ 821 by decide, show (711 : Nat) ≠ 821 by decide]
      exact andER assumeHead
    · refine exE2 622 623
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 622 _))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 622 _))
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_ex_self 622 _))) (hFr1 622 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))) (hFr1 623 (by omega) (by omega))))
        (hGNF 622 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) (andER assumeHead) ?_
      refine exI_below 820 (.var 620) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) (tbv 620) ?_
      simp only [Form.ex, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte, consT_subst, Term.subst, show (712 : Nat) ≠ 820 by decide]
      refine exI_below 821 (.var 623) _ (allBoundIn_eq _ _ _ _) (tbv 623) ?_
      simp only [Form.subst, ↓reduceIte, consT_subst, Term.subst, show (712 : Nat) ≠ 821 by decide, show (620 : Nat) ≠ 821 by decide]
      exact andER (andEL assumeHead)
    · refine exE2 622 623
        (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_ex_self 622 _))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 622 _))
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_ex_self 622 _))) (hFr1 622 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))) (hFr1 623 (by omega) (by omega))))
        (hGNF 622 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) (andER assumeHead) ?_
      refine exI_below 820 (.var 620) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) (tbv 620) ?_
      simp only [Form.ex, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte, consT_subst, Term.subst, show (712 : Nat) ≠ 820 by decide]
      refine exI_below 821 (.var 623) _ (allBoundIn_eq _ _ _ _) (tbv 623) ?_
      simp only [Form.subst, ↓reduceIte, consT_subst, Term.subst, show (712 : Nat) ≠ 821 by decide, show (620 : Nat) ≠ 821 by decide]
      exact andER (andEL assumeHead)
  exact impE (impE (inst_closed_fn4 (Γ := Γ) (fun b' c' j' o' =>
      .imp (IsWord c') (.imp (TruncStreamCycle b' c' j' o') (.ex 820 (.ex 821 (.eq o' (consT (.var 820) (.var 821)))))))
    (fun _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (tsc_boundIn _ _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)))))
    (fun _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
      have hne0 : (820 : Nat) ≠ v := by omega
      have hne1 : (821 : Nat) ≠ v := by omega
      simp only [Form.ex, Form.subst, hne0, hne1, ↓reduceIte, isWord_subst _ v hv9, tsc_subst _ _ _ _ v hv9, consT_subst, Term.subst])
    hB hc hj ho hCl) hWc) hT

/-- Core bridge lemma: if `DomByStream B0 cur r`, `TruncStreamCycle B0 cur j tsc`, and `wormSize r ≤ j`,
    then `WormLtLex r tsc` (hence `WormLeLex r tsc`). -/
theorem domByStream_lt_tsc {Γ : List Form} {r B0 cur j tsc s sz : Term}
    (hr : TermBelow 800 r) (hB : TermBelow 800 B0) (hc : TermBelow 800 cur) (hj : TermBelow 800 j)
    (htsc : TermBelow 800 tsc) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz)
    (hWr : Prov Γ (IsWord r)) (hWB : Prov Γ (IsWord B0)) (hWc : Prov Γ (IsWord cur))
    (hD : Prov Γ (DomByStream B0 cur r)) (hT : Prov Γ (TruncStreamCycle B0 cur j tsc))
    (hSS : Prov Γ (SumSize r s sz)) (hLe : Prov Γ (.le sz j)) :
    Prov Γ (WormLtLex r tsc) := by
  let F (r_ b_ c_ j_ t_ : Term) : Form :=
    .imp (IsWord b_) (.imp (IsWord c_) (.imp (DomByStream b_ c_ r_) (.imp (TruncStreamCycle b_ c_ j_ t_)
      (.all 820 (.all 821 (.imp (SumSize r_ (.var 820) (.var 821)) (.imp (.le (.var 821) j_) (WormLtLex r_ t_))))))))
  have hFB : ∀ a b c d e, AllBoundIn 800 906 (F a b c d e) := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (domByStream_boundIn _ _ _)
      (allBoundIn_imp (tsc_boundIn _ _ _ _) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (wormLtLex_boundIn _ _))))))))
  have hFFV : ∀ a b c d e z, z ∈ (F a b c d e).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars :=
    fun _ _ _ _ _ z hz => by
      simp only [F, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | h4 | ⟨⟨h5 | (h6 | h6) | h7, h821⟩, h820⟩
      · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
      · exact Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h2)))
      · rcases domByStream_freeVars _ _ _ z h3 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h
      · rcases tsc_freeVars _ _ _ _ z h4 with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases sumSize_freeVars _ _ _ z h5 with h | h | h
        · exact Or.inl h
        · simp [Term.vars] at h; exact absurd h h820
        · simp [Term.vars] at h; exact absurd h h821
      · simp [Term.vars] at h6; exact absurd h6 h821
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [Term.vars] using h6))))
      · rcases wormLtLex_freeVars _ _ z h7 with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hFSub : ∀ a b c d e v, (v < 800 ∨ 906 ≤ v) → ∀ u,
      (F a b c d e).subst v u = F (a.subst v u) (b.subst v u) (c.subst v u) (d.subst v u) (e.subst v u) := fun _ _ _ _ _ v hv _ => by
    have hv9 : v < 900 ∨ 906 ≤ v := (by omega)
    have hne0 : (820 : Nat) ≠ v := by omega
    have hne1 : (821 : Nat) ≠ v := by omega
    simp only [F, Form.le, Form.subst, hne0, hne1, ↓reduceIte,
      isWord_subst _ v hv9, domByStream_subst _ _ _ v hv9, tsc_subst _ _ _ _ v hv9, sumSize_subst _ _ _ v hv9, wormLtLex_subst _ _ v hv9, Term.subst]
  have hR := word_ind_fn4 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI (impI ?_)))
      have hFr : ∀ z, 820 ≤ z → z ≤ 821 → FreshInCtx z [TruncStreamCycle (.var 710) (.var 711) (.var 712) (.var 713),
          DomByStream (.var 710) (.var 711) .zero, IsWord (.var 711), IsWord (.var 710)] := fun z _ _ =>
        freshInCtx_cons (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      refine allI 820 (hFr 820 (by omega) (by omega)) (allI 821 (hFr 821 (by omega) (by omega)) (impI (impI ?_)))
      refine weakHead (weakHead ?_)
      refine exE2_as 820 821 620 621 (tsc_ne_nil_ex (tbv 710) (tbv 711) (tbv 712) (tbv 713) (weakHead (weakHead assumeHead)) assumeHead)
        ⟨by omega, by omega⟩ (by decide) (allBoundIn_eq _ _ _ _) (by decide) (by decide) (by decide)
        (hFr 820 (by omega) (by omega)) (hFr 821 (by omega) (by omega))
        (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (freshInCtx_cons (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
        (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP hEq : Form.eq (.var 713) (consT (.var 620) (.var 621)) := by
        simpa only [Form.subst, consT_subst, Term.subst, ↓reduceIte, show (713 : Nat) ≠ 820 by decide,
          show (713 : Nat) ≠ 821 by decide, show (821 : Nat) ≠ 820 by decide, show (620 : Nat) ≠ 821 by decide] using assumeHead
      exact wormLtLex_congr (to900 tb0) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900 tb0) (to900v 713)
        (eqRefl _) (eqSymm hEq) (wormLtLex_nil_cons (tbv 620) (tbv 621)))
    (by
      refine impI (impI (impI (impI ?_)))
      let Δ0 := [TruncStreamCycle (.var 710) (.var 711) (.var 712) (.var 713),
        DomByStream (.var 710) (.var 711) (consT (.var 702) (.var 703)), IsWord (.var 711), IsWord (.var 710),
        .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)]
      have hFr0 : ∀ z, (620 ≤ z ∧ z ≤ 629) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z Δ0 := fun z _ =>
        freshInCtx_cons (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm; rcases hFFV _ _ _ _ _ z hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
                  (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
      refine allI 820 (hFr0 820 (Or.inr (by omega))) (allI 821 (hFr0 821 (Or.inr (by omega))) (impI (impI ?_)))
      let Δa := Form.le (.var 821) (.var 712) :: SumSize (consT (.var 702) (.var 703)) (.var 820) (.var 821) :: Δ0
      have hFra : ∀ z, 620 ≤ z → z ≤ 629 → FreshInCtx z Δa := fun z _ _ =>
        freshInCtx_cons (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega)
          (freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFr0 z (Or.inl (by omega))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 629 → z ∉ (WormLtLex (consT (.var 702) (.var 703)) (.var 713)).freeVars := fun z _ _ =>
        wormLtLex_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)
      -- Alias 820->620, 821->621 so we can call sumSize_elim_cons!
      refine exE 620 (hFra 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_alias_intro 620 (.var 820) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var 820) :: Δa
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 629 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFra z (by omega) (by omega))
      refine exE 621 (hFr1 621 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (ex_alias_intro 621 (.var 821) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var 821) :: Δ1
      have hFr2 : ∀ z, 622 ≤ z → z ≤ 629 → FreshInCtx z Δ2 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr1 z (by omega) (by omega))
      haveP hSSc := sumSize_elim_cons 622 623 (by decide) (by decide) (by decide) (tbv 702) (tbv 703) (tbv 620) (tbv 621)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (sumSize_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 820) (to900v 821)
          (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 620) (to900v 621)
          (eqRefl _) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (weakHead (weakHead (weakHead assumeHead))))
      refine exE2 622 623 (hFr2 622 (by omega) (by omega)) (hFr2 623 (by omega) (by omega))
        (hGNF 622 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) hSSc ?_
      let Δ3 := Form.and (.and (.eq (.var 620) (.add (.var 702) (.var 622))) (.eq (.var 621) (.add (.succ (.var 702)) (.var 623))))
        (SumSize (.var 703) (.var 622) (.var 623)) :: Δ2
      have hFr3 : ∀ z, 624 ≤ z → z ≤ 629 → FreshInCtx z Δ3 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega))
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega)))
          (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr2 z (by omega) (by omega))
      -- (702+1) + 623 = 621 = 821 ≤ 712, so 702 < 712!
      haveP hSumLe : Form.le (.add (.succ (.var 702)) (.var 623)) (.var 712) :=
        leRwL (.var 712) (eqTrans (eqSymm (weakHead assumeHead)) (andER (andEL assumeHead))) (weakHead (weakHead (weakHead assumeHead)))
      haveP hXltJ : Form.lt (.var 702) (.var 712) :=
        ltOfSuccLe (leTransCtx (leftLeAdd (.succ (.var 702)) (.var 623)) hSumLe)
      -- Split cur = 711 via isWord_cases 624 625
      refine isWord_cases 624 625 (by decide) (by decide) (by decide) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr3 624 (by omega) (by omega)) (hFr3 625 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) (hGNF 625 (by omega) (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (botE (domByStream_elim_nil_cur (tbv 710) (tbv 702) (tbv 703)
          (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 702) (tbv 703))) (eqRefl _) assumeHead (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) ?_
      let Δ4 := Form.and (.eq (.var 711) (consT (.var 624) (.var 625))) (IsWord (.var 625)) :: Δ3
      have hFr4 : ∀ z, 626 ≤ z → z ≤ 629 → FreshInCtx z Δ4 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega))) (hFr3 z (by omega) (by omega))
      -- Compare j = 712 with a = 624!
      refine leOrGt (.var 712) (.var 624) ?_ ?_
      · -- j ≤ a: tsc = [j], and x < j -> WormLtLex (x :: r') [j]!
        haveP hTscEq := tsc_elim_le (tbv 710) (tbv 624) (tbv 625) (tbv 712) (tbv 713) assumeHead
          (tsc_congr (to900v 710) (to900v 711) (to900v 712) (to900v 713)
            (to900v 710) (to900 (termBelow_consT (tbv 624) (tbv 625))) (to900v 712) (to900v 713)
            (eqRefl _) (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        exact wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 712) tb0))
          (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 713) (eqRefl _) (eqSymm hTscEq)
          (wormLtLex_cons_lt (tbv 702) (tbv 703) (tbv 712) tb0 (weakHead (weakHead hXltJ)))
      · -- a < j: split cur' = 625 via isWord_cases 626 627
        let Δ5 := Form.lt (.var 624) (.var 712) :: Δ4
        have hFr5 : ∀ z, 626 ≤ z → z ≤ 629 → FreshInCtx z Δ5 := fun z _ _ =>
          freshInCtx_cons (by intro hm; rcases List.mem_append.mp hm with h | h <;> simp [Term.vars] at h <;> omega) (hFr4 z (by omega) (by omega))
        refine isWord_cases 626 627 (by decide) (by decide) (by decide) (tbv 625) (by simp [Term.vars]) (by simp [Term.vars])
          (hFr5 626 (by omega) (by omega)) (hFr5 627 (by omega) (by omega)) (hGNF 626 (by omega) (by omega)) (hGNF 627 (by omega) (by omega))
          (andER (weakHead assumeHead)) ?_ ?_
        · -- cur' = 0
          haveP hTscGt := tsc_elim_gt_single 628 629 (by decide) (by decide) (by decide) (tbv 710) (tbv 624) (tbv 712) (tbv 713)
            ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
            ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
            (weakHead assumeHead)
            (tsc_congr (to900v 710) (to900v 711) (to900v 712) (to900v 713)
              (to900v 710) (to900 (termBelow_consT (tbv 624) tb0)) (to900v 712) (to900v 713)
              (eqRefl _) (eqTrans (andEL (weakHead (weakHead assumeHead))) (cons_congr (eqRefl _) assumeHead)) (eqRefl _) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          refine exE2 628 629
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr5 628 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr5 629 (by omega) (by omega)))
            (hGNF 628 (by omega) (by omega)) (hGNF 629 (by omega) (by omega)) hTscGt ?_
          haveP hDe := domByStream_elim_cons_single (tbv 710) (tbv 624) (tbv 702) (tbv 703)
            (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
              (to900v 710) (to900 (termBelow_consT (tbv 624) tb0)) (to900 (termBelow_consT (tbv 702) (tbv 703)))
              (eqRefl _) (eqTrans (andEL (weakHead (weakHead (weakHead assumeHead)))) (cons_congr (eqRefl _) (weakHead assumeHead))) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
          refine orE hDe
            (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 624) (tbv 629)))
              (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 713) (eqRefl _) (eqSymm (andER (andEL (weakHead assumeHead))))
              (wormLtLex_cons_lt (tbv 702) (tbv 703) (tbv 624) (tbv 629) assumeHead)) ?_
          haveP hSzLe : Form.le (.var 623) (.var 628) :=
            leOfAddLeAddL (c := .succ (.var 624))
              (leRwR (.add (.succ (.var 624)) (.var 623)) (andEL (andEL (weakHead assumeHead)))
                (leRwL (.var 712) (congrAdd (congrSucc (andEL assumeHead)) (eqRefl _))
                  (weakHead (weakHead (weakHead (weakHead (weakHead hSumLe)))))))
          haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
            (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
            (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
            (tbv 710) (tbv 710) (tbv 628) (tbv 629)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
          haveP hAll := impE (impE (impE (impE hIH
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
            (andER assumeHead)) (andER (weakHead assumeHead))
          haveP hI1 := allE_below (lo := 800) (hi := 906) 820 (.var 622) _
            (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (wormLtLex_boundIn _ _)))) (tbv 622) hAll
          simp only [Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte, sumSize_subst _ _ _ 820 (Or.inl (by decide)),
            wormLtLex_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 820 by decide, show (628 : Nat) ≠ 820 by decide, show (629 : Nat) ≠ 820 by decide] at hI1
          haveP hI2 := allE_below (lo := 800) (hi := 906) 821 (.var 623) _
            (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (wormLtLex_boundIn _ _))) (tbv 623) hI1
          simp only [Form.le, Form.subst, ↓reduceIte, sumSize_subst _ _ _ 821 (Or.inl (by decide)), wormLtLex_subst _ _ 821 (Or.inl (by decide)),
            Term.subst, show (703 : Nat) ≠ 821 by decide, show (622 : Nat) ≠ 821 by decide, show (628 : Nat) ≠ 821 by decide, show (629 : Nat) ≠ 821 by decide] at hI2
          haveP hSub := impE (impE hI2 (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hSzLe
          exact wormLtLex_congr (to900 (termBelow_consT (tbv 624) (tbv 703))) (to900 (termBelow_consT (tbv 624) (tbv 629)))
            (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 713)
            (cons_congr (eqSymm (andEL assumeHead)) (eqRefl _)) (eqSymm (andER (andEL (weakHead assumeHead))))
            (wormLtLex_cons_eq (tbv 624) (tbv 703) (tbv 629) hSub)
        · -- cur' = 626 :: 627
          haveP hTscGt := tsc_elim_gt_cons 628 629 (by decide) (by decide) (by decide) (tbv 710) (tbv 624) (tbv 626) (tbv 627) (tbv 712) (tbv 713)
            ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
            ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
            (weakHead assumeHead)
            (tsc_congr (to900v 710) (to900v 711) (to900v 712) (to900v 713)
              (to900v 710) (to900 (termBelow_consT (tbv 624) (termBelow_consT (tbv 626) (tbv 627)))) (to900v 712) (to900v 713)
              (eqRefl _) (eqTrans (andEL (weakHead (weakHead assumeHead))) (cons_congr (eqRefl _) (andEL assumeHead))) (eqRefl _) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          refine exE2 628 629
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (isWord_not_free (by simp [Term.vars]))) (hFr5 628 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (isWord_not_free (by simp [Term.vars]))) (hFr5 629 (by omega) (by omega)))
            (hGNF 628 (by omega) (by omega)) (hGNF 629 (by omega) (by omega)) hTscGt ?_
          haveP hDe := domByStream_elim_cons_cons (tbv 710) (tbv 624) (tbv 626) (tbv 627) (tbv 702) (tbv 703)
            (domByStream_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 703)))
              (to900v 710) (to900 (termBelow_consT (tbv 624) (termBelow_consT (tbv 626) (tbv 627)))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
              (eqRefl _) (eqTrans (andEL (weakHead (weakHead (weakHead assumeHead)))) (cons_congr (eqRefl _) (andEL (weakHead assumeHead)))) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
          refine orE hDe
            (wormLtLex_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 (termBelow_consT (tbv 624) (tbv 629)))
              (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 713) (eqRefl _) (eqSymm (andER (andEL (weakHead assumeHead))))
              (wormLtLex_cons_lt (tbv 702) (tbv 703) (tbv 624) (tbv 629) assumeHead)) ?_
          haveP hSzLe : Form.le (.var 623) (.var 628) :=
            leOfAddLeAddL (c := .succ (.var 624))
              (leRwR (.add (.succ (.var 624)) (.var 623)) (andEL (andEL (weakHead assumeHead)))
                (leRwL (.var 712) (congrAdd (congrSucc (andEL assumeHead)) (eqRefl _))
                  (weakHead (weakHead (weakHead (weakHead (weakHead hSumLe)))))))
          haveP hIH := inst_all_fn4 (F (.var 703)) (fun _ _ _ _ => hFB _ _ _ _ _)
            (fun z hz => by rcases hFFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
            (fun _ _ _ _ v hv _ => by simp only [hFSub _ _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
            (tbv 710) (termBelow_consT (tbv 626) (tbv 627)) (tbv 628) (tbv 629)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
          haveP hAll := impE (impE (impE (impE hIH
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
            (isWord_cons (tbv 626) (tbv 627) (andER (weakHead (weakHead assumeHead)))))
            (andER assumeHead)) (andER (weakHead assumeHead))
          haveP hI1 := allE_below (lo := 800) (hi := 906) 820 (.var 622) _
            (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (wormLtLex_boundIn _ _)))) (tbv 622) hAll
          simp only [Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte, sumSize_subst _ _ _ 820 (Or.inl (by decide)),
            wormLtLex_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 820 by decide, show (628 : Nat) ≠ 820 by decide, show (629 : Nat) ≠ 820 by decide] at hI1
          haveP hI2 := allE_below (lo := 800) (hi := 906) 821 (.var 623) _
            (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (wormLtLex_boundIn _ _))) (tbv 623) hI1
          simp only [Form.le, Form.subst, ↓reduceIte, sumSize_subst _ _ _ 821 (Or.inl (by decide)), wormLtLex_subst _ _ 821 (Or.inl (by decide)),
            Term.subst, show (703 : Nat) ≠ 821 by decide, show (622 : Nat) ≠ 821 by decide, show (628 : Nat) ≠ 821 by decide, show (629 : Nat) ≠ 821 by decide] at hI2
          haveP hSub := impE (impE hI2 (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hSzLe
          exact wormLtLex_congr (to900 (termBelow_consT (tbv 624) (tbv 703))) (to900 (termBelow_consT (tbv 624) (tbv 629)))
            (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 713)
            (cons_congr (eqSymm (andEL assumeHead)) (eqRefl _)) (eqSymm (andER (andEL (weakHead assumeHead))))
            (wormLtLex_cons_eq (tbv 624) (tbv 703) (tbv 629) hSub))
    hr hB hc hj htsc hWr
  have hAll := impE (impE (impE (impE hR hWB) hWc) hD) hT
  have hI1 := allE_below (lo := 800) (hi := 906) 820 s _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (wormLtLex_boundIn _ _)))) hs hAll
  simp only [Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte, sumSize_subst _ _ _ 820 (Or.inl (by decide)),
    wormLtLex_subst _ _ 820 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free r 820 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free j 820 _ (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free tsc 820 _ (termBelow_not_mem htsc (by omega))] at hI1
  have hI2 := allE_below (lo := 800) (hi := 906) 821 sz _
    (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (wormLtLex_boundIn _ _))) hsz hI1
  simp only [Form.le, Form.subst, ↓reduceIte, sumSize_subst _ _ _ 821 (Or.inl (by decide)), wormLtLex_subst _ _ 821 (Or.inl (by decide)),
    Term.subst, term_subst_of_not_free r 821 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free s 821 _ (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free j 821 _ (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free tsc 821 _ (termBelow_not_mem htsc (by omega))] at hI2
  exact impE (impE hI2 hSS) hLe

/-! ## 5. Canonical Worm `RawCanonWorm`, Monotonicity, `LexNF`, and Greedy Step -/

/-- Horn body for `RawCanonWorm α M` on `pairT α M`:
    - `zeroO ↦ 0`
    - `consO zeroO t ↦ 0 :: rawCanonWorm t`
    - `consO e zeroO ↦ incrWorm (rawCanonWorm e)` (`e ≠ zeroO`)
    - `consO e t ↦ incrWorm (rawCanonWorm e) ++ (0 :: rawCanonWorm t)` (`e ≠ t ≠ zeroO`). -/
def rawCanonWormBody : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT zeroO .zero)))
  (.or (.ex 800 (.ex 801
         (.and (.pure (.eq (.var hornV) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))))
               (.req (pairT (.var 800) (.var 801))))))
  (.or (.ex 800 (.ex 801 (.ex 802
         (.and (.pure (.eq (.var hornV) (pairT (consO (.var 800) zeroO) (.var 802))))
         (.and (.pure (.neg (.eq (.var 800) zeroO)))
         (.and (.req (pairT (.var 800) (.var 801)))
               (.pure (IncrWorm (.var 801) (.var 802)))))))))
       (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805
         (.and (.pure (.eq (.var hornV) (pairT (consO (.var 800) (.var 801)) (.var 805))))
         (.and (.pure (.neg (.eq (.var 800) zeroO)))
         (.and (.pure (.neg (.eq (.var 801) zeroO)))
         (.and (.req (pairT (.var 800) (.var 802)))
         (.and (.pure (IncrWorm (.var 802) (.var 803)))
         (.and (.req (pairT (.var 801) (.var 804)))
               (.pure (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))))))))))))

theorem rawCanonWormBody_valid : rawCanonWormBody.Valid [] := by
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (valid_term_pair vars_in_bound_zero vars_in_bound_zero)
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (valid_term_pair (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_var (by decide)))
        (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_var (by decide))))
  · exact valid_req (valid_term_pair (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (valid_term_pair (vars_in_bound_consT (vars_in_bound_var (by decide)) vars_in_bound_zero) (vars_in_bound_var (by decide)))
  · exact valid_pure_neg (Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (by decide)) vars_in_bound_zero)
  · exact valid_req (valid_term_pair (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact PAKit.CNF.valid_pure_horn incrWormBody_valid (valid_term_pair (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (valid_term_pair (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide)))
  · exact valid_pure_neg (Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (by decide)) vars_in_bound_zero)
  · exact valid_pure_neg (Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (by decide)) vars_in_bound_zero)
  · exact valid_req (valid_term_pair (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact PAKit.CNF.valid_pure_horn incrWormBody_valid (valid_term_pair (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact valid_req (valid_term_pair (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact PAKit.CNF.valid_pure_horn appBody_valid
      (vars_in_bound_tup3 (vars_in_bound_var (by decide)) (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide)))

def RawCanonWorm (a M : Term) : Form := hornDerivable rawCanonWormBody (pairT a M)

theorem rawCanonWorm_boundIn (a M : Term) : AllBoundIn 800 906 (RawCanonWorm a M) :=
  hornDerivable_boundIn rawCanonWormBody_valid _

theorem rawCanonWorm_freeVars (a M : Term) (z : Nat) (h : z ∈ (RawCanonWorm a M).freeVars) :
    z ∈ a.vars ∨ z ∈ M.vars :=
  (pairT_vars a M z).mp (hornDerivable_freeVars rawCanonWormBody_valid _ z h)

theorem rawCanonWorm_not_free {a M : Term} {z : Nat} (ha : z ∉ a.vars) (hM : z ∉ M.vars) :
    z ∉ (RawCanonWorm a M).freeVars := fun h => by
  rcases rawCanonWorm_freeVars a M z h with h1 | h1; exact ha h1; exact hM h1

theorem rawCanonWorm_subst (a M : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (RawCanonWorm a M).subst x s = RawCanonWorm (a.subst x s) (M.subst x s) := by
  unfold RawCanonWorm; rw [hornDerivable_subst rawCanonWormBody_valid _ hx s, PAKit.Code.pairT_subst]

theorem rawCanonWorm_eval_subst (t : Term) :
    (rawCanonWormBody.eval (hornDerivable rawCanonWormBody)).subst hornV t =
    .or (.eq t (pairT zeroO .zero))
    (.or (.ex 800 (.ex 801
           (.and (.eq t (pairT (consO zeroO (.var 800)) (consT .zero (.var 801))))
                 (RawCanonWorm (.var 800) (.var 801)))))
    (.or (.ex 800 (.ex 801 (.ex 802
           (.and (.eq t (pairT (consO (.var 800) zeroO) (.var 802)))
           (.and (.neg (.eq (.var 800) zeroO))
           (.and (RawCanonWorm (.var 800) (.var 801))
                 (IncrWorm (.var 801) (.var 802))))))))
         (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805
           (.and (.eq t (pairT (consO (.var 800) (.var 801)) (.var 805)))
           (.and (.neg (.eq (.var 800) zeroO))
           (.and (.neg (.eq (.var 801) zeroO))
           (.and (RawCanonWorm (.var 800) (.var 802))
           (.and (IncrWorm (.var 802) (.var 803))
           (.and (RawCanonWorm (.var 801) (.var 804))
                 (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))))))))))) := by
  simp only [rawCanonWormBody, HornBody.eval, Form.or, Form.ex, Form.and, Form.subst,
    show (800 : Nat) ≠ hornV by decide, show (801 : Nat) ≠ hornV by decide, show (802 : Nat) ≠ hornV by decide,
    show (803 : Nat) ≠ hornV by decide, show (804 : Nat) ≠ hornV by decide, show (805 : Nat) ≠ hornV by decide,
    ↓reduceIte, PAKit.Code.pairT_subst, consO_subst,
    incrWorm_subst _ _ hornV (Or.inl (by decide)),
    app_subst _ _ _ hornV (Or.inl (by decide)), Term.subst]
  rfl

theorem rawCanonWorm_congr {Γ : List Form} {a1 M1 a2 M2 : Term}
    (ha1 : TermOutside 900 906 a1) (hM1 : TermOutside 900 906 M1)
    (ha2 : TermOutside 900 906 a2) (hM2 : TermOutside 900 906 M2)
    (h1 : Prov Γ (.eq a1 a2)) (h2 : Prov Γ (.eq M1 M2))
    (h : Prov Γ (RawCanonWorm a1 M1)) : Prov Γ (RawCanonWorm a2 M2) :=
  hornDerivable_congr_any rawCanonWormBody_valid (WormOpsPA.termOutside_pairT ha1 hM1) (WormOpsPA.termOutside_pairT ha2 hM2) (pair_congr h1 h2) h

theorem rawCanonWorm_zero {Γ : List Form} : Prov Γ (RawCanonWorm zeroO .zero) := by
  refine horn_intro rawCanonWormBody_valid (termBelow_pairT tb0 tb0) ?_
  rw [rawCanonWorm_eval_subst]; exact orIL (eqRefl _)

theorem rawCanonWorm_cons0 {Γ : List Form} {t wt : Term}
    (ht : TermBelow 800 t) (hwt : TermBelow 800 wt)
    (h : Prov Γ (RawCanonWorm t wt)) : Prov Γ (RawCanonWorm (consO zeroO t) (consT .zero wt)) := by
  refine horn_intro rawCanonWormBody_valid (termBelow_pairT (termBelow_consT tb0 ht) (termBelow_consT tb0 hwt)) ?_
  rw [rawCanonWorm_eval_subst]; refine orIR (orIL ?_)
  refine exI_below 800 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _))) ht ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, ↓reduceIte, PAKit.Code.pairT_subst,
    consO_subst, rawCanonWorm_subst _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t 800 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free wt 800 _ (termBelow_not_mem hwt (by omega))]
  refine exI_below 801 wt _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) hwt ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst,
    rawCanonWorm_subst _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t 801 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free wt 801 _ (termBelow_not_mem hwt (by omega))]
  exact andI (eqRefl _) h

theorem rawCanonWorm_omegaPow_pos {Γ : List Form} {e we ue : Term}
    (he : TermBelow 800 e) (hwe : TermBelow 800 we) (hue : TermBelow 800 ue)
    (hne : Prov Γ (.neg (.eq e zeroO))) (hR : Prov Γ (RawCanonWorm e we)) (hI : Prov Γ (IncrWorm we ue)) :
    Prov Γ (RawCanonWorm (consO e zeroO) ue) := by
  refine horn_intro rawCanonWormBody_valid (termBelow_pairT (termBelow_consT he tb0) hue) ?_
  rw [rawCanonWorm_eval_subst]; refine orIR (orIR (orIL ?_))
  have hBi : ∀ t0 t1 t2, AllBoundIn 800 906
      (.and (.eq (pairT (consO e zeroO) ue) (pairT (consO t0 zeroO) t2))
      (.and (.neg (.eq t0 zeroO)) (.and (RawCanonWorm t0 t1) (IncrWorm t1 t2)))) := fun _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)))
  refine exI_below 800 e _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _))) he ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consO_subst, rawCanonWorm_subst _ _ 800 (Or.inl (by decide)), incrWorm_subst _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 800 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free ue 800 _ (termBelow_not_mem hue (by omega))]
  refine exI_below 801 we _ (allBoundIn_ex (by omega) (by omega) (hBi _ _ _)) hwe ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst,
    rawCanonWorm_subst _ _ 801 (Or.inl (by decide)), incrWorm_subst _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 801 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free ue 801 _ (termBelow_not_mem hue (by omega))]
  refine exI_below 802 ue _ (hBi _ _ _) hue ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst,
    rawCanonWorm_subst _ _ 802 (Or.inl (by decide)), incrWorm_subst _ _ 802 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 802 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free we 802 _ (termBelow_not_mem hwe (by omega)),
    term_subst_of_not_free ue 802 _ (termBelow_not_mem hue (by omega))]
  exact andI (eqRefl _) (andI hne (andI hR hI))

theorem rawCanonWorm_cons_pos_pos {Γ : List Form} {e t we ue wt M : Term}
    (he : TermBelow 800 e) (ht : TermBelow 800 t) (hwe : TermBelow 800 we) (hue : TermBelow 800 ue) (hwt : TermBelow 800 wt) (hM : TermBelow 800 M)
    (hneE : Prov Γ (.neg (.eq e zeroO))) (hneT : Prov Γ (.neg (.eq t zeroO)))
    (hRe : Prov Γ (RawCanonWorm e we)) (hI : Prov Γ (IncrWorm we ue)) (hRt : Prov Γ (RawCanonWorm t wt))
    (hAp : Prov Γ (App ue (consT .zero wt) M)) : Prov Γ (RawCanonWorm (consO e t) M) := by
  refine horn_intro rawCanonWormBody_valid (termBelow_pairT (termBelow_consT he ht) hM) ?_
  rw [rawCanonWorm_eval_subst]; refine orIR (orIR (orIR ?_))
  have hBi : ∀ t0 t1 t2 t3 t4 t5, AllBoundIn 800 906
      (.and (.eq (pairT (consO e t) M) (pairT (consO t0 t1) t5))
      (.and (.neg (.eq t0 zeroO)) (.and (.neg (.eq t1 zeroO))
      (.and (RawCanonWorm t0 t2) (.and (IncrWorm t2 t3) (.and (RawCanonWorm t1 t4) (App t3 (consT .zero t4) t5))))))) := fun _ _ _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (rawCanonWorm_boundIn _ _)
        (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))))
  refine exI_below 800 e _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _ _)))))) he ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide,
    show (803 : Nat) ≠ 800 by decide, show (804 : Nat) ≠ 800 by decide, show (805 : Nat) ≠ 800 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consO_subst, rawCanonWorm_subst _ _ 800 (Or.inl (by decide)),
    incrWorm_subst _ _ 800 (Or.inl (by decide)), app_subst _ _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 800 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 800 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free M 800 _ (termBelow_not_mem hM (by omega))]
  refine exI_below 801 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _ _))))) ht ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide,
    show (804 : Nat) ≠ 801 by decide, show (805 : Nat) ≠ 801 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consO_subst, rawCanonWorm_subst _ _ 801 (Or.inl (by decide)),
    incrWorm_subst _ _ 801 (Or.inl (by decide)), app_subst _ _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 801 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 801 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free M 801 _ (termBelow_not_mem hM (by omega))]
  refine exI_below 802 we _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _ _)))) hwe ?_
  simp only [Form.subst, show (803 : Nat) ≠ 802 by decide, show (804 : Nat) ≠ 802 by decide, show (805 : Nat) ≠ 802 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consO_subst, rawCanonWorm_subst _ _ 802 (Or.inl (by decide)),
    incrWorm_subst _ _ 802 (Or.inl (by decide)), app_subst _ _ _ 802 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 802 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 802 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free M 802 _ (termBelow_not_mem hM (by omega))]
  refine exI_below 803 ue _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _ _))) hue ?_
  simp only [Form.subst, show (804 : Nat) ≠ 803 by decide, show (805 : Nat) ≠ 803 by decide, ↓reduceIte,
    PAKit.Code.pairT_subst, consO_subst, rawCanonWorm_subst _ _ 803 (Or.inl (by decide)),
    incrWorm_subst _ _ 803 (Or.inl (by decide)), app_subst _ _ _ 803 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 803 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 803 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 803 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free M 803 _ (termBelow_not_mem hM (by omega))]
  refine exI_below 804 wt _ (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _ _ _)) hwt ?_
  simp only [Form.subst, show (805 : Nat) ≠ 804 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst,
    rawCanonWorm_subst _ _ 804 (Or.inl (by decide)), incrWorm_subst _ _ 804 (Or.inl (by decide)), app_subst _ _ _ 804 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 804 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 804 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 804 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free ue 804 _ (termBelow_not_mem hue (by omega)),
    term_subst_of_not_free M 804 _ (termBelow_not_mem hM (by omega))]
  refine exI_below 805 M _ (hBi _ _ _ _ _ _) hM ?_
  simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst,
    rawCanonWorm_subst _ _ 805 (Or.inl (by decide)), incrWorm_subst _ _ 805 (Or.inl (by decide)), app_subst _ _ _ 805 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free e 805 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 805 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 805 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free ue 805 _ (termBelow_not_mem hue (by omega)),
    term_subst_of_not_free wt 805 _ (termBelow_not_mem hwt (by omega)), term_subst_of_not_free M 805 _ (termBelow_not_mem hM (by omega))]
  exact andI (eqRefl _) (andI hneE (andI hneT (andI hRe (andI hI (andI hRt hAp)))))

private theorem exE6_800 {Γ : List Form} {p q : Form}
    (hfr : ∀ z, 800 ≤ z → z ≤ 805 → FreshInCtx z Γ)
    (hq : ∀ z, 800 ≤ z → z ≤ 805 → z ∉ q.freeVars)
    (hex : Prov Γ (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 p)))))))
    (hbody : Prov (p :: Γ) q) : Prov Γ q := by
  refine Stair28ToHardy.WormOpsPA.exE5 800 801 802 803 804
    (hfr 800 (by omega) (by omega)) (hfr 801 (by omega) (by omega)) (hfr 802 (by omega) (by omega))
    (hfr 803 (by omega) (by omega)) (hfr 804 (by omega) (by omega))
    (hq 800 (by omega) (by omega)) (hq 801 (by omega) (by omega)) (hq 802 (by omega) (by omega))
    (hq 803 (by omega) (by omega)) (hq 804 (by omega) (by omega)) hex ?_
  exact exE 805 (freshInCtx_cons (not_mem_freeVars_ex_self 805 _) (hfr 805 (by omega) (by omega))) (hq 805 (by omega) (by omega)) assumeHead
    (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

theorem exE3_820 {Γ : List Form} (v1 v2 v3 : Nat) {p q : Form}
    (hex : Prov Γ (.ex 820 (.ex 821 (.ex 822 p))))
    (hBp : AllBoundIn 800 906 p)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hy1Γ : FreshInCtx 820 Γ) (hy2Γ : FreshInCtx 821 Γ) (hy3Γ : FreshInCtx 822 Γ)
    (hy1q : 820 ∉ q.freeVars) (hy2q : 821 ∉ q.freeVars) (hy3q : 822 ∉ q.freeVars)
    (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ) (hv3Γ : FreshInCtx v3 Γ)
    (hv1q : v1 ∉ q.freeVars) (hv2q : v2 ∉ q.freeVars) (hv3q : v3 ∉ q.freeVars)
    (hv1p : v1 ∉ p.freeVars) (hv2p : v2 ∉ p.freeVars) (hv3p : v3 ∉ p.freeVars)
    (hbody : Prov (((p.subst 820 (.var v1)).subst 821 (.var v2)).subst 822 (.var v3) :: Γ) q) :
    Prov Γ q :=
  exE3_as 820 821 822 v1 v2 v3 hex ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    hBp hvlt ⟨hy1Γ, hy2Γ, hy3Γ⟩ ⟨hy1q, hy2q, hy3q⟩ ⟨hv1Γ, hv2Γ, hv3Γ⟩ ⟨hv1q, hv2q, hv3q⟩ ⟨hv1p, hv2p, hv3p⟩ hbody

/-- Helper: `800..805` are never free in the `ex`-quantified clauses of `rawCanonWormBody` (when `a, M` are `TermBelow 800`). -/
private theorem rcw_clauses_nf {a M : Term} (ha : TermBelow 800 a) (hM : TermBelow 800 M) :
    (∀ z, 800 ≤ z → z ≤ 805 → z ∉ (Form.ex 800 (.ex 801 (.and (.eq (pairT a M) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801))))).freeVars) ∧
    (∀ z, 800 ≤ z → z ≤ 805 → z ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT a M) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802)))))))).freeVars) ∧
    (∀ z, 800 ≤ z → z ≤ 805 → z ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT a M) (pairT (consO (.var 800) (.var 801)) (.var 805))) (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802)) (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))))))))).freeVars) := by
  refine ⟨fun z hlo hhi => ?_, fun z hlo hhi => ?_, fun z hlo hhi => ?_⟩
  · rcases (show z = 800 ∨ z = 801 ∨ (802 ≤ z ∧ z ≤ 805) by omega) with rfl | rfl | ⟨_, _⟩
    · exact not_mem_freeVars_ex_self 800 _
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_pairT_vars (termBelow_not_mem ha (by omega)) (termBelow_not_mem hM (by omega)))
          (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))))
        (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
  · rcases (show z = 800 ∨ z = 801 ∨ z = 802 ∨ (803 ≤ z ∧ z ≤ 805) by omega) with rfl | rfl | rfl | ⟨_, _⟩
    · exact not_mem_freeVars_ex_self 800 _
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_pairT_vars (termBelow_not_mem ha (by omega)) (termBelow_not_mem hM (by omega)))
          (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
  · rcases (show z = 800 ∨ z = 801 ∨ z = 802 ∨ z = 803 ∨ z = 804 ∨ z = 805 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_freeVars_ex_self 800 _
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _))))))
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 804 _))))))))
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 805 _))))))))))

theorem rawCanonWorm_elim_zero {Γ : List Form} {M : Term} (hM : TermBelow 800 M)
    (h : Prov Γ (RawCanonWorm zeroO M)) : Prov Γ (.eq M .zero) := by
  have hCl : Derives (.all 0 (.imp (RawCanonWorm zeroO (.var 0)) (.eq (.var 0) .zero))) := by
    refine allI 0 (freshInCtx_nil _) (impI ?_)
    haveP hE := horn_elim rawCanonWormBody_valid (termBelow_pairT tb0 (tbv 0)) assumeHead
    rw [rawCanonWorm_eval_subst] at hE
    obtain ⟨h1, h2, h3⟩ := rcw_clauses_nf tb0 (tbv 0)
    have hH : ∀ z, 800 ≤ z → z ≤ 805 → FreshInCtx z [RawCanonWorm zeroO (.var 0)] := fun z _ _ =>
      freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hG : ∀ z, 800 ≤ z → z ≤ 805 → z ∉ (Form.eq (.var 0) .zero).freeVars := fun z _ _ => by simp [Form.freeVars, Term.vars]; omega
    refine orE hE (andER (pair_inj assumeHead)) (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE2 800 801
        (freshInCtx_cons (h1 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega))))
        (freshInCtx_cons (h1 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega))))
        (hG 800 (by omega) (by omega)) (hG 801 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (consO_ne_zero zeroO (.var 800)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
    · refine exE3 800 801 802
        (freshInCtx_cons (h2 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega)))))
        (freshInCtx_cons (h2 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega)))))
        (freshInCtx_cons (h2 802 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 802 (by omega) (by omega)) (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega)))) (hH 802 (by omega) (by omega)))))
        (hG 800 (by omega) (by omega)) (hG 801 (by omega) (by omega)) (hG 802 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (consO_ne_zero (.var 800) zeroO) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
    · refine exE6_800
        (fun z hlo hhi => freshInCtx_cons (h3 z hlo hhi) (freshInCtx_cons (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))
          (freshInCtx_cons (not_mem_freeVars_or (h1 z hlo hhi) (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))) (hH z hlo hhi))))
        hG assumeHead ?_
      exact botE (negE (consO_ne_zero (.var 800) (.var 801)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
  have hI := inst0 (Γ := Γ) hCl (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_eq _ _ _ _)) hM
  simp only [Form.subst, rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), Term.subst, ↓reduceIte] at hI
  exact impE hI h

theorem rawCanonWorm_elim_cons0 {Γ : List Form} {t M : Term} (ht : TermBelow 800 t) (hM : TermBelow 800 M)
    (h : Prov Γ (RawCanonWorm (consO zeroO t) M)) :
    Prov Γ (.ex 820 (.and (.eq M (consT .zero (.var 820))) (RawCanonWorm t (.var 820)))) := by
  let Q (t_ M_ : Term) : Form := .ex 820 (.and (.eq M_ (consT .zero (.var 820))) (RawCanonWorm t_ (.var 820)))
  have hCl : Derives (.all 0 (.all 1 (.imp (RawCanonWorm (consO zeroO (.var 0)) (.var 1)) (Q (.var 0) (.var 1))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    haveP hE := horn_elim rawCanonWormBody_valid (termBelow_pairT (termBelow_consT tb0 (tbv 0)) (tbv 1)) assumeHead
    rw [rawCanonWorm_eval_subst] at hE
    obtain ⟨h1, h2, h3⟩ := rcw_clauses_nf (termBelow_consT tb0 (tbv 0)) (tbv 1)
    have hH : ∀ z, 800 ≤ z → z ≤ 805 → FreshInCtx z [RawCanonWorm (consO zeroO (.var 0)) (.var 1)] := fun z _ _ =>
      freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hG : ∀ z, (800 ≤ z ∧ z ≤ 805) ∨ z = 10 → z ∉ (Q (.var 0) (.var 1)).freeVars := fun z hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
    refine orE hE (botE (negE (consO_ne_zero zeroO (.var 0)) (andEL (pair_inj assumeHead))))
      (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE2 800 801
        (freshInCtx_cons (h1 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega))))
        (freshInCtx_cons (h1 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega))))
        (hG 800 (Or.inl (by omega))) (hG 801 (Or.inl (by omega))) assumeHead ?_
      haveP hp := pair_inj (andEL assumeHead)
      haveP hteq := andER (consO_inj (andEL hp))
      haveP hR := rawCanonWorm_congr (to900v 800) (to900v 801) (to900v 0) (to900v 801) (eqSymm hteq) (eqRefl _) (andER assumeHead)
      have hFr10 : FreshInCtx 10 [Form.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801)),
          .ex 800 (.ex 801 (.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801)))),
          .or (.ex 800 (.ex 801 (.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801)))))
            (.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802))))))))
              (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO (.var 800) (.var 801)) (.var 805))) (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802)) (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805))))))))))))))),
          RawCanonWorm (consO zeroO (.var 0)) (.var 1)] := by
        have hB1 : 10 ∉ (Form.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801))).freeVars :=
          not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
            (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        have hE1 : 10 ∉ (Form.ex 800 (.ex 801 _)).freeVars := not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hB1)))
        have hE2 : 10 ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802)))))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
              (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))
        have hE3 : 10 ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO zeroO (.var 0)) (.var 1)) (pairT (consO (.var 800) (.var 801)) (.var 805))) (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802)) (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))))))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                  (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                    (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                        (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))))))))))))))))
        exact freshInCtx_cons hB1 (freshInCtx_cons hE1 (freshInCtx_cons (not_mem_freeVars_or hE1 (not_mem_freeVars_or hE2 hE3))
          (freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (freshInCtx_nil _))))
      refine exE 10 hFr10 (hG 10 (Or.inr rfl)) (ex_alias_intro 10 (.var 801) (by simp [Term.vars])) ?_
      refine exI_below 820 (.var 10) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (tbv 10) ?_
      simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 820 by decide, show (1 : Nat) ≠ 820 by decide]
      exact andI (eqTrans (andER (weakHead hp)) (cons_congr (eqRefl _) (eqSymm assumeHead)))
        (rawCanonWorm_congr (to900v 0) (to900v 801) (to900v 0) (to900v 10) (eqRefl _) (eqSymm assumeHead) (weakHead hR))
    · refine exE3 800 801 802
        (freshInCtx_cons (h2 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega)))))
        (freshInCtx_cons (h2 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega)))))
        (freshInCtx_cons (h2 802 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 802 (by omega) (by omega)) (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega)))) (hH 802 (by omega) (by omega)))))
        (hG 800 (Or.inl (by omega))) (hG 801 (Or.inl (by omega))) (hG 802 (Or.inl (by omega))) assumeHead ?_
      exact botE (negE (andEL (andER assumeHead)) (eqSymm (andEL (consO_inj (andEL (pair_inj (andEL assumeHead)))))))
    · refine exE6_800
        (fun z hlo hhi => freshInCtx_cons (h3 z hlo hhi) (freshInCtx_cons (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))
          (freshInCtx_cons (not_mem_freeVars_or (h1 z hlo hhi) (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))) (hH z hlo hhi))))
        (fun z hlo hhi => hG z (Or.inl ⟨hlo, hhi⟩)) assumeHead ?_
      exact botE (negE (andEL (andER assumeHead)) (eqSymm (andEL (consO_inj (andEL (pair_inj (andEL assumeHead)))))))
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)))) ht hM
  simp only [Q, Form.ex, Form.and, Form.subst, show (820 : Nat) ≠ 0 by decide, show (820 : Nat) ≠ 1 by decide,
    show (820 : Nat) ≠ 906 by decide, show (820 : Nat) ≠ 907 by decide,
    show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    consO_subst, rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t 907 M (termBelow_not_mem ht (by omega))] at hI
  exact impE hI h

theorem rawCanonWorm_elim_omegaPow_pos {Γ : List Form} {e M : Term} (he : TermBelow 800 e) (hM : TermBelow 800 M)
    (hne : Prov Γ (.neg (.eq e zeroO))) (h : Prov Γ (RawCanonWorm (consO e zeroO) M)) :
    Prov Γ (.ex 820 (.and (RawCanonWorm e (.var 820)) (IncrWorm (.var 820) M))) := by
  let Q (e_ M_ : Term) : Form := .ex 820 (.and (RawCanonWorm e_ (.var 820)) (IncrWorm (.var 820) M_))
  have hCl : Derives (.all 0 (.all 1 (.imp (.neg (.eq (.var 0) zeroO)) (.imp (RawCanonWorm (consO (.var 0) zeroO) (.var 1)) (Q (.var 0) (.var 1)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    haveP hE := horn_elim rawCanonWormBody_valid (termBelow_pairT (termBelow_consT (tbv 0) tb0) (tbv 1)) assumeHead
    rw [rawCanonWorm_eval_subst] at hE
    obtain ⟨h1, h2, h3⟩ := rcw_clauses_nf (termBelow_consT (tbv 0) tb0) (tbv 1)
    have hH : ∀ z, 800 ≤ z → z ≤ 805 → FreshInCtx z [RawCanonWorm (consO (.var 0) zeroO) (.var 1), .neg (.eq (.var 0) zeroO)] := fun z _ _ =>
      freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _))
    have hG : ∀ z, (800 ≤ z ∧ z ≤ 805) ∨ z = 10 → z ∉ (Q (.var 0) (.var 1)).freeVars := fun z hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
    refine orE hE (botE (negE (consO_ne_zero (.var 0) zeroO) (andEL (pair_inj assumeHead))))
      (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE2 800 801
        (freshInCtx_cons (h1 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega))))
        (freshInCtx_cons (h1 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega))))
        (hG 800 (Or.inl (by omega))) (hG 801 (Or.inl (by omega))) assumeHead ?_
      exact botE (negE (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andEL (consO_inj (andEL (pair_inj (andEL assumeHead))))))
    · refine exE3 800 801 802
        (freshInCtx_cons (h2 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega)))))
        (freshInCtx_cons (h2 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega)))))
        (freshInCtx_cons (h2 802 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 802 (by omega) (by omega)) (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega)))) (hH 802 (by omega) (by omega)))))
        (hG 800 (Or.inl (by omega))) (hG 801 (Or.inl (by omega))) (hG 802 (Or.inl (by omega))) assumeHead ?_
      haveP hp := pair_inj (andEL assumeHead)
      haveP heq := andEL (consO_inj (andEL hp))
      haveP hR := rawCanonWorm_congr (to900v 800) (to900v 801) (to900v 0) (to900v 801) (eqSymm heq) (eqRefl _) (andEL (andER (andER assumeHead)))
      haveP hI := incrWorm_congr (to900v 801) (to900v 802) (to900v 801) (to900v 1) (eqRefl _) (eqSymm (andER hp)) (andER (andER (andER assumeHead)))
      have hFr10 : FreshInCtx 10 [Form.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802)))),
          .ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802))))))),
          .or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802))))))))
            (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) (.var 801)) (.var 805))) (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802)) (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))))))))),
          .or (.ex 800 (.ex 801 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801)))))
            (.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802))))))))
              (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) (.var 801)) (.var 805))) (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802)) (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805))))))))))))))),
          RawCanonWorm (consO (.var 0) zeroO) (.var 1), .neg (.eq (.var 0) zeroO)] := by
        have hB2 : 10 ∉ (Form.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802))))).freeVars :=
          not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        have hE2 : 10 ∉ (Form.ex 800 (.ex 801 (.ex 802 _))).freeVars := not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hB2)))))
        have hE1 : 10 ∉ (Form.ex 800 (.ex 801 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
              (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))))
            (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))
        have hE3 : 10 ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO (.var 0) zeroO) (.var 1)) (pairT (consO (.var 800) (.var 801)) (.var 805))) (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802)) (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))))))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                  (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                    (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                        (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))))))))))))))))
        exact freshInCtx_cons hB2 (freshInCtx_cons hE2 (freshInCtx_cons (not_mem_freeVars_or hE2 hE3) (freshInCtx_cons (not_mem_freeVars_or hE1 (not_mem_freeVars_or hE2 hE3))
          (freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_nil _))))))
      refine exE 10 hFr10 (hG 10 (Or.inr rfl)) (ex_alias_intro 10 (.var 801) (by simp [Term.vars])) ?_
      refine exI_below 820 (.var 10) _ (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (tbv 10) ?_
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 820 by decide, show (1 : Nat) ≠ 820 by decide]
      exact andI (rawCanonWorm_congr (to900v 0) (to900v 801) (to900v 0) (to900v 10) (eqRefl _) (eqSymm assumeHead) (weakHead hR))
        (incrWorm_congr (to900v 801) (to900v 1) (to900v 10) (to900v 1) (eqSymm assumeHead) (eqRefl _) (weakHead hI))
    · refine exE6_800
        (fun z hlo hhi => freshInCtx_cons (h3 z hlo hhi) (freshInCtx_cons (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))
          (freshInCtx_cons (not_mem_freeVars_or (h1 z hlo hhi) (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))) (hH z hlo hhi))))
        (fun z hlo hhi => hG z (Or.inl ⟨hlo, hhi⟩)) assumeHead ?_
      exact botE (negE (andEL (andER (andER assumeHead))) (eqSymm (andER (consO_inj (andEL (pair_inj (andEL assumeHead)))))))
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _))))) he hM
  simp only [Q, Form.ex, Form.and, Form.subst, show (820 : Nat) ≠ 0 by decide, show (820 : Nat) ≠ 1 by decide,
    show (820 : Nat) ≠ 906 by decide, show (820 : Nat) ≠ 907 by decide,
    show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    consO_subst, rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)),
    incrWorm_subst _ _ 0 (Or.inl (by decide)), incrWorm_subst _ _ 1 (Or.inl (by decide)),
    incrWorm_subst _ _ 906 (Or.inr (by decide)), incrWorm_subst _ _ 907 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 907 M (termBelow_not_mem he (by omega))] at hI
  exact impE (impE hI hne) h

theorem rawCanonWorm_elim_cons_pos_pos {Γ : List Form} {e t M : Term}
    (he : TermBelow 800 e) (ht : TermBelow 800 t) (hM : TermBelow 800 M)
    (hneE : Prov Γ (.neg (.eq e zeroO))) (hneT : Prov Γ (.neg (.eq t zeroO)))
    (h : Prov Γ (RawCanonWorm (consO e t) M)) :
    Prov Γ (.ex 820 (.ex 821 (.ex 822 (.and (RawCanonWorm e (.var 820)) (.and (IncrWorm (.var 820) (.var 821))
      (.and (RawCanonWorm t (.var 822)) (App (.var 821) (consT .zero (.var 822)) M))))))) := by
  let Q (e_ t_ M_ : Term) : Form :=
    .ex 820 (.ex 821 (.ex 822 (.and (RawCanonWorm e_ (.var 820)) (.and (IncrWorm (.var 820) (.var 821))
      (.and (RawCanonWorm t_ (.var 822)) (App (.var 821) (consT .zero (.var 822)) M_))))))
  have hQB : ∀ e_ t_ M_, AllBoundIn 800 906 (Q e_ t_ M_) := fun _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))))
  have hCl : Derives (.all 0 (.all 1 (.all 2 (.imp (.neg (.eq (.var 0) zeroO)) (.imp (.neg (.eq (.var 1) zeroO))
      (.imp (RawCanonWorm (consO (.var 0) (.var 1)) (.var 2)) (Q (.var 0) (.var 1) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    haveP hE := horn_elim rawCanonWormBody_valid (termBelow_pairT (termBelow_consT (tbv 0) (tbv 1)) (tbv 2)) assumeHead
    rw [rawCanonWorm_eval_subst] at hE
    obtain ⟨h1, h2, h3⟩ := rcw_clauses_nf (termBelow_consT (tbv 0) (tbv 1)) (tbv 2)
    have hH : ∀ z, 800 ≤ z → z ≤ 805 → FreshInCtx z [RawCanonWorm (consO (.var 0) (.var 1)) (.var 2), .neg (.eq (.var 1) zeroO), .neg (.eq (.var 0) zeroO)] := fun z _ _ =>
      freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _)))
    have hG : ∀ z, (800 ≤ z ∧ z ≤ 805) ∨ (10 ≤ z ∧ z ≤ 12) → z ∉ (Q (.var 0) (.var 1) (.var 2)).freeVars := fun z hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))))))))))
    refine orE hE (botE (negE (consO_ne_zero (.var 0) (.var 1)) (andEL (pair_inj assumeHead))))
      (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE2 800 801
        (freshInCtx_cons (h1 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega))))
        (freshInCtx_cons (h1 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega))))
        (hG 800 (Or.inl (by omega))) (hG 801 (Or.inl (by omega))) assumeHead ?_
      exact botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (consO_inj (andEL (pair_inj (andEL assumeHead))))))
    · refine exE3 800 801 802
        (freshInCtx_cons (h2 800 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 800 (by omega) (by omega)) (not_mem_freeVars_or (h2 800 (by omega) (by omega)) (h3 800 (by omega) (by omega)))) (hH 800 (by omega) (by omega)))))
        (freshInCtx_cons (h2 801 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 801 (by omega) (by omega)) (not_mem_freeVars_or (h2 801 (by omega) (by omega)) (h3 801 (by omega) (by omega)))) (hH 801 (by omega) (by omega)))))
        (freshInCtx_cons (h2 802 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega))) (freshInCtx_cons (not_mem_freeVars_or (h1 802 (by omega) (by omega)) (not_mem_freeVars_or (h2 802 (by omega) (by omega)) (h3 802 (by omega) (by omega)))) (hH 802 (by omega) (by omega)))))
        (hG 800 (Or.inl (by omega))) (hG 801 (Or.inl (by omega))) (hG 802 (Or.inl (by omega))) assumeHead ?_
      exact botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER (consO_inj (andEL (pair_inj (andEL assumeHead))))))
    · refine exE6_800
        (fun z hlo hhi => freshInCtx_cons (h3 z hlo hhi) (freshInCtx_cons (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))
          (freshInCtx_cons (not_mem_freeVars_or (h1 z hlo hhi) (not_mem_freeVars_or (h2 z hlo hhi) (h3 z hlo hhi))) (hH z hlo hhi))))
        (fun z hlo hhi => hG z (Or.inl ⟨hlo, hhi⟩)) assumeHead ?_
      haveP hp := pair_inj (andEL assumeHead)
      haveP hc := consO_inj (andEL hp)
      haveP hRe := rawCanonWorm_congr (to900v 800) (to900v 802) (to900v 0) (to900v 802) (eqSymm (andEL hc)) (eqRefl _) (andEL (andER (andER (andER assumeHead))))
      haveP hIe := andEL (andER (andER (andER (andER assumeHead))))
      haveP hRt := rawCanonWorm_congr (to900v 801) (to900v 804) (to900v 1) (to900v 804) (eqSymm (andER hc)) (eqRefl _) (andEL (andER (andER (andER (andER (andER assumeHead))))))
      haveP hAp := app_congr (to900v 803) (termOutside_consT (to900 tb0) (to900v 804)) (to900v 805) (to900v 803) (termOutside_consT (to900 tb0) (to900v 804)) (to900v 2)
        (eqRefl _) (eqRefl _) (eqSymm (andER hp)) (andER (andER (andER (andER (andER (andER assumeHead))))))
      let Δc := [Form.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) (.var 801)) (.var 805)))
        (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802))
        (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805))))))),
        .ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) (.var 801)) (.var 805)))
        (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802))
        (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805))))))))))))),
        .or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802))))))))
          (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) (.var 801)) (.var 805)))
          (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802))
          (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))))))))),
        .or (.ex 800 (.ex 801 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801)))))
          (.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802))))))))
            (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) (.var 801)) (.var 805)))
            (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802))
            (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805))))))))))))))),
        RawCanonWorm (consO (.var 0) (.var 1)) (.var 2), .neg (.eq (.var 1) zeroO), .neg (.eq (.var 0) zeroO)]
      have hFrc : ∀ u, 10 ≤ u → u ≤ 12 → FreshInCtx u Δc := fun u _ _ => by
        have hB3 : u ∉ (Form.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) (.var 801)) (.var 805)))
            (.and (.neg (.eq (.var 800) zeroO)) (.and (.neg (.eq (.var 801) zeroO)) (.and (RawCanonWorm (.var 800) (.var 802))
            (.and (IncrWorm (.var 802) (.var 803)) (.and (RawCanonWorm (.var 801) (.var 804)) (App (.var 803) (consT .zero (.var 804)) (.var 805)))))))).freeVars :=
          not_mem_freeVars_and (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                      (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))))))
        have hE3 : u ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.ex 805 _)))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hB3)))))))))))
        have hE2 : u ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var 800) zeroO) (.var 802))) (.and (.neg (.eq (.var 800) zeroO)) (.and (RawCanonWorm (.var 800) (.var 801)) (IncrWorm (.var 801) (.var 802)))))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
        have hE1 : u ∉ (Form.ex 800 (.ex 801 (.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO zeroO (.var 800)) (consT .zero (.var 801)))) (RawCanonWorm (.var 800) (.var 801))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (not_mem_pairT_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))))
            (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
        exact freshInCtx_cons hB3 (freshInCtx_cons hE3 (freshInCtx_cons (not_mem_freeVars_or hE2 hE3) (freshInCtx_cons (not_mem_freeVars_or hE1 (not_mem_freeVars_or hE2 hE3))
          (freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _)))))))
      refine exE 10 (hFrc 10 (by omega) (by omega)) (hG 10 (Or.inr (by omega))) (ex_alias_intro 10 (.var 802) (by simp [Term.vars])) ?_
      refine exE 11 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFrc 11 (by omega) (by omega)))
        (hG 11 (Or.inr (by omega))) (ex_alias_intro 11 (.var 803) (by simp [Term.vars])) ?_
      refine exE 12 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFrc 12 (by omega) (by omega))))
        (hG 12 (Or.inr (by omega))) (ex_alias_intro 12 (.var 804) (by simp [Term.vars])) ?_
      refine exI_below 820 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _)))))) (tbv 10) ?_
      simp only [Form.ex, Form.and, Form.subst, show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, ↓reduceIte,
        consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)), Term.subst,
        show (0 : Nat) ≠ 820 by decide, show (1 : Nat) ≠ 820 by decide, show (2 : Nat) ≠ 820 by decide]
      refine exI_below 821 (.var 11) _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))) (tbv 11) ?_
      simp only [Form.subst, show (822 : Nat) ≠ 821 by decide, ↓reduceIte,
        consT_subst, rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), Term.subst,
        show (0 : Nat) ≠ 821 by decide, show (1 : Nat) ≠ 821 by decide, show (2 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 821 by decide]
      refine exI_below 822 (.var 12) _
        (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _)))) (tbv 12) ?_
      simp only [Form.subst, ↓reduceIte, consT_subst, rawCanonWorm_subst _ _ 822 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
        app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst,
        show (0 : Nat) ≠ 822 by decide, show (1 : Nat) ≠ 822 by decide, show (2 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 822 by decide]
      exact andI
        (rawCanonWorm_congr (to900v 0) (to900v 802) (to900v 0) (to900v 10) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead hRe))))
        (andI (incrWorm_congr (to900v 802) (to900v 803) (to900v 10) (to900v 11) (eqSymm (weakHead (weakHead assumeHead))) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead hIe))))
        (andI (rawCanonWorm_congr (to900v 1) (to900v 804) (to900v 1) (to900v 12) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead (weakHead hRt))))
              (app_congr (to900v 803) (termOutside_consT (to900 tb0) (to900v 804)) (to900v 2) (to900v 11) (termOutside_consT (to900 tb0) (to900v 12)) (to900v 2)
                (eqSymm (weakHead assumeHead)) (cons_congr (eqRefl _) (eqSymm assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead hAp))))))
  have hI := inst012 (Γ := Γ) hCl (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (hQB _ _ _)))) he ht hM
  simp only [Q, Form.ex, Form.and, Form.subst,
    show (820 : Nat) ≠ 0 by decide, show (821 : Nat) ≠ 0 by decide, show (822 : Nat) ≠ 0 by decide,
    show (820 : Nat) ≠ 1 by decide, show (821 : Nat) ≠ 1 by decide, show (822 : Nat) ≠ 1 by decide,
    show (820 : Nat) ≠ 2 by decide, show (821 : Nat) ≠ 2 by decide, show (822 : Nat) ≠ 2 by decide,
    show (820 : Nat) ≠ 906 by decide, show (821 : Nat) ≠ 906 by decide, show (822 : Nat) ≠ 906 by decide,
    show (820 : Nat) ≠ 907 by decide, show (821 : Nat) ≠ 907 by decide, show (822 : Nat) ≠ 907 by decide,
    show (820 : Nat) ≠ 908 by decide, show (821 : Nat) ≠ 908 by decide, show (822 : Nat) ≠ 908 by decide,
    show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    show (906 : Nat) ≠ 1 by decide, show (906 : Nat) ≠ 2 by decide, show (907 : Nat) ≠ 2 by decide,
    show (907 : Nat) ≠ 906 by decide, show (908 : Nat) ≠ 906 by decide, show (908 : Nat) ≠ 907 by decide, ↓reduceIte,
    consO_subst,
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)), rawCanonWorm_subst _ _ 2 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)), rawCanonWorm_subst _ _ 908 (Or.inr (by decide)),
    incrWorm_subst _ _ 0 (Or.inl (by decide)), incrWorm_subst _ _ 1 (Or.inl (by decide)), incrWorm_subst _ _ 2 (Or.inl (by decide)),
    incrWorm_subst _ _ 906 (Or.inr (by decide)), incrWorm_subst _ _ 907 (Or.inr (by decide)), incrWorm_subst _ _ 908 (Or.inr (by decide)),
    app_subst _ _ _ 0 (Or.inl (by decide)), app_subst _ _ _ 1 (Or.inl (by decide)), app_subst _ _ _ 2 (Or.inl (by decide)),
    app_subst _ _ _ 906 (Or.inr (by decide)), app_subst _ _ _ 907 (Or.inr (by decide)), app_subst _ _ _ 908 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 907 t (termBelow_not_mem he (by omega)), term_subst_of_not_free e 908 M (termBelow_not_mem he (by omega)),
    term_subst_of_not_free t 908 M (termBelow_not_mem ht (by omega))] at hI
  exact impE (impE (impE hI hneE) hneT) h

theorem fresh_ih1_of_only0 {F : Form} (hF0 : ∀ u ∈ F.freeVars, u = 0) {z : Nat} (hz : z ≠ 0) :
    z ∉ (Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))).freeVars := by
  intro hm
  simp only [Form.freeVars, List.mem_filter, List.mem_append, Term.vars, List.mem_singleton, bne_iff_ne, ne_eq] at hm
  rcases hm with ⟨(rfl | rfl) | hsub, hne⟩
  · exact hne rfl
  · exact hz rfl
  · rcases form_freeVars_subst_sub F 0 (.var 790) hsub with ⟨hf, hne0⟩ | h790
    · exact hne0 (hF0 z hf)
    · simp [Term.vars] at h790; exact hne h790

theorem fresh_ih2_of_only01 {F : Form} (hF01 : ∀ u ∈ F.freeVars, u = 0 ∨ u = 1) {z : Nat} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    z ∉ (Form.all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1)))
      ((F.subst 0 (.var 790)).subst 1 (.var 791))))).freeVars := by
  intro hm
  simp only [Form.freeVars, List.mem_filter, List.mem_append, Term.vars, List.mem_singleton, bne_iff_ne, ne_eq] at hm
  rcases hm with ⟨⟨((rfl | rfl) | (rfl | rfl)) | hsub, hne1⟩, hne0⟩
  · exact hne0 rfl
  · exact hne1 rfl
  · exact hz0 rfl
  · exact hz1 rfl
  · rcases form_freeVars_subst_sub (F.subst 0 (.var 790)) 1 (.var 791) hsub with ⟨hs1, hz1'⟩ | h791
    · rcases form_freeVars_subst_sub F 0 (.var 790) hs1 with ⟨hf, hz0'⟩ | h790
      · rcases hF01 z hf with rfl | rfl; exact hz0' rfl; exact hz1' rfl
      · simp [Term.vars] at h790; exact hne0 h790
    · simp [Term.vars] at h791; exact hne1 h791

theorem allFreeBelow_of_only0 {F : Form} (h : ∀ u ∈ F.freeVars, u = 0) : AllFreeBelow 700 F :=
  fun z hz => by rw [h z hz]; omega

theorem allFreeBelow_of_only01 {F : Form} (h : ∀ u ∈ F.freeVars, u = 0 ∨ u = 1) : AllFreeBelow 2 F :=
  fun z hz => by rcases h z hz with rfl | rfl <;> omega

theorem tbv7 (n : Nat) (h : n < 700 := by omega) : TermBelow 700 (.var n) :=
  fun _ hz => by simp [Term.vars] at hz; omega

/-- `IsRawE0 a → RawCanonWorm a M → IsWord M`. -/
theorem rawCanonWorm_isWord {Γ : List Form} {a M : Term} (ha : TermBelow 800 a) (hM : TermBelow 800 M)
    (hRaw : Prov Γ (IsRawE0 a)) (hR : Prov Γ (RawCanonWorm a M)) : Prov Γ (IsWord M) := by
  let F : Form := .imp (IsRawE0 (.var 0)) (.all 700 (.imp (RawCanonWorm (.var 0) (.var 700)) (IsWord (.var 700))))
  have hFB : ValidIndBound F := validIndBound_imp (validIndBound_of_boundIn (isRawE0_boundIn _))
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _))
      (validIndBound_of_boundIn (isWord_boundIn _))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hu
    rcases hu with h1 | ⟨h2 | h3, hne⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases rawCanonWorm_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne
    · have := isWord_freeVars _ u h3; simp [Term.vars] at this; exact absurd this hne
  have hFSub : ∀ t, F.subst 0 t = .imp (IsRawE0 t) (.all 700 (.imp (RawCanonWorm t (.var 700)) (IsWord (.var 700)))) := fun t => by
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by decide)), rawCanonWorm_subst _ _ 0 (Or.inl (by decide)),
      isWord_subst _ 0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (impI (allI 700
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))) (impI ?_)))
    let Δ0 := [RawCanonWorm (.var 0) (.var 700), IsRawE0 (.var 0),
      .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
          (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → z ∉ (IsWord (.var 700)).freeVars := fun z hz =>
      isWord_not_free (by simp [Term.vars]; omega)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy)) (fun z hz => by have := isWord_freeVars _ z hz; simp [Term.vars] at this; omega)
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (weakHead assumeHead) ?_ ?_
    · haveP hEq := rawCanonWorm_elim_zero (tbv 700)
        (rawCanonWorm_congr (to900v 0) (to900v 700) (to900 tb0) (to900v 700) assumeHead (eqRefl _) (weakHead assumeHead))
      exact isWord_congr (to900 tb0) (to900v 700) (eqSymm hEq) isWord_nil
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hRcons := rawCanonWorm_congr (to900v 0) (to900v 700) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700)
        (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
      haveP hLtE : Form.lt (.var 10) (.var 0) := ltRwR (.var 10) (eqSymm (andEL assumeHead)) (consO_head_lt (.var 10) (.var 11))
      haveP hLtT : Form.lt (.var 11) (.var 0) := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIHE := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead assumeHead))) (a := .var 10) (fun z hz => by simp [Term.vars] at hz; omega) hLtE
      rw [hFSub] at hIHE
      haveP hIHEa := impE hIHE (andEL (andER assumeHead))
      haveP hIHT := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead assumeHead))) (a := .var 11) (fun z hz => by simp [Term.vars] at hz; omega) hLtT
      rw [hFSub] at hIHT
      haveP hIHTa := impE hIHT (andER (andER assumeHead))
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · -- e = 0
        haveP hEx := rawCanonWorm_elim_cons0 (tbv 11) (tbv 700)
          (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT tb0 (tbv 11))) (to900v 700)
            (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hRcons))
        refine exE_as 820 12 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega)))) (hGNF 12 (Or.inl (by omega)))
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        haveP h12 : Form.and (.eq (.var 700) (consT .zero (.var 12))) (RawCanonWorm (.var 11) (.var 12)) := by
          simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (700 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
        haveP hIHT12 := allE 700 (.var 12) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (isWord_boundIn _)) (tbv 12)) (weakHead (weakHead hIHTa))
        simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), isWord_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (11 : Nat) ≠ 700 by decide] at hIHT12
        exact isWord_congr (to900 (termBelow_consT tb0 (tbv 12))) (to900v 700) (eqSymm (andEL h12))
          (isWord_cons tb0 (tbv 12) (impE hIHT12 (andER h12)))
      · -- e ≠ 0; split t = 0 vs t ≠ 0
        refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
        · haveP hEx := rawCanonWorm_elim_omegaPow_pos (tbv 10) (tbv 700) (weakHead assumeHead)
            (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 700)
              (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead hRcons)))
          refine exE_as 820 12 hEx (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (by decide)
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega)))))
            (hGNF 820 (Or.inr (by omega)))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega)))))
            (hGNF 12 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
          haveP h12 : Form.and (RawCanonWorm (.var 10) (.var 12)) (IncrWorm (.var 12) (.var 700)) := by
            simpa only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide] using assumeHead
          haveP hIHE12 := allE 700 (.var 12) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (isWord_boundIn _)) (tbv 12)) (weakHead (weakHead (weakHead hIHEa)))
          simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), isWord_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (10 : Nat) ≠ 700 by decide] at hIHE12
          exact incrWorm_isWord (tbv 12) (tbv 700) (impE hIHE12 (andEL h12)) (andER h12)
        · haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 700) (weakHead assumeHead) assumeHead (weakHead (weakHead hRcons))
          refine exE3_820 12 13 14 hEx
            (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
            ⟨by omega, by omega, by omega⟩
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega)))))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 821 (Or.inr (by omega)))))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 822 (Or.inr (by omega)))))
            (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega)))))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 13 (Or.inl (by omega)))))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 14 (Or.inl (by omega)))))
            (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
          haveP hW : Form.and (RawCanonWorm (.var 10) (.var 12)) (.and (IncrWorm (.var 12) (.var 13)) (.and (RawCanonWorm (.var 11) (.var 14)) (App (.var 13) (consT .zero (.var 14)) (.var 700)))) := by
            simpa only [Form.and, Form.subst, consT_subst,
              rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
              incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
              app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)),
              Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
              show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
              show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
              show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
              show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
          haveP hIHE12 := allE 700 (.var 12) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (isWord_boundIn _)) (tbv 12)) (weakHead (weakHead (weakHead hIHEa)))
          simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), isWord_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 700 by decide] at hIHE12
          haveP hIHT14 := allE 700 (.var 14) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (isWord_boundIn _)) (tbv 14)) (weakHead (weakHead (weakHead hIHTa)))
          simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), isWord_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 700 by decide] at hIHT14
          haveP hW13 := incrWorm_isWord (tbv 12) (tbv 13) (impE hIHE12 (andEL hW)) (andEL (andER hW))
          haveP hW14 := impE hIHT14 (andEL (andER (andER hW)))
          exact app_isWord (tbv 13) (termBelow_consT tb0 (tbv 14)) (tbv 700) hW13 (isWord_cons tb0 (tbv 14) hW14) (andER (andER (andER hW)))
  have hCl : Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (RawCanonWorm (.var 0) (.var 1)) (IsWord (.var 1)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    haveP h0 := allE 0 (.var 0) F (validIndBound_safe_below hFB (fun z hz => by simp [Term.vars] at hz; omega)) (ofDerives hCl0)
    rw [hFSub] at h0
    haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (isWord_boundIn _)) (tbv 1)) (impE h0 (weakHead assumeHead))
    simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), isWord_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at h1
    exact impE h1 assumeHead
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (isWord_boundIn _))) ha hM
  simp only [Form.subst, show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    isRawE0_subst (x := 0) (Or.inl (by decide)), isRawE0_subst (x := 1) (Or.inl (by decide)),
    isRawE0_subst (x := 906) (Or.inr (by decide)), isRawE0_subst (x := 907) (Or.inr (by decide)),
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)),
    isWord_subst _ 0 (Or.inl (by decide)), isWord_subst _ 1 (Or.inl (by decide)),
    isWord_subst _ 906 (Or.inr (by decide)), isWord_subst _ 907 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 907 M (termBelow_not_mem ha (by omega))] at hI
  exact impE (impE hI hRaw) hR

/-- Totality of `RawCanonWorm`: `IsRawE0 a → ∃ 820, RawCanonWorm a (.var 820)`. -/
theorem rawCanonWorm_total {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (hRaw : Prov Γ (IsRawE0 a)) : Prov Γ (.ex 820 (RawCanonWorm a (.var 820))) := by
  let F : Form := .imp (IsRawE0 (.var 0)) (.ex 820 (RawCanonWorm (.var 0) (.var 820)))
  have hFB : AllBoundIn 800 906 F := allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (rawCanonWorm_boundIn _ _))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.ex, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hu
    rcases hu with h1 | ⟨h2, hne⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases rawCanonWorm_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne
  have hFSub : ∀ t, F.subst 0 t = .imp (IsRawE0 t) (.ex 820 (RawCanonWorm t (.var 820))) := fun t => by
    simp only [F, Form.subst, form_subst_ex_ne (x := 0) (y := 820) (by decide), isRawE0_subst (x := 0) (Or.inl (by decide)),
      rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), Term.subst, show (820 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hCl : Derives (.all 0 F) := by
    refine strongInd1 (validIndBound_of_boundIn hFB) (impI ?_)
    let Δ0 := [IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → z ∉ (Form.ex 820 (RawCanonWorm (.var 0) (.var 820))).freeVars := fun z hz => by
      by_cases h8 : z = 820
      · exact not_mem_freeVars_ex (Or.inl h8)
      · exact not_mem_freeVars_ex (Or.inr (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
                      rcases rawCanonWorm_freeVars _ _ z hz.1 with h | h <;> simp [Term.vars] at h; omega; exact absurd h hz.2)
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
    · refine exI_below 820 .zero _ (rawCanonWorm_boundIn _ _) tb0 ?_
      simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (0 : Nat) ≠ 820 by decide, ↓reduceIte]
      exact rawCanonWorm_congr (to900 tb0) (to900 tb0) (to900v 0) (to900 tb0) (eqSymm assumeHead) (eqRefl _) rawCanonWorm_zero
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hIHE := useIH1 (validIndBound_of_boundIn hFB) (allFreeBelow_of_only0 hF0) (weakHead (weakHead assumeHead))
        (a := .var 10) (fun z hz => by simp [Term.vars] at hz; omega) (ltRwR (.var 10) (eqSymm (andEL assumeHead)) (consO_head_lt (.var 10) (.var 11)))
      rw [hFSub (.var 10)] at hIHE
      haveP hExE := impE hIHE (andEL (andER assumeHead))
      haveP hIHT := useIH1 (validIndBound_of_boundIn hFB) (allFreeBelow_of_only0 hF0) (weakHead (weakHead assumeHead))
        (a := .var 11) (fun z hz => by simp [Term.vars] at hz; omega) (ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11)))
      rw [hFSub (.var 11)] at hIHT
      haveP hExT := impE hIHT (andER (andER assumeHead))
      refine exE_as 820 12 hExE (rawCanonWorm_boundIn _ _) (by decide)
        (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr1 12 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hR12 : RawCanonWorm (.var 10) (.var 12) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (10 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
      let Δ2 := (RawCanonWorm (.var 10) (.var 820)).subst 820 (.var 12) :: Δ1
      have hFr2 : ∀ z, (13 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (10 : Nat) ≠ 820 by decide, ↓reduceIte]
                            exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 13 (weakHead hExT) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr2 13 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hR13 : RawCanonWorm (.var 11) (.var 13) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
      let Δ3 := (RawCanonWorm (.var 11) (.var 820)).subst 820 (.var 13) :: Δ2
      have hFr3 : ∀ z, (14 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 820 by decide, ↓reduceIte]
                            exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · refine exI_below 820 (consT .zero (.var 13)) _ (rawCanonWorm_boundIn _ _) (termBelow_consT tb0 (tbv 13)) ?_
        simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (0 : Nat) ≠ 820 by decide, ↓reduceIte]
        exact rawCanonWorm_congr (to900 (termBelow_consT tb0 (tbv 11))) (to900 (termBelow_consT tb0 (tbv 13)))
          (to900v 0) (to900 (termBelow_consT tb0 (tbv 13)))
          (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl _)
          (rawCanonWorm_cons0 (tbv 11) (tbv 13) (weakHead hR13))
      · haveP hW12 := rawCanonWorm_isWord (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead hR12))
        refine exE 14 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr3 14 (Or.inl (by omega))))
          (hGNF 14 (Or.inl (by omega))) (incrWorm_total 14 (by decide) (tbv 12) (by simp [Term.vars]) hW12) ?_
        refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
        · refine exI_below 820 (.var 14) _ (rawCanonWorm_boundIn _ _) (tbv 14) ?_
          simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (0 : Nat) ≠ 820 by decide, ↓reduceIte]
          exact rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) tb0)) (to900v 14) (to900v 0) (to900v 14)
            (eqTrans (consO_congr (eqRefl _) (eqSymm assumeHead)) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (eqRefl _)
            (rawCanonWorm_omegaPow_pos (tbv 10) (tbv 12) (tbv 14) (weakHead (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead hR12)))) (weakHead assumeHead))
        · haveP hW14 := incrWorm_isWord (tbv 12) (tbv 14) (weakHead (weakHead hW12)) (weakHead assumeHead)
          refine exE 15
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
              (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr3 15 (Or.inl (by omega))))))
            (hGNF 15 (Or.inl (by omega)))
            (app_total 15 (by decide) (tbv 14) (termBelow_consT tb0 (tbv 13)) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hW14) ?_
          refine exI_below 820 (.var 15) _ (rawCanonWorm_boundIn _ _) (tbv 15) ?_
          simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (0 : Nat) ≠ 820 by decide, ↓reduceIte]
          exact rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 15) (to900v 0) (to900v 15)
            (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (eqRefl _)
            (rawCanonWorm_cons_pos_pos (tbv 10) (tbv 11) (tbv 12) (tbv 14) (tbv 13) (tbv 15)
              (weakHead (weakHead (weakHead assumeHead))) (weakHead assumeHead)
              (weakHead (weakHead (weakHead (weakHead (weakHead hR12))))) (weakHead (weakHead assumeHead))
              (weakHead (weakHead (weakHead (weakHead hR13)))) assumeHead)
  have hI := inst0 (Γ := Γ) hCl hFB ha
  rw [hFSub] at hI
  exact impE hI hRaw

/-- Uniqueness of `RawCanonWorm`: `IsRawE0 a → RawCanonWorm a M1 → RawCanonWorm a M2 → M1 = M2`. -/
theorem rawCanonWorm_unique {Γ : List Form} {a M1 M2 : Term}
    (ha : TermBelow 800 a) (hM1 : TermBelow 800 M1) (hM2 : TermBelow 800 M2)
    (hRaw : Prov Γ (IsRawE0 a)) (hR1 : Prov Γ (RawCanonWorm a M1)) (hR2 : Prov Γ (RawCanonWorm a M2)) :
    Prov Γ (.eq M1 M2) := by
  let F : Form := .imp (IsRawE0 (.var 0)) (.all 700 (.all 701 (.imp (RawCanonWorm (.var 0) (.var 700)) (.imp (RawCanonWorm (.var 0) (.var 701)) (.eq (.var 700) (.var 701))))))
  have hFB : ValidIndBound F := validIndBound_imp (validIndBound_of_boundIn (isRawE0_boundIn _))
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _))
        (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_eq _ _)))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hu
    rcases hu with h1 | ⟨⟨h2 | (h3 | (h4 | h5)), hne1⟩, hne0⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases rawCanonWorm_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne0
    · rcases rawCanonWorm_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne1
    · simp [Term.vars] at h4; exact absurd h4 hne0
    · simp [Term.vars] at h5; exact absurd h5 hne1
  have hFSub : ∀ t, F.subst 0 t = .imp (IsRawE0 t) (.all 700 (.all 701 (.imp (RawCanonWorm t (.var 700)) (.imp (RawCanonWorm t (.var 701)) (.eq (.var 700) (.var 701)))))) := fun t => by
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by decide)), rawCanonWorm_subst _ _ 0 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 0 by decide, show (701 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (impI (allI 700
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)))
      (allI 701 (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))) (impI (impI ?_)))))
    let Δ0 := [RawCanonWorm (.var 0) (.var 701), RawCanonWorm (.var 0) (.var 700), IsRawE0 (.var 0),
      .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun z hz =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz; rcases hz with rfl | rfl <;> omega)
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (weakHead (weakHead assumeHead)) ?_ ?_
    · haveP h1 := rawCanonWorm_elim_zero (tbv 700) (rawCanonWorm_congr (to900v 0) (to900v 700) (to900 tb0) (to900v 700) assumeHead (eqRefl _) (weakHead (weakHead assumeHead)))
      haveP h2 := rawCanonWorm_elim_zero (tbv 701) (rawCanonWorm_congr (to900v 0) (to900v 701) (to900 tb0) (to900v 701) assumeHead (eqRefl _) (weakHead assumeHead))
      exact eqTrans h1 (eqSymm h2)
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hR1c := rawCanonWorm_congr (to900v 0) (to900v 700) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead))
      haveP hR2c := rawCanonWorm_congr (to900v 0) (to900v 701) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 701) (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
      haveP hIHE := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (a := .var 10) (fun z hz => by simp [Term.vars] at hz; omega) (ltRwR (.var 10) (eqSymm (andEL assumeHead)) (consO_head_lt (.var 10) (.var 11)))
      rw [hFSub] at hIHE; haveP hIHEa := impE hIHE (andEL (andER assumeHead))
      haveP hIHT := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (a := .var 11) (fun z hz => by simp [Term.vars] at hz; omega) (ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11)))
      rw [hFSub] at hIHT; haveP hIHTa := impE hIHT (andER (andER assumeHead))
      have hInstIH : ∀ {Γ' : List Form} {a_ m1_ m2_ : Term}, TermBelow 700 a_ → TermBelow 700 m1_ → TermBelow 700 m2_ →
          Prov Γ' (.all 700 (.all 701 (.imp (RawCanonWorm a_ (.var 700)) (.imp (RawCanonWorm a_ (.var 701)) (.eq (.var 700) (.var 701)))))) →
          Prov Γ' (RawCanonWorm a_ m1_) → Prov Γ' (RawCanonWorm a_ m2_) → Prov Γ' (.eq m1_ m2_) := fun {Γ' a_ m1_ m2_} ha_ hm1_ hm2_ hall hr1 hr2 => by
        have h1 := allE 700 m1_ _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_eq _ _)))) hm1_) hall
        simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, ↓reduceIte, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), Term.subst,
          term_subst_of_not_free a_ 700 _ (termBelow_not_mem ha_ (by omega))] at h1
        have h2 := allE 701 m2_ _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_eq _ _ _ _))) (termBelow_mono (by omega) hm2_)) h1
        simp only [Form.subst, ↓reduceIte, rawCanonWorm_subst _ _ 701 (Or.inl (by decide)), Term.subst,
          term_subst_of_not_free a_ 701 _ (termBelow_not_mem ha_ (by omega)), term_subst_of_not_free m1_ 701 _ (termBelow_not_mem hm1_ (by omega))] at h2
        exact impE (impE h2 hr1) hr2
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · haveP hEx1 := rawCanonWorm_elim_cons0 (tbv 11) (tbv 700) (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT tb0 (tbv 11))) (to900v 700) (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hR1c))
        haveP hEx2 := rawCanonWorm_elim_cons0 (tbv 11) (tbv 701) (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 701) (to900 (termBelow_consT tb0 (tbv 11))) (to900v 701) (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hR2c))
        refine exE_as 820 12 hEx1 (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega)))) (hGNF 12 (Or.inl (by omega)))
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        haveP h12 : Form.and (.eq (.var 700) (consT .zero (.var 12))) (RawCanonWorm (.var 11) (.var 12)) := by
          simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
        refine exE_as 820 13 (weakHead hEx2) (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
          (freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide]
                               exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega))))) (hGNF 820 (Or.inr (by omega)))
          (freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide]
                               exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 13 (Or.inl (by omega))))) (hGNF 13 (Or.inl (by omega)))
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        haveP h13 : Form.and (.eq (.var 701) (consT .zero (.var 13))) (RawCanonWorm (.var 11) (.var 13)) := by
          simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (701 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
        haveP hEq := hInstIH (tbv7 11) (tbv7 12) (tbv7 13) (weakHead (weakHead (weakHead hIHTa))) (andER (weakHead h12)) (andER h13)
        exact eqTrans (andEL (weakHead h12)) (eqTrans (cons_congr (eqRefl _) hEq) (eqSymm (andEL h13)))
      · refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
        · haveP hEx1 := rawCanonWorm_elim_omegaPow_pos (tbv 10) (tbv 700) (weakHead assumeHead)
            (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 700) (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead hR1c)))
          haveP hEx2 := rawCanonWorm_elim_omegaPow_pos (tbv 10) (tbv 701) (weakHead assumeHead)
            (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 701) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 701) (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead hR2c)))
          refine exE_as 820 12 hEx1 (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (by decide)
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega))))) (hGNF 820 (Or.inr (by omega)))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega))))) (hGNF 12 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
          haveP h12 : Form.and (RawCanonWorm (.var 10) (.var 12)) (IncrWorm (.var 12) (.var 700)) := by
            simpa only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide] using assumeHead
          refine exE_as 820 13 (weakHead hEx2) (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (by decide)
            (freshInCtx_cons (by simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide]
                                 exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega)))))) (hGNF 820 (Or.inr (by omega)))
            (freshInCtx_cons (by simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide]
                                 exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 13 (Or.inl (by omega)))))) (hGNF 13 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
          haveP h13 : Form.and (RawCanonWorm (.var 10) (.var 13)) (IncrWorm (.var 13) (.var 701)) := by
            simpa only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide] using assumeHead
          haveP hEq := hInstIH (tbv7 10) (tbv7 12) (tbv7 13) (weakHead (weakHead (weakHead (weakHead hIHEa)))) (andEL (weakHead h12)) (andEL h13)
          haveP hW12 := rawCanonWorm_isWord (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (weakHead h12))
          exact incrWorm_unique (tbv 12) (tbv 700) (tbv 701) hW12 (andER (weakHead h12))
            (incrWorm_congr (to900v 13) (to900v 701) (to900v 12) (to900v 701) (eqSymm hEq) (eqRefl _) (andER h13))
        · haveP hEx1 := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 700) (weakHead assumeHead) assumeHead (weakHead (weakHead hR1c))
          haveP hEx2 := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 701) (weakHead assumeHead) assumeHead (weakHead (weakHead hR2c))
          let Δ2 := Form.neg (.eq (.var 11) zeroO) :: Form.neg (.eq (.var 10) zeroO) :: Δ1
          have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
            freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr1 z hz))
          refine exE3_820 12 13 14 hEx1
            (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
            ⟨by omega, by omega, by omega⟩
            (hFr2 820 (Or.inr (by omega))) (hFr2 821 (Or.inr (by omega))) (hFr2 822 (Or.inr (by omega)))
            (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
            (hFr2 12 (Or.inl (by omega))) (hFr2 13 (Or.inl (by omega))) (hFr2 14 (Or.inl (by omega)))
            (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
          haveP hW1 : Form.and (RawCanonWorm (.var 10) (.var 12)) (.and (IncrWorm (.var 12) (.var 13)) (.and (RawCanonWorm (.var 11) (.var 14)) (App (.var 13) (consT .zero (.var 14)) (.var 700)))) := by
            simpa only [Form.and, Form.subst, consT_subst,
              rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
              incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
              app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
              show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
              show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
              show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
              show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
          have hFrW1 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ ((((Form.and (RawCanonWorm (.var 10) (.var 820)) (.and (IncrWorm (.var 820) (.var 821)) (.and (RawCanonWorm (.var 11) (.var 822)) (App (.var 821) (consT .zero (.var 822)) (.var 700))))).subst 820 (.var 12)).subst 821 (.var 13)).subst 822 (.var 14)).freeVars := fun z hz => by
            simp only [Form.and, Form.subst, consT_subst,
              rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
              incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
              app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
              show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
              show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
              show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
              show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide]
            exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))))
          refine exE3_820 15 16 17 (weakHead hEx2)
            (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
            ⟨by omega, by omega, by omega⟩
            (freshInCtx_cons (hFrW1 820 (Or.inr (by omega))) (hFr2 820 (Or.inr (by omega))))
            (freshInCtx_cons (hFrW1 821 (Or.inr (by omega))) (hFr2 821 (Or.inr (by omega))))
            (freshInCtx_cons (hFrW1 822 (Or.inr (by omega))) (hFr2 822 (Or.inr (by omega))))
            (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
            (freshInCtx_cons (hFrW1 15 (Or.inl (by omega))) (hFr2 15 (Or.inl (by omega))))
            (freshInCtx_cons (hFrW1 16 (Or.inl (by omega))) (hFr2 16 (Or.inl (by omega))))
            (freshInCtx_cons (hFrW1 17 (Or.inl (by omega))) (hFr2 17 (Or.inl (by omega))))
            (hGNF 15 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
          haveP hW2 : Form.and (RawCanonWorm (.var 10) (.var 15)) (.and (IncrWorm (.var 15) (.var 16)) (.and (RawCanonWorm (.var 11) (.var 17)) (App (.var 16) (consT .zero (.var 17)) (.var 701)))) := by
            simpa only [Form.and, Form.subst, consT_subst,
              rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
              incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
              app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
              show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
              show (15 : Nat) ≠ 821 by decide, show (15 : Nat) ≠ 822 by decide, show (16 : Nat) ≠ 822 by decide,
              show (701 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 821 by decide, show (701 : Nat) ≠ 822 by decide,
              show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
          haveP hEqWe := hInstIH (tbv7 10) (tbv7 12) (tbv7 15) (weakHead (weakHead (weakHead (weakHead hIHEa)))) (andEL (weakHead hW1)) (andEL hW2)
          haveP hW12 := rawCanonWorm_isWord (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (weakHead hW1))
          haveP hEqUe := incrWorm_unique (tbv 12) (tbv 13) (tbv 16) hW12 (andEL (andER (weakHead hW1)))
            (incrWorm_congr (to900v 15) (to900v 16) (to900v 12) (to900v 16) (eqSymm hEqWe) (eqRefl _) (andEL (andER hW2)))
          haveP hEqWt := hInstIH (tbv7 11) (tbv7 14) (tbv7 17) (weakHead (weakHead (weakHead (weakHead hIHTa)))) (andEL (andER (andER (weakHead hW1)))) (andEL (andER (andER hW2)))
          haveP hW13 := incrWorm_isWord (tbv 12) (tbv 13) hW12 (andEL (andER (weakHead hW1)))
          exact app_unique (tbv 13) (termBelow_consT tb0 (tbv 14)) (tbv 700) (tbv 701) hW13
            (andER (andER (andER (weakHead hW1))))
            (app_congr (to900v 16) (termOutside_consT (to900 tb0) (to900v 17)) (to900v 701)
              (to900v 13) (termOutside_consT (to900 tb0) (to900v 14)) (to900v 701)
              (eqSymm hEqUe) (cons_congr (eqRefl _) (eqSymm hEqWt)) (eqRefl _) (andER (andER (andER hW2))))
  have hCl : Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (RawCanonWorm (.var 0) (.var 1)) (.imp (RawCanonWorm (.var 0) (.var 2)) (.eq (.var 1) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    haveP h0 := allE 0 (.var 0) F (validIndBound_safe_below hFB (fun z hz => by simp [Term.vars] at hz; omega)) (ofDerives hCl0)
    rw [hFSub] at h0
    haveP h1 := allE 700 (.var 1) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_eq _ _)))) (fun z hz => by simp [Term.vars] at hz; omega)) (impE h0 (weakHead (weakHead assumeHead)))
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, ↓reduceIte, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), Term.subst, show (0 : Nat) ≠ 700 by decide] at h1
    haveP h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_eq _ _ _ _))) (tbv 2)) h1
    simp only [Form.subst, ↓reduceIte, rawCanonWorm_subst _ _ 701 (Or.inl (by decide)), Term.subst, show (0 : Nat) ≠ 701 by decide, show (1 : Nat) ≠ 701 by decide] at h2
    exact impE (impE h2 (weakHead assumeHead)) assumeHead
  have hI := inst012 (Γ := Γ) hCl (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_eq _ _ _ _)))) ha hM1 hM2
  simp only [Form.subst, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    show (906 : Nat) ≠ 1 by decide, show (906 : Nat) ≠ 2 by decide, show (907 : Nat) ≠ 2 by decide,
    show (907 : Nat) ≠ 906 by decide, show (908 : Nat) ≠ 906 by decide, show (908 : Nat) ≠ 907 by decide, ↓reduceIte,
    isRawE0_subst (x := 0) (Or.inl (by decide)), isRawE0_subst (x := 1) (Or.inl (by decide)), isRawE0_subst (x := 2) (Or.inl (by decide)),
    isRawE0_subst (x := 906) (Or.inr (by decide)), isRawE0_subst (x := 907) (Or.inr (by decide)), isRawE0_subst (x := 908) (Or.inr (by decide)),
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)), rawCanonWorm_subst _ _ 2 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)), rawCanonWorm_subst _ _ 908 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 907 M1 (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 M2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free M1 908 M2 (termBelow_not_mem hM1 (by omega))] at hI
  exact impE (impE (impE hI hRaw) hR1) hR2

/-- `IsRawE0 a → a ≠ zeroO → RawCanonWorm a M → M ≠ 0`. -/
theorem rawCanonWorm_ne_zero {Γ : List Form} {a M : Term} (ha : TermBelow 800 a) (hM : TermBelow 800 M)
    (hRaw : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hR : Prov Γ (RawCanonWorm a M)) :
    Prov Γ (.neg (.eq M .zero)) := by
  let F : Form := .imp (IsRawE0 (.var 0)) (.imp (.neg (.eq (.var 0) zeroO)) (.all 700 (.imp (RawCanonWorm (.var 0) (.var 700)) (.neg (.eq (.var 700) .zero)))))
  have hFB : ValidIndBound F := validIndBound_imp (validIndBound_of_boundIn (isRawE0_boundIn _))
    (validIndBound_imp (validIndBound_neg (validIndBound_eq _ _)) (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_neg (validIndBound_eq _ _)))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Term.vars] at hu
    rcases hu with h1 | (h2 | h3) | ⟨h4 | (h5 | h6), hne0⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · simp at h2; exact h2
    · nomatch h3
    · rcases rawCanonWorm_freeVars _ _ u h4 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne0
    · simp at h5; exact absurd h5 hne0
    · nomatch h6
  have hFSub : ∀ t, F.subst 0 t = .imp (IsRawE0 t) (.imp (.neg (.eq t zeroO)) (.all 700 (.imp (RawCanonWorm t (.var 700)) (.neg (.eq (.var 700) .zero))))) := fun t => by
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by decide)), rawCanonWorm_subst _ _ 0 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (impI (impI (allI 700
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
          (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)))) (impI ?_))))
    let Δ0 := [RawCanonWorm (.var 0) (.var 700), .neg (.eq (.var 0) zeroO), IsRawE0 (.var 0),
      .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → z ∉ (Form.neg (.eq (.var 700) .zero)).freeVars := fun z hz => by
      intro hm; simp [Form.freeVars, Term.vars] at hm; omega
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by simp [Form.freeVars, Term.vars] at hz; omega)
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (weakHead (weakHead assumeHead))
      (botE (negE (weakHead (weakHead assumeHead)) assumeHead)) ?_
    let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    haveP hRc := rawCanonWorm_congr (to900v 0) (to900v 700) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
    refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
    · haveP hEx := rawCanonWorm_elim_cons0 (tbv 11) (tbv 700) (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT tb0 (tbv 11))) (to900v 700) (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hRc))
      refine exE_as 820 12 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega)))) (hGNF 12 (Or.inl (by omega)))
        (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP h12 : Form.and (.eq (.var 700) (consT .zero (.var 12))) (RawCanonWorm (.var 11) (.var 12)) := by
        simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
      exact negI (negE (cons_ne_zero .zero (.var 12)) (eqTrans (eqSymm (andEL (weakHead h12))) assumeHead))
    · refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
      · haveP hEx := rawCanonWorm_elim_omegaPow_pos (tbv 10) (tbv 700) (weakHead assumeHead)
          (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 700) (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead hRc)))
        refine exE_as 820 12 hEx (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (by decide)
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega))))) (hGNF 820 (Or.inr (by omega)))
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega))))) (hGNF 12 (Or.inl (by omega)))
          (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        haveP h12 : Form.and (RawCanonWorm (.var 10) (.var 12)) (IncrWorm (.var 12) (.var 700)) := by
          simpa only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide] using assumeHead
        haveP hIHE := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (a := .var 10) (fun z hz => by simp [Term.vars] at hz; omega)
          (ltRwR (.var 10) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (consO_head_lt (.var 10) (.var 11)))
        rw [hFSub] at hIHE
        haveP hIHE12 := allE 700 (.var 12) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))) (tbv 12))
          (impE (impE hIHE (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead assumeHead)))
        simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 700 by decide] at hIHE12
        haveP hNe12 := impE hIHE12 (andEL h12)
        haveP hW12 := rawCanonWorm_isWord (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (andEL h12)
        exact negI (negE (weakHead hNe12) (impE (andER (incrWorm_zero_iff (tbv 12) (tbv 700) (weakHead hW12) (andER (weakHead h12)))) assumeHead))
      · haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 700) (weakHead assumeHead) assumeHead (weakHead (weakHead hRc))
        let Δ2 := Form.neg (.eq (.var 11) zeroO) :: Form.neg (.eq (.var 10) zeroO) :: Δ1
        have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr1 z hz))
        refine exE3_820 12 13 14 hEx
          (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
          ⟨by omega, by omega, by omega⟩
          (hFr2 820 (Or.inr (by omega))) (hFr2 821 (Or.inr (by omega))) (hFr2 822 (Or.inr (by omega)))
          (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
          (hFr2 12 (Or.inl (by omega))) (hFr2 13 (Or.inl (by omega))) (hFr2 14 (Or.inl (by omega)))
          (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
          (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
          (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
          (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
        haveP hW : Form.and (RawCanonWorm (.var 10) (.var 12)) (.and (IncrWorm (.var 12) (.var 13)) (.and (RawCanonWorm (.var 11) (.var 14)) (App (.var 13) (consT .zero (.var 14)) (.var 700)))) := by
          simpa only [Form.and, Form.subst, consT_subst,
            rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
            incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
            app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
            show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
            show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
            show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
            show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
        haveP hW13 := incrWorm_isWord (tbv 12) (tbv 13)
          (rawCanonWorm_isWord (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (andEL hW)) (andEL (andER hW))
        have hFr3 : ∀ z, 15 ≤ z → z ≤ 17 → FreshInCtx z ((((Form.and (RawCanonWorm (.var 10) (.var 820)) (.and (IncrWorm (.var 820) (.var 821)) (.and (RawCanonWorm (.var 11) (.var 822)) (App (.var 821) (consT .zero (.var 822)) (.var 700))))).subst 820 (.var 12)).subst 821 (.var 13)).subst 822 (.var 14) :: Δ2) := fun z _ _ =>
          freshInCtx_cons (by
            simp only [Form.and, Form.subst, consT_subst,
              rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
              incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
              app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
              show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
              show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
              show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
              show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide]
            exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))))
            (hFr2 z (Or.inl (by omega)))
        refine isWord_cases 15 16 (by decide) (by decide) (by decide) (tbv 13) (by simp [Term.vars]) (by simp [Term.vars])
          (hFr3 15 (by omega) (by omega)) (hFr3 16 (by omega) (by omega)) (hGNF 15 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega))) hW13 ?_ ?_
        · haveP hEq := app_elim_nil (termBelow_consT tb0 (tbv 14)) (tbv 700)
            (app_congr (to900v 13) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 700) (to900 tb0) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 700)
              assumeHead (eqRefl _) (eqRefl _) (andER (andER (andER (weakHead hW)))))
          exact negI (negE (cons_ne_zero .zero (.var 14)) (eqTrans (eqSymm (weakHead hEq)) assumeHead))
        · refine exE 17
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
              (hFr3 17 (by omega) (by omega))) (hGNF 17 (Or.inl (by omega)))
            (app_elim_cons 17 (by decide) (tbv 15) (tbv 16) (termBelow_consT tb0 (tbv 14)) (tbv 700)
              (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
              (app_congr (to900v 13) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 700)
                (to900 (termBelow_consT (tbv 15) (tbv 16))) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 700)
                (andEL assumeHead) (eqRefl _) (eqRefl _) (andER (andER (andER (weakHead hW)))))) ?_
          exact negI (negE (cons_ne_zero (.var 15) (.var 17)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))
  have hCl : Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (.neg (.eq (.var 0) zeroO)) (.imp (RawCanonWorm (.var 0) (.var 1)) (.neg (.eq (.var 1) .zero))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI (impI ?_))))
    haveP h0 := allE 0 (.var 0) F (validIndBound_safe_below hFB (fun z hz => by simp [Term.vars] at hz; omega)) (ofDerives hCl0)
    rw [hFSub] at h0
    haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))) (tbv 1))
      (impE (impE h0 (weakHead (weakHead assumeHead))) (weakHead assumeHead))
    simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at h1
    exact impE h1 assumeHead
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))))) ha hM
  simp only [Form.subst, show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    isRawE0_subst (x := 0) (Or.inl (by decide)), isRawE0_subst (x := 1) (Or.inl (by decide)),
    isRawE0_subst (x := 906) (Or.inr (by decide)), isRawE0_subst (x := 907) (Or.inr (by decide)),
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)),
    Term.subst, term_subst_of_not_free a 907 M (termBelow_not_mem ha (by omega))] at hI
  exact impE (impE (impE hI hRaw) hne) hR

/-- Any CNF ordinal starting with `ω^0` has `AllZero` canonical worm. -/
theorem rawCanonWorm_cons0_allZero {Γ : List Form} {t M : Term} (ht : TermBelow 800 t) (hM : TermBelow 800 M)
    (hCNF : Prov Γ (IsCNF (consO zeroO t))) (hR : Prov Γ (RawCanonWorm (consO zeroO t) M)) :
    Prov Γ (AllZero M) := by
  let F : Form := .imp (IsCNF (consO zeroO (.var 0))) (.all 700 (.imp (RawCanonWorm (consO zeroO (.var 0)) (.var 700)) (AllZero (.var 700))))
  have hFB : ValidIndBound F := validIndBound_imp (validIndBound_of_boundIn (isCNF_boundIn _))
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_of_boundIn (allZero_boundIn _))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hu
    rcases hu with h1 | ⟨h2 | h3, hne⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ u h1; rcases (consO_vars zeroO (.var 0) u).mp this with h | h; simp [Term.vars] at h; simp [Term.vars] at h; exact h
    · rcases rawCanonWorm_freeVars _ _ u h2 with h | h
      · rcases (consO_vars zeroO (.var 0) u).mp h with h | h; simp [Term.vars] at h; simp [Term.vars] at h; exact h
      · simp [Term.vars] at h; exact absurd h hne
    · have := allZero_freeVars _ u h3; simp [Term.vars] at this; exact absurd this hne
  have hFSub : ∀ s, F.subst 0 s = .imp (IsCNF (consO zeroO s)) (.all 700 (.imp (RawCanonWorm (consO zeroO s) (.var 700)) (AllZero (.var 700)))) := fun s => by
    simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by decide)), rawCanonWorm_subst _ _ 0 (Or.inl (by decide)),
      allZero_subst _ 0 (Or.inl (by decide)), consO_subst, Term.subst, show (700 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (impI (allI 700
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))) (impI ?_)))
    let Δ0 := [RawCanonWorm (consO zeroO (.var 0)) (.var 700), IsCNF (consO zeroO (.var 0)),
      .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)))
          (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → z ∉ (AllZero (.var 700)).freeVars := fun z hz =>
      allZero_not_free (by simp [Term.vars]; omega)
    haveP hEx := rawCanonWorm_elim_cons0 (tbv 0) (tbv 700) assumeHead
    refine exE_as 820 10 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
      (hFr0 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
      (hFr0 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
      (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    haveP h10 : Form.and (.eq (.var 700) (consT .zero (.var 10))) (RawCanonWorm (.var 0) (.var 10)) := by
      simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (0 : Nat) ≠ 820 by decide] using assumeHead
    haveP hCNFt := andER (isCNF_cons_inv tb0 (tbv 0) (weakHead (weakHead assumeHead)))
    let Δ1 := (Form.and (.eq (.var 700) (consT .zero (.var 820))) (RawCanonWorm (.var 0) (.var 820))).subst 820 (.var 10) :: Δ0
    have hFr1 : ∀ z, (11 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (0 : Nat) ≠ 820 by decide]
                          exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))) (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine isRawE0_cases 11 12 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr1 y (Or.inr hy))
      (fun z hz => by have := allZero_freeVars _ z hz; simp [Term.vars] at this; omega)
      (hFr1 11 (Or.inl (by omega))) (hFr1 12 (Or.inl (by omega)))
      (hGNF 11 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (isCNF_to_raw (tbv 0) hCNFt) ?_ ?_
    · haveP h10z := rawCanonWorm_elim_zero (tbv 10) (rawCanonWorm_congr (to900v 0) (to900v 10) (to900 tb0) (to900v 10) assumeHead (eqRefl _) (andER (weakHead h10)))
      exact allZero_congr (to900 (termBelow_consT tb0 tb0)) (to900v 700)
        (eqTrans (cons_congr (eqRefl _) (eqSymm h10z)) (eqSymm (andEL (weakHead h10)))) (allZero_cons tb0 allZero_nil)
    · haveP hCC := isCNF_cons_cons_inv tb0 (tbv 11) (tbv 12)
        (isCNF_congr (termBelow_consT tb0 (tbv 0)) (termBelow_consT tb0 (termBelow_consT (tbv 11) (tbv 12)))
          (consO_congr (eqRefl _) (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      haveP h11z : Form.eq (.var 11) zeroO :=
        orE hCC (eqSymm assumeHead) (botE (negE (ltO_zero_neg (tbv 11)) assumeHead))
      haveP hCNF12 := isCNF_congr (tbv 0) (termBelow_consT tb0 (tbv 12))
        (eqTrans (andEL assumeHead) (consO_congr h11z (eqRefl _))) (weakHead hCNFt)
      haveP hR12 := rawCanonWorm_congr (to900v 0) (to900v 10) (to900 (termBelow_consT tb0 (tbv 12))) (to900v 10)
        (eqTrans (andEL assumeHead) (consO_congr h11z (eqRefl _))) (eqRefl _) (andER (weakHead h10))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (a := .var 12) (fun z hz => by simp [Term.vars] at hz; omega) (ltRwR (.var 12) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 11) (.var 12)))
      rw [hFSub] at hIH
      haveP hIH10 := allE 700 (.var 10) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allZero_boundIn _)) (tbv 10)) (impE hIH hCNF12)
      simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), allZero_subst _ 700 (Or.inl (by decide)),
        consO_subst, Term.subst, ↓reduceIte, show (12 : Nat) ≠ 700 by decide] at hIH10
      exact allZero_congr (to900 (termBelow_consT tb0 (tbv 10))) (to900v 700) (eqSymm (andEL (weakHead h10)))
        (allZero_cons (tbv 10) (impE hIH10 hR12))
  have hCl : Derives (.all 0 (.all 1 (.imp (IsCNF (consO zeroO (.var 0))) (.imp (RawCanonWorm (consO zeroO (.var 0)) (.var 1)) (AllZero (.var 1)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    haveP h0 := allE 0 (.var 0) F (validIndBound_safe_below hFB (fun z hz => by simp [Term.vars] at hz; omega)) (ofDerives hCl0)
    rw [hFSub] at h0
    haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allZero_boundIn _)) (tbv 1)) (impE h0 (weakHead assumeHead))
    simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), allZero_subst _ 700 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at h1
    exact impE h1 assumeHead
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allZero_boundIn _))) ht hM
  simp only [Form.subst, show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    isCNF_subst (x := 0) (Or.inl (by decide)), isCNF_subst (x := 1) (Or.inl (by decide)),
    isCNF_subst (x := 906) (Or.inr (by decide)), isCNF_subst (x := 907) (Or.inr (by decide)),
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)),
    allZero_subst _ 0 (Or.inl (by decide)), allZero_subst _ 1 (Or.inl (by decide)),
    allZero_subst _ 906 (Or.inr (by decide)), allZero_subst _ 907 (Or.inr (by decide)),
    consO_subst, Term.subst, term_subst_of_not_free t 907 M (termBelow_not_mem ht (by omega))] at hI
  exact impE (impE hI hCNF) hR

/-- Any CNF ordinal starting with `ω^0` is a successor ordinal. -/
theorem isCNF_cons0_isSucc {Γ : List Form} {t : Term} (ht : TermBelow 800 t)
    (hCNF : Prov Γ (IsCNF (consO zeroO t))) : Prov Γ (IsSuccO (consO zeroO t)) := by
  let F : Form := .imp (IsCNF (consO zeroO (.var 0))) (IsSuccO (consO zeroO (.var 0)))
  have hFB : AllBoundIn 800 906 F := allBoundIn_imp (isCNF_boundIn _) (isSuccO_boundIn _)
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_append] at hu
    rcases hu with h1 | h2
    · have := hornDerivable_freeVars isCNFBody_valid _ u h1; rcases (consO_vars zeroO (.var 0) u).mp this with h | h; simp [Term.vars] at h; simp [Term.vars] at h; exact h
    · have := hornDerivable_freeVars isSuccBody_valid _ u h2; rcases (consO_vars zeroO (.var 0) u).mp this with h | h; simp [Term.vars] at h; simp [Term.vars] at h; exact h
  have hFSub : ∀ s, F.subst 0 s = .imp (IsCNF (consO zeroO s)) (IsSuccO (consO zeroO s)) := fun s => by
    simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by decide)), isSuccO_subst (x := 0) (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte]
  have hCl : Derives (.all 0 F) := by
    refine strongInd1 (validIndBound_of_boundIn hFB) (impI ?_)
    haveP hCNFt := andER (isCNF_cons_inv tb0 (tbv 0) assumeHead)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))
      (fun z hz => by have := hornDerivable_freeVars isSuccBody_valid _ z hz; rcases (consO_vars zeroO (.var 0) z).mp this with h | h; simp [Term.vars] at h; simp [Term.vars] at h; omega)
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)))
      (hornDerivable_not_free isSuccBody_valid (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
      (hornDerivable_not_free isSuccBody_valid (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
      (by simp [Term.vars]) (by simp [Term.vars]) (isCNF_to_raw (tbv 0) hCNFt) ?_ ?_
    · exact isSuccO_congr (termBelow_oneO 800) (termBelow_consT tb0 (tbv 0)) (consO_congr (eqRefl _) (eqSymm assumeHead)) isSuccO_one
    · haveP hCC := isCNF_cons_cons_inv tb0 (tbv 10) (tbv 11)
        (isCNF_congr (termBelow_consT tb0 (tbv 0)) (termBelow_consT tb0 (termBelow_consT (tbv 10) (tbv 11)))
          (consO_congr (eqRefl _) (andEL assumeHead)) (weakHead assumeHead))
      haveP h10z : Form.eq (.var 10) zeroO := orE hCC (eqSymm assumeHead) (botE (negE (ltO_zero_neg (tbv 10)) assumeHead))
      haveP hIH := useIH1 (validIndBound_of_boundIn hFB) (allFreeBelow_of_only0 hF0) (weakHead (weakHead assumeHead))
        (a := .var 11) (fun z hz => by simp [Term.vars] at hz; omega) (ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11)))
      rw [hFSub] at hIH
      haveP hSt := impE hIH (isCNF_congr (tbv 0) (termBelow_consT tb0 (tbv 11))
        (eqTrans (andEL assumeHead) (consO_congr h10z (eqRefl _))) (weakHead hCNFt))
      exact isSuccO_congr (termBelow_consT tb0 (termBelow_consT tb0 (tbv 11))) (termBelow_consT tb0 (tbv 0))
        (consO_congr (eqRefl _) (eqTrans (consO_congr (eqSymm h10z) (eqRefl _)) (eqSymm (andEL assumeHead))))
        (isSuccO_cons tb0 tb0 (tbv 11) hSt)
  have hI := inst0 (Γ := Γ) hCl hFB ht
  rw [hFSub] at hI
  exact impE hI hCNF

/-- Canonical worm of any CNF limit ordinal ends with a non-zero symbol. -/
theorem rawCanonWorm_limit_endsNonZero {Γ : List Form} {a M : Term} (ha : TermBelow 800 a) (hM : TermBelow 800 M)
    (hCNF : Prov Γ (IsCNF a)) (hLim : Prov Γ (IsLimitO a)) (hR : Prov Γ (RawCanonWorm a M)) :
    Prov Γ (EndsNonZero M) := by
  let F : Form := .imp (IsCNF (.var 0)) (.imp (IsLimitO (.var 0)) (.all 700 (.imp (RawCanonWorm (.var 0) (.var 700)) (EndsNonZero (.var 700)))))
  have hFB : ValidIndBound F := validIndBound_imp (validIndBound_of_boundIn (isCNF_boundIn _))
    (validIndBound_imp (validIndBound_and (validIndBound_neg (validIndBound_eq _ _)) (validIndBound_neg (validIndBound_of_boundIn (isSuccO_boundIn _))))
      (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_of_boundIn (endsNonZero_boundIn _)))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, IsLimitO, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Term.vars] at hu
    rcases hu with h1 | ((h2 | h3) | h4) | ⟨h5 | h6, hne⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ u h1; simp [Term.vars] at this; exact this
    · simp at h2; exact h2
    · nomatch h3
    · have := hornDerivable_freeVars isSuccBody_valid _ u h4; simp [Term.vars] at this; exact this
    · rcases rawCanonWorm_freeVars _ _ u h5 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne
    · have := endsNonZero_freeVars _ u h6; simp [Term.vars] at this; exact absurd this hne
  have hFSub : ∀ s, F.subst 0 s = .imp (IsCNF s) (.imp (IsLimitO s) (.all 700 (.imp (RawCanonWorm s (.var 700)) (EndsNonZero (.var 700))))) := fun s => by
    simp only [F, IsLimitO, Form.and, Form.subst, isCNF_subst (x := 0) (Or.inl (by decide)),
      isSuccO_subst (x := 0) (Or.inl (by decide)), rawCanonWorm_subst _ _ 0 (Or.inl (by decide)),
      endsNonZero_subst _ 0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (impI (impI (allI 700
      (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars])))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))
          (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)))) (impI ?_))))
    let Δ0 := [RawCanonWorm (.var 0) (.var 700), IsLimitO (.var 0), IsCNF (.var 0),
      .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega)))
          (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
            (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → z ∉ (EndsNonZero (.var 700)).freeVars := fun z hz =>
      endsNonZero_not_free (by simp [Term.vars]; omega)
    refine isCNF_cases 10 11 12 (tbv 0) ⟨by omega, by omega, by omega⟩
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by have := endsNonZero_freeVars _ z hz; simp [Term.vars] at this; omega)
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega)), hFr0 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead (weakHead assumeHead))
      (botE (negE (andEL (weakHead (weakHead assumeHead))) assumeHead)) ?_ ?_
    · -- ω^e
      haveP hNeE : Form.neg (.eq (.var 10) zeroO) := negI (negE (andER (weakHead (weakHead (weakHead assumeHead))))
        (isSuccO_congr (termBelow_oneO 800) (tbv 0) (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead)))) isSuccO_one))
      haveP hEx := rawCanonWorm_elim_omegaPow_pos (tbv 10) (tbv 700) hNeE
        (rawCanonWorm_congr (to900v 0) (to900v 700) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 700) (andEL assumeHead) (eqRefl _) (weakHead assumeHead))
      refine exE_as 820 13 hEx (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (by decide)
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))) (hFr0 820 (Or.inr (by omega))))
        (hGNF 820 (Or.inr (by omega)))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))) (hFr0 13 (Or.inl (by omega))))
        (hGNF 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP h13 : Form.and (RawCanonWorm (.var 10) (.var 13)) (IncrWorm (.var 13) (.var 700)) := by
        simpa only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide] using assumeHead
      haveP hRaw10 := isCNF_to_raw (tbv 10) (andER (weakHead assumeHead))
      haveP hW13 := rawCanonWorm_isWord (tbv 10) (tbv 13) hRaw10 (andEL h13)
      haveP hNe13 := rawCanonWorm_ne_zero (tbv 10) (tbv 13) hRaw10 (weakHead hNeE) (andEL h13)
      haveP hNe700 : Form.neg (.eq (.var 700) .zero) := negI (negE (weakHead hNe13) (impE (andER (incrWorm_zero_iff (tbv 13) (tbv 700) (weakHead hW13) (andER (weakHead h13)))) assumeHead))
      exact endsNonZero_of_allGt0_ne_nil (tbv 700) (incrWorm_isWord (tbv 13) (tbv 700) hW13 (andER h13)) (incrWorm_allGt0 (tbv 13) (tbv 700) hW13 (andER h13)) hNe700
    · -- consO 10 (consO 11 12)
      haveP hNeE : Form.neg (.eq (.var 10) zeroO) := negI (negE (andER (weakHead (weakHead (weakHead assumeHead))))
        (isSuccO_congr (termBelow_consT tb0 (termBelow_consT (tbv 11) (tbv 12))) (tbv 0)
          (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead))))
          (isCNF_cons0_isSucc (termBelow_consT (tbv 11) (tbv 12))
            (isCNF_congr (tbv 0) (termBelow_consT tb0 (termBelow_consT (tbv 11) (tbv 12)))
              (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))) (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 10) (termBelow_consT (tbv 11) (tbv 12)) (tbv 700) hNeE (consO_ne_zero (.var 11) (.var 12))
        (rawCanonWorm_congr (to900v 0) (to900v 700) (to900 (termBelow_consT (tbv 10) (termBelow_consT (tbv 11) (tbv 12)))) (to900v 700) (andEL assumeHead) (eqRefl _) (weakHead assumeHead))
      have hFr1 : ∀ z, (13 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z (Form.and (.eq (.var 0) (consO (.var 10) (consO (.var 11) (.var 12))))
          (.and (.or (.eq (.var 10) (.var 11)) (LtO (.var 11) (.var 10))) (.and (IsCNF (.var 10)) (IsCNF (consO (.var 11) (.var 12))))) :: Δ0) := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (not_mem_freeVars_and (not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
            (not_mem_freeVars_and (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
              (hornDerivable_not_free isCNFBody_valid (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE3_820 13 14 15 hEx
        (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
        ⟨by omega, by omega, by omega⟩
        (hFr1 820 (Or.inr (by omega))) (hFr1 821 (Or.inr (by omega))) (hFr1 822 (Or.inr (by omega)))
        (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
        (hFr1 13 (Or.inl (by omega))) (hFr1 14 (Or.inl (by omega))) (hFr1 15 (Or.inl (by omega)))
        (hGNF 13 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
        (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
        (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
        (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
      haveP hW : Form.and (RawCanonWorm (.var 10) (.var 13)) (.and (IncrWorm (.var 13) (.var 14)) (.and (RawCanonWorm (consO (.var 11) (.var 12)) (.var 15)) (App (.var 14) (consT .zero (.var 15)) (.var 700)))) := by
        simpa only [Form.and, Form.subst, consO_subst, consT_subst,
          rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
          incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
          app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
          show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
          show (12 : Nat) ≠ 820 by decide, show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide,
          show (13 : Nat) ≠ 821 by decide, show (13 : Nat) ≠ 822 by decide, show (14 : Nat) ≠ 822 by decide,
          show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
          show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
      haveP hLimT : IsLimitO (consO (.var 11) (.var 12)) := andI (consO_ne_zero (.var 11) (.var 12))
        (negI (negE (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (isSuccO_congr (termBelow_consT (tbv 10) (termBelow_consT (tbv 11) (tbv 12))) (tbv 0) (eqSymm (andEL (weakHead (weakHead assumeHead))))
            (isSuccO_cons (tbv 10) (tbv 11) (tbv 12) assumeHead))))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (a := consO (.var 11) (.var 12)) (fun z hz => by rcases (consO_vars (.var 11) (.var 12) z).mp hz with h | h <;> simp [Term.vars] at h <;> omega)
        (ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12))))
      rw [hFSub] at hIH
      haveP hIH15 := allE 700 (.var 15) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (endsNonZero_boundIn _)) (tbv 15))
        (impE (impE hIH (andER (andER (andER (weakHead assumeHead))))) hLimT)
      simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), endsNonZero_subst _ 700 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 700 by decide, show (12 : Nat) ≠ 700 by decide] at hIH15
      haveP hE15 := impE hIH15 (andEL (andER (andER hW)))
      haveP hW14 := incrWorm_isWord (tbv 13) (tbv 14) (rawCanonWorm_isWord (tbv 10) (tbv 13) (isCNF_to_raw (tbv 10) (andEL (andER (andER (weakHead assumeHead))))) (andEL hW)) (andEL (andER hW))
      haveP hE015 := endsNonZero_app_right (termBelow_consT tb0 tb0) (tbv 15) (termBelow_consT tb0 (tbv 15))
        (isWord_cons tb0 tb0 isWord_nil) (app_cons tb0 tb0 (tbv 15) (tbv 15) (app_nil (tbv 15))) hE15
      exact endsNonZero_app_right (tbv 14) (termBelow_consT tb0 (tbv 15)) (tbv 700) hW14 (andER (andER (andER hW))) hE015
  have hCl : Derives (.all 0 (.all 1 (.imp (IsCNF (.var 0)) (.imp (IsLimitO (.var 0)) (.imp (RawCanonWorm (.var 0) (.var 1)) (EndsNonZero (.var 1))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI (impI ?_))))
    haveP h0 := allE 0 (.var 0) F (validIndBound_safe_below hFB (fun z hz => by simp [Term.vars] at hz; omega)) (ofDerives hCl0)
    rw [hFSub] at h0
    haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (endsNonZero_boundIn _)) (tbv 1))
      (impE (impE h0 (weakHead (weakHead assumeHead))) (weakHead assumeHead))
    simp only [Form.subst, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), endsNonZero_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at h1
    exact impE h1 assumeHead
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_neg (isSuccO_boundIn _)))
    (allBoundIn_imp (rawCanonWorm_boundIn _ _) (endsNonZero_boundIn _)))) ha hM
  simp only [IsLimitO, Form.and, Form.subst, show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    isCNF_subst (x := 0) (Or.inl (by decide)), isCNF_subst (x := 1) (Or.inl (by decide)), isCNF_subst (x := 906) (Or.inr (by decide)), isCNF_subst (x := 907) (Or.inr (by decide)),
    isSuccO_subst (x := 0) (Or.inl (by decide)), isSuccO_subst (x := 1) (Or.inl (by decide)), isSuccO_subst (x := 906) (Or.inr (by decide)), isSuccO_subst (x := 907) (Or.inr (by decide)),
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)), rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)),
    endsNonZero_subst _ 0 (Or.inl (by decide)), endsNonZero_subst _ 1 (Or.inl (by decide)), endsNonZero_subst _ 906 (Or.inr (by decide)), endsNonZero_subst _ 907 (Or.inr (by decide)),
    Term.subst, term_subst_of_not_free a 907 M (termBelow_not_mem ha (by omega))] at hI
  exact impE (impE (impE hI hCNF) hLim) hR

/-- `TauO (k + 1) a → RawCanonWorm a [k]`. -/
theorem rawCanonWorm_tau_succ {Γ : List Form} {k a : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a)
    (hT : Prov Γ (TauO (.succ k) a)) : Prov Γ (RawCanonWorm a (consT k .zero)) := by
  let F : Form := .all 700 (.imp (TauO (.succ (.var 0)) (.var 700)) (RawCanonWorm (.var 700) (consT (.var 0) .zero)))
  have hFB : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_imp (validIndBound_of_boundIn (tauO_boundIn _ _)) (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨h1 | h2, hne⟩
    · have := hornDerivable_freeVars tauBody_valid _ u h1
      rcases (pairT_vars (.succ (.var 0)) (.var 700) u).mp this with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne
    · rcases rawCanonWorm_freeVars _ _ u h2 with h | h
      · simp [Term.vars] at h; exact absurd h hne
      · rcases (pairT_vars (.var 0) .zero u).mp h with h | h; simp [Term.vars] at h; exact h; simp [Term.vars] at h
  have hFSub : ∀ t, F.subst 0 t = .all 700 (.imp (TauO (.succ t) (.var 700)) (RawCanonWorm (.var 700) (consT t .zero))) := fun t => by
    simp only [F, Form.subst, show (700 : Nat) ≠ 0 by decide, ↓reduceIte,
      tauO_subst (x := 0) (Or.inl (by decide)), rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), consT_subst, Term.subst]
  have hCl0 : Derives (.all 0 F) := by
    refine indOn (Γ := []) 0 F (freshInCtx_nil _) ?_ ?_
    · rw [hFSub]
      refine allI 700 (freshInCtx_nil _) (impI ?_)
      haveP h1 := tauO_unique (termBelow_succ tb0) (tbv 700) (termBelow_oneO 800) assumeHead (tauO_succ tb0 tb0 tauO_zero)
      exact rawCanonWorm_congr (to900 (termBelow_oneO 800)) (to900 (termBelow_consT tb0 tb0)) (to900v 700) (to900 (termBelow_consT tb0 tb0))
        (eqSymm h1) (eqRefl _) (rawCanonWorm_cons0 tb0 tb0 rawCanonWorm_zero)
    · rw [hFSub]
      refine allI 700 (freshInCtx_cons (fun hm => by have := hF0 700 hm; omega) (freshInCtx_nil _)) (impI ?_)
      let Δ0 := [TauO (.succ (.succ (.var 0))) (.var 700), F]
      have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (hornDerivable_not_free tauBody_valid (not_mem_pairT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (freshInCtx_cons (fun hm => by have := hF0 z hm; omega) (freshInCtx_nil _))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → z ∉ (RawCanonWorm (.var 700) (consT (.succ (.var 0)) .zero)).freeVars := fun z hz =>
        rawCanonWorm_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
      refine tauO_cases 10 11 (termBelow_succ (termBelow_succ (tbv 0))) (tbv 700) (by omega) (by omega) (by omega)
        (fun y hy => hFr0 y (Or.inr hy))
        (fun z hz => by rcases rawCanonWorm_freeVars _ _ z hz with h | h; simp [Term.vars] at h; omega
                        rcases (pairT_vars (.succ (.var 0)) .zero z).mp h with h | h <;> simp [Term.vars] at h; omega)
        (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
        (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        assumeHead (botE (negE (succNeZero (.succ (.var 0))) (andEL assumeHead))) ?_
      haveP h10eq := succInj (andEL assumeHead)
      haveP hT11 := tauO_congr (tbv 10) (tbv 11) (termBelow_succ (tbv 0)) (tbv 11) (eqSymm h10eq) (eqRefl _) (andER (andER assumeHead))
      haveP hIH11 := allE 700 (.var 11) _ (safe_of_boundIn_below (allBoundIn_imp (tauO_boundIn _ _) (rawCanonWorm_boundIn _ _)) (tbv 11)) (weakHead (weakHead assumeHead))
      simp only [Form.subst, tauO_subst (x := 700) (Or.inl (by decide)), rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at hIH11
      haveP hR11 := impE hIH11 hT11
      -- Show `.var 11 ≠ zeroO` via `tauO_cases` on `TauO (.succ (.var 0)) (.var 11)`
      haveP hNe11 : Form.neg (.eq (.var 11) zeroO) := negI (by
        have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z
            [Form.eq (.var 11) zeroO, Form.and (.eq (.succ (.succ (.var 0))) (.succ (.var 10))) (.and (.eq (.var 700) (omegaPowO (.var 11))) (TauO (.var 10) (.var 11))),
             TauO (.succ (.succ (.var 0))) (.var 700), F] := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])))
                (hornDerivable_not_free tauBody_valid (not_mem_pairT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
              (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h)))
        exact tauO_cases 12 13 (termBelow_succ (tbv 0)) (tbv 11) (by omega) (by omega) (by omega)
          (fun y hy => hFr1 y (Or.inr hy)) (fun _ h => nomatch h)
          (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega))) (by decide) (by decide)
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead hT11)
          (negE (succNeZero (.var 0)) (andEL assumeHead))
          (negE (consO_ne_zero (.var 13) zeroO) (eqTrans (eqSymm (andEL (andER assumeHead))) (weakHead assumeHead))))
      haveP hInc := incrWorm_cons (tbv 0) tb0 tb0 incrWorm_nil
      exact rawCanonWorm_congr (to900 (termBelow_consT (tbv 11) tb0)) (to900 (termBelow_consT (termBelow_succ (tbv 0)) tb0))
        (to900v 700) (to900 (termBelow_consT (termBelow_succ (tbv 0)) tb0)) (eqSymm (andEL (andER assumeHead))) (eqRefl _)
        (rawCanonWorm_omegaPow_pos (tbv 11) (termBelow_consT (tbv 0) tb0) (termBelow_consT (termBelow_succ (tbv 0)) tb0) hNe11 hR11 hInc)
  have hCl : Derives (.all 0 (.all 1 (.imp (TauO (.succ (.var 0)) (.var 1)) (RawCanonWorm (.var 1) (consT (.var 0) .zero))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    haveP h0 := allE 0 (.var 0) F (validIndBound_safe_below hFB (fun z hz => by simp [Term.vars] at hz; omega)) (ofDerives hCl0)
    rw [hFSub] at h0
    haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (tauO_boundIn _ _) (rawCanonWorm_boundIn _ _)) (tbv 1)) h0
    simp only [Form.subst, tauO_subst (x := 700) (Or.inl (by decide)), rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at h1
    exact impE h1 assumeHead
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (tauO_boundIn _ _) (rawCanonWorm_boundIn _ _)) hk ha
  simp only [Form.subst, show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    tauO_subst (x := 0) (Or.inl (by decide)), tauO_subst (x := 1) (Or.inl (by decide)),
    tauO_subst (x := 906) (Or.inr (by decide)), tauO_subst (x := 907) (Or.inr (by decide)),
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)),
    consT_subst, Term.subst, term_subst_of_not_free k 907 a (termBelow_not_mem hk (by omega))] at hI
  exact impE hI hT

theorem ltAddLt {Γ : List Form} {a1 b1 a2 b2 : Term}
    (h1 : Prov Γ (.lt a1 b1)) (h2 : Prov Γ (.lt a2 b2)) : Prov Γ (.lt (.add a1 a2) (.add b1 b2)) :=
  ltOfSuccLe (leRwL (.add b1 b2) (succAdd a1 a2) (addLeAdd (succLeOfLt h1) (leOfLt h2)))

theorem ltO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b s : Term) :
    (LtO a b).subst x s = LtO (a.subst x s) (b.subst x s) := by
  unfold LtO; rw [cmpO_subst hx]; rfl

theorem ltO_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (h : Prov Γ (LtO a1 b1)) : Prov Γ (LtO a2 b2) :=
  cmpO_congr ha1 hb1 tb0 ha2 hb2 tb0 ha hb (eqRefl _) h

/-- Order-preservation of `RawCanonWorm` on CNF ordinals:
    `IsCNF a → IsCNF b → LtO a b → RawCanonWorm a wa → RawCanonWorm b wb → WormLtLex wa wb`. -/
theorem rawCanonWorm_mono {Γ : List Form} {a b wa wb : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hwa : TermBelow 800 wa) (hwb : TermBelow 800 wb)
    (hCa : Prov Γ (IsCNF a)) (hCb : Prov Γ (IsCNF b)) (hLt : Prov Γ (LtO a b))
    (hRa : Prov Γ (RawCanonWorm a wa)) (hRb : Prov Γ (RawCanonWorm b wb)) :
    Prov Γ (WormLtLex wa wb) := by
  let F : Form := .imp (IsCNF (.var 0)) (.imp (IsCNF (.var 1)) (.imp (LtO (.var 0) (.var 1))
    (.all 700 (.all 701 (.imp (RawCanonWorm (.var 0) (.var 700)) (.imp (RawCanonWorm (.var 1) (.var 701)) (WormLtLex (.var 700) (.var 701))))))))
  have hFB : ValidIndBound F :=
    validIndBound_imp (validIndBound_of_boundIn (isCNF_boundIn _))
    (validIndBound_imp (validIndBound_of_boundIn (isCNF_boundIn _))
    (validIndBound_imp (validIndBound_of_boundIn (hornDerivable_boundIn cmpBody_valid _))
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _))
    (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _))
      (validIndBound_of_boundIn (wormLtLex_boundIn _ _))))))))
  have hF01 : ∀ u ∈ F.freeVars, u = 0 ∨ u = 1 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hu
    rcases hu with h1 | h2 | h3 | ⟨⟨h4 | (h5 | h6), hne1⟩, hne0⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ u h1; simp [Term.vars] at this; exact Or.inl this
    · have := hornDerivable_freeVars isCNFBody_valid _ u h2; simp [Term.vars] at this; exact Or.inr this
    · have := hornDerivable_freeVars cmpBody_valid _ u h3
      rcases (pair3T_vars (.var 0) (.var 1) .zero u).mp this with h | h | h
      · simp [Term.vars] at h; exact Or.inl h
      · simp [Term.vars] at h; exact Or.inr h
      · simp [Term.vars] at h
    · rcases rawCanonWorm_freeVars _ _ u h4 with h | h <;> simp [Term.vars] at h; exact Or.inl h; exact absurd h hne0
    · rcases rawCanonWorm_freeVars _ _ u h5 with h | h <;> simp [Term.vars] at h; exact Or.inr h; exact absurd h hne1
    · rcases wormLtLex_freeVars _ _ u h6 with h | h <;> simp [Term.vars] at h; exact absurd h hne0; exact absurd h hne1
  have hFSub : ∀ t0 t1, TermBelow 700 t0 → (((F.subst 0 (.var 790)).subst 1 (.var 791)).subst 790 t0).subst 791 t1 =
      .imp (IsCNF t0) (.imp (IsCNF t1) (.imp (LtO t0 t1)
        (.all 700 (.all 701 (.imp (RawCanonWorm t0 (.var 700)) (.imp (RawCanonWorm t1 (.var 701)) (WormLtLex (.var 700) (.var 701)))))))) := fun t0 t1 ht0 => by
    simp only [F, Form.subst,
      show (1 : Nat) ≠ 0 by decide, show (791 : Nat) ≠ 790 by decide,
      show (700 : Nat) ≠ 0 by decide, show (701 : Nat) ≠ 0 by decide,
      show (700 : Nat) ≠ 1 by decide, show (701 : Nat) ≠ 1 by decide,
      show (700 : Nat) ≠ 790 by decide, show (701 : Nat) ≠ 790 by decide,
      show (700 : Nat) ≠ 791 by decide, show (701 : Nat) ≠ 791 by decide,
      show (790 : Nat) ≠ 1 by decide, ↓reduceIte,
      isCNF_subst (x := 0) (Or.inl (by decide)), isCNF_subst (x := 1) (Or.inl (by decide)),
      isCNF_subst (x := 790) (Or.inl (by decide)), isCNF_subst (x := 791) (Or.inl (by decide)),
      ltO_subst (x := 0) (Or.inl (by decide)), ltO_subst (x := 1) (Or.inl (by decide)),
      ltO_subst (x := 790) (Or.inl (by decide)), ltO_subst (x := 791) (Or.inl (by decide)),
      rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)),
      rawCanonWorm_subst _ _ 790 (Or.inl (by decide)), rawCanonWorm_subst _ _ 791 (Or.inl (by decide)),
      wormLtLex_subst _ _ 0 (Or.inl (by decide)), wormLtLex_subst _ _ 1 (Or.inl (by decide)),
      wormLtLex_subst _ _ 790 (Or.inl (by decide)), wormLtLex_subst _ _ 791 (Or.inl (by decide)),
      Term.subst, term_subst_of_not_free t0 791 t1 (termBelow_not_mem ht0 (by omega))]
  have hInstIH : ∀ {Γ' : List Form} {t0 t1 w0 w1 : Term},
      TermBelow 700 t0 → TermBelow 700 t1 → TermBelow 700 w0 → TermBelow 700 w1 →
      Prov Γ' (.all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1))) ((F.subst 0 (.var 790)).subst 1 (.var 791))))) →
      Prov Γ' (.lt (.add t0 t1) (.add (.var 0) (.var 1))) →
      Prov Γ' (IsCNF t0) → Prov Γ' (IsCNF t1) → Prov Γ' (LtO t0 t1) →
      Prov Γ' (RawCanonWorm t0 w0) → Prov Γ' (RawCanonWorm t1 w1) → Prov Γ' (WormLtLex w0 w1) :=
    fun {Γ' t0 t1 w0 w1} ht0 ht1 hw0 hw1 hIH hSum hC0 hC1 hL hR0 hR1 => by
      have h0 := useIH2 hFB hIH ht0 ht1 hSum
      rw [hFSub t0 t1 ht0] at h0
      have hA := impE (impE (impE h0 hC0) hC1) hL
      have h1 := allE 700 w0 _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_of_boundIn (wormLtLex_boundIn _ _))))) hw0) hA
      simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, ↓reduceIte, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), wormLtLex_subst _ _ 700 (Or.inl (by decide)), Term.subst,
        term_subst_of_not_free t0 700 _ (termBelow_not_mem ht0 (by omega)),
        term_subst_of_not_free t1 700 _ (termBelow_not_mem ht1 (by omega))] at h1
      have h2 := allE 701 w1 _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _))) (termBelow_mono (by omega) hw1)) h1
      simp only [Form.subst, ↓reduceIte, rawCanonWorm_subst _ _ 701 (Or.inl (by decide)), wormLtLex_subst _ _ 701 (Or.inl (by decide)), Term.subst,
        term_subst_of_not_free t0 701 _ (termBelow_not_mem ht0 (by omega)),
        term_subst_of_not_free t1 701 _ (termBelow_not_mem ht1 (by omega)),
        term_subst_of_not_free w0 701 _ (termBelow_not_mem hw0 (by omega))] at h2
      exact impE (impE h2 hR0) hR1
  have hCl0 : Derives (.all 0 (.all 1 F)) := by
    refine strongIndSum2 hFB (allFreeBelow_of_only01 hF01) (impI (impI (impI (allI 700 ?_ (allI 701 ?_ (impI (impI ?_)))))))
    · exact freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))
          (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))
            (freshInCtx_cons (fresh_ih2_of_only01 hF01 (by decide) (by decide)) (freshInCtx_nil _))))
    · exact freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))
          (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))
            (freshInCtx_cons (fresh_ih2_of_only01 hF01 (by decide) (by decide)) (freshInCtx_nil _))))
    let Δ0 := [RawCanonWorm (.var 1) (.var 701), RawCanonWorm (.var 0) (.var 700),
      LtO (.var 0) (.var 1), IsCNF (.var 1), IsCNF (.var 0),
      .all 790 (.all 791 (.imp (.lt (.add (.var 790) (.var 791)) (.add (.var 0) (.var 1))) ((F.subst 0 (.var 790)).subst 1 (.var 791))))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 25) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
              (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
                (freshInCtx_cons (fresh_ih2_of_only01 hF01 (by omega) (by omega)) (freshInCtx_nil _))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 25) ∨ 800 ≤ z → z ∉ (WormLtLex (.var 700) (.var 701)).freeVars := fun z hz =>
      wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hGLow : AllFreeBelow 800 (WormLtLex (.var 700) (.var 701)) := fun z hz => by
      rcases wormLtLex_freeVars _ _ z hz with h | h <;> simp [Term.vars] at h <;> omega
    -- Case split on b (.var 1)
    refine isRawE0_cases 10 11 (tbv 1) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy)) hGLow (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (isCNF_to_raw (tbv 1) (weakHead (weakHead (weakHead assumeHead))))
      (botE (negE (ltO_zero_neg (tbv 0)) (ltO_congr (tbv 0) (tbv 1) (tbv 0) tb0 (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
    let Δ1 := Form.and (.eq (.var 1) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 25) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Case split on a (.var 0)
    refine isRawE0_cases 12 13 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr1 y (Or.inr hy)) hGLow (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
      (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (isCNF_to_raw (tbv 0) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
    · -- a = 0, b = consO 10 11
      haveP hWa0 := rawCanonWorm_elim_zero (tbv 700) (rawCanonWorm_congr (to900v 0) (to900v 700) (to900 tb0) (to900v 700) assumeHead (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      haveP hRawB := isCNF_to_raw (tbv 1) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hNeB : Form.neg (.eq (.var 1) zeroO) := negI (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) assumeHead))
      haveP hNeWb := rawCanonWorm_ne_zero (tbv 1) (tbv 701) hRawB hNeB (weakHead (weakHead assumeHead))
      haveP hWWb := rawCanonWorm_isWord (tbv 1) (tbv 701) hRawB (weakHead (weakHead assumeHead))
      refine isWord_cases 14 15 (by decide) (by decide) (by decide) (tbv 701) (by simp [Term.vars]) (by simp [Term.vars])
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 14 (Or.inl (by omega))))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 15 (Or.inl (by omega))))
        (hGNF 14 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega))) hWWb
        (botE (negE (weakHead hNeWb) assumeHead)) ?_
      exact wormLtLex_congr (to900 tb0) (to900 (termBelow_consT (tbv 14) (tbv 15))) (to900v 700) (to900v 701)
        (eqSymm (weakHead hWa0)) (eqSymm (andEL assumeHead)) (wormLtLex_nil_cons (tbv 14) (tbv 15))
    · -- a = consO 12 13, b = consO 10 11
      let Δ2 := Form.and (.eq (.var 0) (consO (.var 12) (.var 13))) (.and (IsRawE0 (.var 12)) (IsRawE0 (.var 13))) :: Δ1
      have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 25) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hCNF_a := isCNF_cons_inv (tbv 12) (tbv 13) (isCNF_congr (tbv 0) (termBelow_consT (tbv 12) (tbv 13)) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      haveP hCNF_b := isCNF_cons_inv (tbv 10) (tbv 11) (isCNF_congr (tbv 1) (termBelow_consT (tbv 10) (tbv 11)) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hRa_c := rawCanonWorm_congr (to900v 0) (to900v 700) (to900 (termBelow_consT (tbv 12) (tbv 13))) (to900v 700) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      haveP hRb_c := rawCanonWorm_congr (to900v 1) (to900v 701) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 701) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead assumeHead))
      haveP hLtCons := ltO_cons_elim (tbv 12) (tbv 13) (tbv 10) (tbv 11)
        (ltO_congr (tbv 0) (tbv 1) (termBelow_consT (tbv 12) (tbv 13)) (termBelow_consT (tbv 10) (tbv 11))
          (andEL assumeHead) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      refine orE hLtCons ?_ ?_
      · -- Case A: LtO 12 10
        haveP hNe10 : Form.neg (.eq (.var 10) zeroO) := negI (negE (ltO_zero_neg (tbv 12)) (ltO_congr (tbv 12) (tbv 10) (tbv 12) tb0 (eqRefl _) assumeHead (weakHead assumeHead)))
        let ΔA := LtO (.var 12) (.var 10) :: Δ2
        have hFrA : ∀ z, (14 ≤ z ∧ z ≤ 25) ∨ 800 ≤ z → FreshInCtx z ΔA := fun z hz =>
          freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)) (hFr2 z hz)
        -- Obtain we2 (14) and ue2 (15) from e2 = 10
        refine exE_as 820 14 (rawCanonWorm_total (tbv 10) (isCNF_to_raw (tbv 10) (andEL (weakHead hCNF_b)))) (rawCanonWorm_boundIn _ _) (by decide)
          (hFrA 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
          (hFrA 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
          (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hR14 : RawCanonWorm (.var 10) (.var 14) := by
          simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (10 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
        let ΔA1 := (RawCanonWorm (.var 10) (.var 820)).subst 820 (.var 14) :: ΔA
        have hFrA1 : ∀ z, (15 ≤ z ∧ z ≤ 25) ∨ 800 ≤ z → FreshInCtx z ΔA1 := fun z hz =>
          freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (10 : Nat) ≠ 820 by decide, ↓reduceIte]
                              exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFrA z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        haveP hW14 := rawCanonWorm_isWord (tbv 10) (tbv 14) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead hCNF_b)))) hR14
        refine exE 15 (hFrA1 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega))) (incrWorm_total 15 (by decide) (tbv 14) (by simp [Term.vars]) hW14) ?_
        let ΔA2 := IncrWorm (.var 14) (.var 15) :: ΔA1
        have hFrA2 : ∀ z, (16 ≤ z ∧ z ≤ 25) ∨ 800 ≤ z → FreshInCtx z ΔA2 := fun z hz =>
          freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFrA1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        haveP hW15 := incrWorm_isWord (tbv 14) (tbv 15) (weakHead hW14) assumeHead
        haveP hG15 := incrWorm_allGt0 (tbv 14) (tbv 15) (weakHead hW14) assumeHead
        haveP hNe14 := rawCanonWorm_ne_zero (tbv 10) (tbv 14) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead hCNF_b))))) (weakHead (weakHead hNe10)) (weakHead hR14)
        haveP hNe15 : Form.neg (.eq (.var 15) .zero) := negI (negE (weakHead hNe14) (impE (andER (incrWorm_zero_iff (tbv 14) (tbv 15) (weakHead (weakHead hW14)) (weakHead assumeHead))) assumeHead))
        -- Show WormLeLex 15 701 (ue2 ≤ wb)
        haveP hLeUe2Wb : WormLeLex (.var 15) (.var 701) := orE (em (.eq (.var 11) zeroO))
          (by haveP hRu := rawCanonWorm_omegaPow_pos (tbv 10) (tbv 14) (tbv 15) (weakHead (weakHead (weakHead hNe10))) (weakHead (weakHead hR14)) (weakHead assumeHead)
              haveP hEq := rawCanonWorm_unique (termBelow_consT (tbv 10) tb0) (tbv 15) (tbv 701)
                (isRawE0_cons (tbv 10) tb0 (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead hCNF_b)))))) isRawE0_zero)
                hRu (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 701) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 701)
                  (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead hRb_c)))))
              exact orIR hEq)
          (by haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 701) (weakHead (weakHead (weakHead hNe10))) assumeHead (weakHead (weakHead (weakHead (weakHead hRb_c))))
              have hFrLe : ∀ z, (16 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z (Form.neg (.eq (.var 11) zeroO) :: ΔA2) := fun z hz =>
                freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFrA2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
              have hLNF : ∀ z, (16 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → z ∉ (WormLeLex (.var 15) (.var 701)).freeVars := fun z hz =>
                not_mem_freeVars_or (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              refine exE3_820 16 17 18 hEx
                (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
                ⟨by omega, by omega, by omega⟩
                (hFrLe 820 (Or.inr (by omega))) (hFrLe 821 (Or.inr (by omega))) (hFrLe 822 (Or.inr (by omega)))
                (hLNF 820 (Or.inr (by omega))) (hLNF 821 (Or.inr (by omega))) (hLNF 822 (Or.inr (by omega)))
                (hFrLe 16 (Or.inl (by omega))) (hFrLe 17 (Or.inl (by omega))) (hFrLe 18 (Or.inl (by omega)))
                (hLNF 16 (Or.inl (by omega))) (hLNF 17 (Or.inl (by omega))) (hLNF 18 (Or.inl (by omega)))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
              haveP hW : Form.and (RawCanonWorm (.var 10) (.var 16)) (.and (IncrWorm (.var 16) (.var 17)) (.and (RawCanonWorm (.var 11) (.var 18)) (App (.var 17) (consT .zero (.var 18)) (.var 701)))) := by
                simpa only [Form.and, Form.subst, consT_subst,
                  rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                  incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                  app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                  show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                  show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                  show (16 : Nat) ≠ 821 by decide, show (16 : Nat) ≠ 822 by decide, show (17 : Nat) ≠ 822 by decide,
                  show (701 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 821 by decide, show (701 : Nat) ≠ 822 by decide,
                  show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
              haveP hEq16 := rawCanonWorm_unique (tbv 10) (tbv 14) (tbv 16) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_b))))))) (weakHead (weakHead (weakHead hR14))) (andEL hW)
              haveP hEq17 := incrWorm_unique (tbv 14) (tbv 15) (tbv 17) (weakHead (weakHead (weakHead hW14))) (weakHead (weakHead assumeHead))
                (incrWorm_congr (to900v 16) (to900v 17) (to900v 14) (to900v 17) (eqSymm hEq16) (eqRefl _) (andEL (andER hW)))
              haveP hW18 := rawCanonWorm_isWord (tbv 11) (tbv 18) (isCNF_to_raw (tbv 11) (andER (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_b))))))) (andEL (andER (andER hW)))
              exact wormLeLex_app_right (tbv 15) (termBelow_consT tb0 (tbv 18)) (tbv 701) (weakHead (weakHead hW15)) (isWord_cons tb0 (tbv 18) hW18)
                (app_congr (to900v 17) (to900 (termBelow_consT tb0 (tbv 18))) (to900v 701) (to900v 15) (to900 (termBelow_consT tb0 (tbv 18))) (to900v 701)
                  (eqSymm hEq17) (eqRefl _) (eqRefl _) (andER (andER (andER hW)))))
        -- Now prove WormLtLex 700 15 (wa < ue2), then trans with hLeUe2Wb!
        haveP hLtWaUe2 : WormLtLex (.var 700) (.var 15) := by
          have hLNF : ∀ z, (16 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → z ∉ (WormLtLex (.var 700) (.var 15)).freeVars := fun z hz =>
            wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          refine orE (em (.eq (.var 12) zeroO)) ?_ ?_
          · -- e1 = 0: wa = 0 :: wt1, ue2 = y :: ys with 0 < y
            haveP hEx1 := rawCanonWorm_elim_cons0 (tbv 13) (tbv 700)
              (rawCanonWorm_congr (to900 (termBelow_consT (tbv 12) (tbv 13))) (to900v 700) (to900 (termBelow_consT tb0 (tbv 13))) (to900v 700)
                (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead hRa_c)))))
            refine exE_as 820 16 hEx1 (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrA2 820 (Or.inr (by omega)))) (hLNF 820 (Or.inr (by omega)))
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrA2 16 (Or.inl (by omega)))) (hLNF 16 (Or.inl (by omega)))
              (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
            haveP h16 : Form.and (.eq (.var 700) (consT .zero (.var 16))) (RawCanonWorm (.var 13) (.var 16)) := by
              simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide] using assumeHead
            refine isWord_cases 17 18 (by decide) (by decide) (by decide) (tbv 15) (by simp [Term.vars]) (by simp [Term.vars])
              (freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide]
                                   exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrA2 17 (Or.inl (by omega)))))
              (freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide]
                                   exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrA2 18 (Or.inl (by omega)))))
              (hLNF 17 (Or.inl (by omega))) (hLNF 18 (Or.inl (by omega))) (weakHead (weakHead hW15))
              (botE (negE (weakHead (weakHead (weakHead hNe15))) assumeHead)) ?_
            haveP hGt := allGt_elim_cons tb0 (tbv 17) (tbv 18)
              (allGt_congr (to900 tb0) (to900v 15) (to900 tb0) (to900 (termBelow_consT (tbv 17) (tbv 18))) (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead hG15))))
            exact wormLtLex_congr (to900 (termBelow_consT tb0 (tbv 16))) (to900 (termBelow_consT (tbv 17) (tbv 18))) (to900v 700) (to900v 15)
              (eqSymm (andEL (weakHead h16))) (eqSymm (andEL assumeHead)) (wormLtLex_cons_lt tb0 (tbv 16) (tbv 17) (tbv 18) (andEL hGt))
          · -- e1 ≠ 0: get we1 (16), ue1 (17); IH gives we1 < we2, so ue1 < ue2
            let ΔA3 := Form.neg (.eq (.var 12) zeroO) :: ΔA2
            have hFrA3 : ∀ z, (16 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z ΔA3 := fun z hz =>
              freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFrA2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
            refine exE_as 820 16 (rawCanonWorm_total (tbv 12) (isCNF_to_raw (tbv 12) (andEL (weakHead (weakHead (weakHead (weakHead hCNF_a))))))) (rawCanonWorm_boundIn _ _) (by decide)
              (hFrA3 820 (Or.inr (by omega))) (hLNF 820 (Or.inr (by omega)))
              (hFrA3 16 (Or.inl (by omega))) (hLNF 16 (Or.inl (by omega)))
              (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
            haveP hR16 : RawCanonWorm (.var 12) (.var 16) := by
              simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (12 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
            let ΔA4 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 16) :: ΔA3
            have hFrA4 : ∀ z, (17 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z ΔA4 := fun z hz =>
              freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (12 : Nat) ≠ 820 by decide, ↓reduceIte]
                                  exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (hFrA3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
            haveP hW16 := rawCanonWorm_isWord (tbv 12) (tbv 16) (isCNF_to_raw (tbv 12) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_a))))))) hR16
            refine exE 17 (hFrA4 17 (Or.inl (by omega))) (hLNF 17 (Or.inl (by omega))) (incrWorm_total 17 (by decide) (tbv 16) (by simp [Term.vars]) hW16) ?_
            haveP hSumLt : Form.lt (.add (.var 12) (.var 10)) (.add (.var 0) (.var 1)) :=
              ltAddLt (ltRwR (.var 12) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (consO_head_lt (.var 12) (.var 13)))
                (ltRwR (.var 10) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) (consO_head_lt (.var 10) (.var 11)))
            haveP hLtWe := hInstIH (tbv7 12) (tbv7 10) (tbv7 16) (tbv7 14)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
              hSumLt (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_a)))))))
              (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_b)))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead hR16) (weakHead (weakHead (weakHead (weakHead hR14))))
            haveP hLtUe := incrWorm_ltLex (tbv 16) (tbv 14) (tbv 17) (tbv 15) (weakHead hW16) (weakHead (weakHead (weakHead (weakHead hW14)))) assumeHead (weakHead (weakHead (weakHead assumeHead))) hLtWe
            refine orE (em (.eq (.var 13) zeroO)) ?_ ?_
            · haveP hRu := rawCanonWorm_omegaPow_pos (tbv 12) (tbv 16) (tbv 17) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead hR16)) (weakHead assumeHead)
              haveP hEq := rawCanonWorm_unique (termBelow_consT (tbv 12) tb0) (tbv 17) (tbv 700)
                (isRawE0_cons (tbv 12) tb0 (isCNF_to_raw (tbv 12) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_a))))))))) isRawE0_zero)
                hRu (rawCanonWorm_congr (to900 (termBelow_consT (tbv 12) (tbv 13))) (to900v 700) (to900 (termBelow_consT (tbv 12) tb0)) (to900v 700)
                  (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRa_c))))))))
              exact wormLtLex_congr (to900v 17) (to900v 15) (to900v 700) (to900v 15) hEq (eqRefl _) (weakHead hLtUe)
            · haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 12) (tbv 13) (tbv 700) (weakHead (weakHead (weakHead assumeHead))) assumeHead
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRa_c)))))))
              have hFr5 : ∀ z, (18 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z (Form.neg (.eq (.var 13) zeroO) :: IncrWorm (.var 16) (.var 17) :: ΔA4) := fun z hz =>
                freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                  (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (hFrA4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h)))
              refine exE3_820 18 19 20 hEx
                (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
                ⟨by omega, by omega, by omega⟩
                (hFr5 820 (Or.inr (by omega))) (hFr5 821 (Or.inr (by omega))) (hFr5 822 (Or.inr (by omega)))
                (hLNF 820 (Or.inr (by omega))) (hLNF 821 (Or.inr (by omega))) (hLNF 822 (Or.inr (by omega)))
                (hFr5 18 (Or.inl (by omega))) (hFr5 19 (Or.inl (by omega))) (hFr5 20 (Or.inl (by omega)))
                (hLNF 18 (Or.inl (by omega))) (hLNF 19 (Or.inl (by omega))) (hLNF 20 (Or.inl (by omega)))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
                (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
              haveP hW : Form.and (RawCanonWorm (.var 12) (.var 18)) (.and (IncrWorm (.var 18) (.var 19)) (.and (RawCanonWorm (.var 13) (.var 20)) (App (.var 19) (consT .zero (.var 20)) (.var 700)))) := by
                simpa only [Form.and, Form.subst, consT_subst,
                  rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                  incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                  app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                  show (12 : Nat) ≠ 820 by decide, show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide,
                  show (13 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 821 by decide, show (13 : Nat) ≠ 822 by decide,
                  show (18 : Nat) ≠ 821 by decide, show (18 : Nat) ≠ 822 by decide, show (19 : Nat) ≠ 822 by decide,
                  show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
                  show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
              haveP hEq18 := rawCanonWorm_unique (tbv 12) (tbv 16) (tbv 18) (isCNF_to_raw (tbv 12) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_a)))))))))) (weakHead (weakHead (weakHead hR16))) (andEL hW)
              haveP hEq19 := incrWorm_unique (tbv 16) (tbv 17) (tbv 19) (weakHead (weakHead (weakHead hW16))) (weakHead (weakHead assumeHead))
                (incrWorm_congr (to900v 18) (to900v 19) (to900v 16) (to900v 19) (eqSymm hEq18) (eqRefl _) (andEL (andER hW)))
              haveP hW17 := incrWorm_isWord (tbv 16) (tbv 17) (weakHead (weakHead (weakHead hW16))) (weakHead (weakHead assumeHead))
              exact wormLtLex_append_zero_lt_of_allGt0 (tbv 17) (tbv 15) (tbv 20) (tbv 700) hW17 (weakHead (weakHead (weakHead (weakHead (weakHead hW15)))))
                (weakHead (weakHead (weakHead (weakHead (weakHead hG15))))) (weakHead (weakHead hLtUe))
                (app_congr (to900v 19) (to900 (termBelow_consT tb0 (tbv 20))) (to900v 700) (to900v 17) (to900 (termBelow_consT tb0 (tbv 20))) (to900v 700)
                  (eqSymm hEq19) (eqRefl _) (eqRefl _) (andER (andER (andER hW))))
        exact wormLtLe_trans (tbv 700) (tbv 15) (tbv 701)
          (rawCanonWorm_isWord (tbv 0) (tbv 700) (isCNF_to_raw (tbv 0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          hW15 (rawCanonWorm_isWord (tbv 1) (tbv 701) (isCNF_to_raw (tbv 1) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          hLtWaUe2 hLeUe2Wb
      · -- Case B: 12 = 10 ∧ LtO 13 11
        haveP hNe11 : Form.neg (.eq (.var 11) zeroO) := negI (negE (ltO_zero_neg (tbv 13)) (ltO_congr (tbv 13) (tbv 11) (tbv 13) tb0 (eqRefl _) assumeHead (andER (weakHead assumeHead))))
        haveP hSumLt : Form.lt (.add (.var 13) (.var 11)) (.add (.var 0) (.var 1)) :=
          ltAddLt (ltRwR (.var 13) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 12) (.var 13)))
            (ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11)))
        let ΔB := Form.and (.eq (.var 12) (.var 10)) (LtO (.var 13) (.var 11)) :: Δ2
        have hFrB : ∀ z, (14 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z ΔB := fun z hz =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))) (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
        · -- e1 = e2 = 0
          haveP h12z := eqTrans (andEL (weakHead assumeHead)) assumeHead
          haveP hExA := rawCanonWorm_elim_cons0 (tbv 13) (tbv 700)
            (rawCanonWorm_congr (to900 (termBelow_consT (tbv 12) (tbv 13))) (to900v 700) (to900 (termBelow_consT tb0 (tbv 13))) (to900v 700) (consO_congr h12z (eqRefl _)) (eqRefl _) (weakHead (weakHead hRa_c)))
          haveP hExB := rawCanonWorm_elim_cons0 (tbv 11) (tbv 701)
            (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 701) (to900 (termBelow_consT tb0 (tbv 11))) (to900v 701) (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead (weakHead hRb_c)))
          refine exE_as 820 14 hExA (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrB 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrB 14 (Or.inl (by omega)))) (hGNF 14 (Or.inl (by omega)))
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
          haveP h14 : Form.and (.eq (.var 700) (consT .zero (.var 14))) (RawCanonWorm (.var 13) (.var 14)) := by
            simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide] using assumeHead
          refine exE_as 820 15 (weakHead hExB) (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
            (freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide]
                                 exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrB 820 (Or.inr (by omega))))) (hGNF 820 (Or.inr (by omega)))
            (freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide]
                                 exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrB 15 (Or.inl (by omega))))) (hGNF 15 (Or.inl (by omega)))
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
          haveP h15 : Form.and (.eq (.var 701) (consT .zero (.var 15))) (RawCanonWorm (.var 11) (.var 15)) := by
            simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (701 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
          haveP hLtT := hInstIH (tbv7 13) (tbv7 11) (tbv7 14) (tbv7 15)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
            (weakHead (weakHead (weakHead hSumLt)))
            (andER (weakHead (weakHead (weakHead (weakHead hCNF_a))))) (andER (weakHead (weakHead (weakHead (weakHead hCNF_b)))))
            (andER (weakHead (weakHead (weakHead assumeHead)))) (andER (weakHead h14)) (andER h15)
          exact wormLtLex_congr (to900 (termBelow_consT tb0 (tbv 14))) (to900 (termBelow_consT tb0 (tbv 15))) (to900v 700) (to900v 701)
            (eqSymm (andEL (weakHead h14))) (eqSymm (andEL h15)) (wormLtLex_cons_eq tb0 (tbv 14) (tbv 15) hLtT)
        · -- e1 = e2 ≠ 0, t2 ≠ 0
          haveP hExB := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 701) assumeHead (weakHead hNe11) (weakHead (weakHead hRb_c))
          let ΔB1 := Form.neg (.eq (.var 10) zeroO) :: ΔB
          have hFrB1 : ∀ z, (14 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z ΔB1 := fun z hz =>
            freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFrB z hz)
          refine exE3_820 14 15 16 hExB
            (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
            ⟨by omega, by omega, by omega⟩
            (hFrB1 820 (Or.inr (by omega))) (hFrB1 821 (Or.inr (by omega))) (hFrB1 822 (Or.inr (by omega)))
            (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
            (hFrB1 14 (Or.inl (by omega))) (hFrB1 15 (Or.inl (by omega))) (hFrB1 16 (Or.inl (by omega)))
            (hGNF 14 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
          haveP hWB : Form.and (RawCanonWorm (.var 10) (.var 14)) (.and (IncrWorm (.var 14) (.var 15)) (.and (RawCanonWorm (.var 11) (.var 16)) (App (.var 15) (consT .zero (.var 16)) (.var 701)))) := by
            simpa only [Form.and, Form.subst, consT_subst,
              rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
              incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
              app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
              show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
              show (14 : Nat) ≠ 821 by decide, show (14 : Nat) ≠ 822 by decide, show (15 : Nat) ≠ 822 by decide,
              show (701 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 821 by decide, show (701 : Nat) ≠ 822 by decide,
              show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
          haveP hW14 := rawCanonWorm_isWord (tbv 10) (tbv 14) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead hCNF_b))))) (andEL hWB)
          haveP hW15 := incrWorm_isWord (tbv 14) (tbv 15) hW14 (andEL (andER hWB))
          haveP hNe12 : Form.neg (.eq (.var 12) zeroO) := negI (negE (weakHead (weakHead assumeHead)) (eqTrans (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) assumeHead))
          refine orE (em (.eq (.var 13) zeroO)) ?_ ?_
          · -- t1 = 0: wa = ue2, wb = ue2 ++ 0 :: wt2
            haveP hRu := rawCanonWorm_omegaPow_pos (tbv 10) (tbv 14) (tbv 15) (weakHead (weakHead assumeHead)) (andEL (weakHead hWB)) (andEL (andER (weakHead hWB)))
            haveP hEq := rawCanonWorm_unique (termBelow_consT (tbv 10) tb0) (tbv 15) (tbv 700)
              (isRawE0_cons (tbv 10) tb0 (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead hCNF_b)))))) isRawE0_zero)
              hRu (rawCanonWorm_congr (to900 (termBelow_consT (tbv 12) (tbv 13))) (to900v 700) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 700)
                (consO_congr (andEL (weakHead (weakHead (weakHead assumeHead)))) assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead hRa_c)))))
            exact wormLtLex_congr (to900v 15) (to900v 701) (to900v 700) (to900v 701) hEq (eqRefl _)
              (wormLtLex_app_left (tbv 15) tb0 (termBelow_consT tb0 (tbv 16)) (tbv 15) (tbv 701) (weakHead hW15)
                (app_nil_right (tbv 15) (weakHead hW15)) (andER (andER (andER (weakHead hWB)))) (wormLtLex_nil_cons tb0 (tbv 16)))
          · -- t1 ≠ 0: wa = ue2 ++ 0 :: wt1, wb = ue2 ++ 0 :: wt2
            haveP hExA := rawCanonWorm_elim_cons_pos_pos (tbv 12) (tbv 13) (tbv 700) (weakHead hNe12) assumeHead (weakHead (weakHead (weakHead (weakHead hRa_c))))
            have hFrB2 : ∀ z, (17 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z
                (Form.neg (.eq (.var 13) zeroO) :: ((((Form.and (RawCanonWorm (.var 10) (.var 820)) (.and (IncrWorm (.var 820) (.var 821)) (.and (RawCanonWorm (.var 11) (.var 822)) (App (.var 821) (consT .zero (.var 822)) (.var 701))))).subst 820 (.var 14)).subst 821 (.var 15)).subst 822 (.var 16)) :: ΔB1) := fun z hz =>
              freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                (freshInCtx_cons (by
                  simp only [Form.and, Form.subst, consT_subst,
                    rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                    incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                    app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                    show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                    show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                    show (14 : Nat) ≠ 821 by decide, show (14 : Nat) ≠ 822 by decide, show (15 : Nat) ≠ 822 by decide,
                    show (701 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 821 by decide, show (701 : Nat) ≠ 822 by decide,
                    show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide]
                  exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                        (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))))
                  (hFrB1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h)))
            refine exE3_820 17 18 19 hExA
              (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
              ⟨by omega, by omega, by omega⟩
              (hFrB2 820 (Or.inr (by omega))) (hFrB2 821 (Or.inr (by omega))) (hFrB2 822 (Or.inr (by omega)))
              (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
              (hFrB2 17 (Or.inl (by omega))) (hFrB2 18 (Or.inl (by omega))) (hFrB2 19 (Or.inl (by omega)))
              (hGNF 17 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega)))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
            haveP hWA : Form.and (RawCanonWorm (.var 12) (.var 17)) (.and (IncrWorm (.var 17) (.var 18)) (.and (RawCanonWorm (.var 13) (.var 19)) (App (.var 18) (consT .zero (.var 19)) (.var 700)))) := by
              simpa only [Form.and, Form.subst, consT_subst,
                rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                show (12 : Nat) ≠ 820 by decide, show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide,
                show (13 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 821 by decide, show (13 : Nat) ≠ 822 by decide,
                show (17 : Nat) ≠ 821 by decide, show (17 : Nat) ≠ 822 by decide, show (18 : Nat) ≠ 822 by decide,
                show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
                show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
            haveP hEqWe := rawCanonWorm_unique (tbv 10) (tbv 14) (tbv 17)
              (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_b)))))))
              (andEL (weakHead (weakHead hWB)))
              (rawCanonWorm_congr (to900v 12) (to900v 17) (to900v 10) (to900v 17) (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))) (eqRefl _) (andEL hWA))
            haveP hEqUe := incrWorm_unique (tbv 14) (tbv 15) (tbv 18) (weakHead (weakHead hW14)) (andEL (andER (weakHead (weakHead hWB))))
              (incrWorm_congr (to900v 17) (to900v 18) (to900v 14) (to900v 18) (eqSymm hEqWe) (eqRefl _) (andEL (andER hWA)))
            haveP hLtT := hInstIH (tbv7 13) (tbv7 11) (tbv7 19) (tbv7 16)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              (weakHead (weakHead (weakHead (weakHead hSumLt))))
              (andER (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_a)))))) (andER (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_b))))))
              (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (andER hWA))) (andEL (andER (andER (weakHead (weakHead hWB)))))
            exact wormLtLex_app_left (tbv 15) (termBelow_consT tb0 (tbv 19)) (termBelow_consT tb0 (tbv 16)) (tbv 700) (tbv 701)
              (weakHead (weakHead hW15))
              (app_congr (to900v 18) (to900 (termBelow_consT tb0 (tbv 19))) (to900v 700) (to900v 15) (to900 (termBelow_consT tb0 (tbv 19))) (to900v 700)
                (eqSymm hEqUe) (eqRefl _) (eqRefl _) (andER (andER (andER hWA))))
              (andER (andER (andER (weakHead (weakHead hWB)))))
              (wormLtLex_cons_eq tb0 (tbv 19) (tbv 16) hLtT)
  have hCl : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsCNF (.var 0)) (.imp (IsCNF (.var 1)) (.imp (LtO (.var 0) (.var 1))
      (.imp (RawCanonWorm (.var 0) (.var 2)) (.imp (RawCanonWorm (.var 1) (.var 3)) (WormLtLex (.var 2) (.var 3))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _)
      (impI (impI (impI (impI (impI ?_))))))))
    haveP h0 := allE 0 (.var 0) (.all 1 F) (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      simp only [boundVars, List.mem_cons] at hy; rcases hy with h1 | h; omega; rcases hFB 0 h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (ofDerives hCl0)
    rw [form_subst_all_ne (by decide)] at h0
    haveP h1 := allE 1 (.var 1) (F.subst 0 (.var 0)) (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      rw [boundVars_subst] at hy; rcases hFB 1 hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) h0
    rw [form_subst_self, form_subst_self] at h1
    haveP hA := impE (impE (impE h1 (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))
    haveP h2 := allE 700 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _)) (validIndBound_of_boundIn (wormLtLex_boundIn _ _))))) (fun z hz => by simp [Term.vars] at hz; omega)) hA
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, ↓reduceIte, rawCanonWorm_subst _ _ 700 (Or.inl (by decide)), wormLtLex_subst _ _ 700 (Or.inl (by decide)), Term.subst,
      show (0 : Nat) ≠ 700 by decide, show (1 : Nat) ≠ 700 by decide] at h2
    haveP h3 := allE 701 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _))) (tbv 3)) h2
    simp only [Form.subst, ↓reduceIte, rawCanonWorm_subst _ _ 701 (Or.inl (by decide)), wormLtLex_subst _ _ 701 (Or.inl (by decide)), Term.subst,
      show (0 : Nat) ≠ 701 by decide, show (1 : Nat) ≠ 701 by decide, show (2 : Nat) ≠ 701 by decide] at h3
    exact impE (impE h3 (weakHead assumeHead)) assumeHead
  have hI := inst0123 (Γ := Γ) hCl (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (hornDerivable_boundIn cmpBody_valid _)
    (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _)))))) ha hb hwa hwb
  simp only [Form.subst,
    show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
    show (906 : Nat) ≠ 1 by decide, show (906 : Nat) ≠ 2 by decide, show (906 : Nat) ≠ 3 by decide,
    show (907 : Nat) ≠ 2 by decide, show (907 : Nat) ≠ 3 by decide, show (908 : Nat) ≠ 3 by decide,
    show (907 : Nat) ≠ 906 by decide, show (908 : Nat) ≠ 906 by decide, show (909 : Nat) ≠ 906 by decide,
    show (908 : Nat) ≠ 907 by decide, show (909 : Nat) ≠ 907 by decide, show (909 : Nat) ≠ 908 by decide, ↓reduceIte,
    isCNF_subst (x := 0) (Or.inl (by decide)), isCNF_subst (x := 1) (Or.inl (by decide)), isCNF_subst (x := 2) (Or.inl (by decide)), isCNF_subst (x := 3) (Or.inl (by decide)),
    isCNF_subst (x := 906) (Or.inr (by decide)), isCNF_subst (x := 907) (Or.inr (by decide)), isCNF_subst (x := 908) (Or.inr (by decide)), isCNF_subst (x := 909) (Or.inr (by decide)),
    ltO_subst (x := 0) (Or.inl (by decide)), ltO_subst (x := 1) (Or.inl (by decide)), ltO_subst (x := 2) (Or.inl (by decide)), ltO_subst (x := 3) (Or.inl (by decide)),
    ltO_subst (x := 906) (Or.inr (by decide)), ltO_subst (x := 907) (Or.inr (by decide)), ltO_subst (x := 908) (Or.inr (by decide)), ltO_subst (x := 909) (Or.inr (by decide)),
    rawCanonWorm_subst _ _ 0 (Or.inl (by decide)), rawCanonWorm_subst _ _ 1 (Or.inl (by decide)), rawCanonWorm_subst _ _ 2 (Or.inl (by decide)), rawCanonWorm_subst _ _ 3 (Or.inl (by decide)),
    rawCanonWorm_subst _ _ 906 (Or.inr (by decide)), rawCanonWorm_subst _ _ 907 (Or.inr (by decide)), rawCanonWorm_subst _ _ 908 (Or.inr (by decide)), rawCanonWorm_subst _ _ 909 (Or.inr (by decide)),
    wormLtLex_subst _ _ 0 (Or.inl (by decide)), wormLtLex_subst _ _ 1 (Or.inl (by decide)), wormLtLex_subst _ _ 2 (Or.inl (by decide)), wormLtLex_subst _ _ 3 (Or.inl (by decide)),
    wormLtLex_subst _ _ 906 (Or.inr (by decide)), wormLtLex_subst _ _ 907 (Or.inr (by decide)), wormLtLex_subst _ _ 908 (Or.inr (by decide)), wormLtLex_subst _ _ 909 (Or.inr (by decide)),
    Term.subst,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 wa (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 909 wb (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 wa (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 909 wb (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free wa 909 wb (termBelow_not_mem hwa (by omega))] at hI
  exact impE (impE (impE (impE (impE hI hCa) hCb) hLt) hRa) hRb

/-- Every natural number is either `0` or `.succ y` (binder `820`). -/
theorem zero_or_ex_succ {Γ : List Form} (t : Term) (ht : TermBelow 800 t) :
    Prov Γ (.or (.eq t .zero) (.ex 820 (.eq t (.succ (.var 820))))) := by
  let F : Form := .or (.eq (.var 0) .zero) (.ex 820 (.eq (.var 0) (.succ (.var 820))))
  have hFB : AllBoundIn 800 906 F := allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))
  have hCl : Derives (.all 0 F) := by
    refine indOn (Γ := []) 0 F (freshInCtx_nil _) ?_ ?_
    · simp only [F, Form.or, Form.ex, Form.subst, show (820 : Nat) ≠ 0 by decide, ↓reduceIte, Term.subst]
      exact orIL (eqRefl _)
    · simp only [F, Form.or, Form.ex, Form.subst, show (820 : Nat) ≠ 0 by decide, ↓reduceIte, Term.subst]
      refine orIR (exI_below 820 (.var 0) _ (allBoundIn_eq _ _ _ _) (tbv 0) ?_)
      simp only [Form.subst, Term.subst, show (0 : Nat) ≠ 820 by decide, ↓reduceIte]
      exact eqRefl _
  have hI := inst0 (Γ := Γ) hCl hFB ht
  simpa only [F, Form.or, Form.ex, Form.subst, show (820 : Nat) ≠ 0 by decide, ↓reduceIte, Term.subst] using hI

/-- `RepZero n w → AllZero w`. -/
theorem repZero_allZero {Γ : List Form} {n w : Term} (hn : TermBelow 800 n) (hw : TermBelow 800 w)
    (h : Prov Γ (RepZero n w)) : Prov Γ (AllZero w) := by
  let F : Form := .all 700 (.imp (RepZero (.var 0) (.var 700)) (AllZero (.var 700)))
  have hFB : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_imp (validIndBound_of_boundIn (repZero_boundIn _ _)) (validIndBound_of_boundIn (allZero_boundIn _)))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨h1 | h2, hne⟩
    · rcases repZero_freeVars _ _ u h1 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hne
    · have := allZero_freeVars _ u h2; simp [Term.vars] at this; exact absurd this hne
  have hFSub : ∀ t, F.subst 0 t = .all 700 (.imp (RepZero t (.var 700)) (AllZero (.var 700))) := fun t => by
    simp only [F, Form.subst, show (700 : Nat) ≠ 0 by decide, ↓reduceIte,
      repZero_subst _ _ 0 (Or.inl (by decide)), allZero_subst _ 0 (Or.inl (by decide)), Term.subst]
  have hCl0 : Derives (.all 0 F) := by
    refine indOn (Γ := []) 0 F (freshInCtx_nil _) ?_ ?_
    · rw [hFSub]; refine allI 700 (freshInCtx_nil _) (impI ?_)
      exact allZero_congr (to900 tb0) (to900v 700) (eqSymm (repZero_elim_zero (tbv 700) assumeHead)) allZero_nil
    · rw [hFSub]; refine allI 700 (freshInCtx_cons (fun hm => by have := hF0 700 hm; omega) (freshInCtx_nil _)) (impI ?_)
      refine exE 10
        (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (fun hm => by have := hF0 10 hm; omega) (freshInCtx_nil _)))
        (allZero_not_free (by simp [Term.vars]))
        (repZero_elim_succ 10 (by decide) (tbv 0) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead) ?_
      haveP hIH := allE 700 (.var 10) _ (safe_of_boundIn_below (allBoundIn_imp (repZero_boundIn _ _) (allZero_boundIn _)) (tbv 10)) (weakHead (weakHead assumeHead))
      simp only [Form.subst, repZero_subst _ _ 700 (Or.inl (by decide)), allZero_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at hIH
      exact allZero_congr (to900 (termBelow_consT tb0 (tbv 10))) (to900v 700) (eqSymm (andEL assumeHead)) (allZero_cons (tbv 10) (impE hIH (andER assumeHead)))
  have hCl : Derives (.all 0 (.all 1 (.imp (RepZero (.var 0) (.var 1)) (AllZero (.var 1))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    haveP h0 := allE 0 (.var 0) F (validIndBound_safe_below hFB (tbv7 0)) (ofDerives hCl0)
    rw [hFSub] at h0
    haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (repZero_boundIn _ _) (allZero_boundIn _)) (tbv 1)) h0
    simp only [Form.subst, repZero_subst _ _ 700 (Or.inl (by decide)), allZero_subst _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by decide] at h1
    exact impE h1 assumeHead
  have hI := inst01 (Γ := Γ) hCl (allBoundIn_imp (repZero_boundIn _ _) (allZero_boundIn _)) hn hw
  simp only [Form.subst, show (1 : Nat) ≠ 0 by decide, show (906 : Nat) ≠ 1 by decide, ↓reduceIte,
    repZero_subst _ _ 0 (Or.inl (by decide)), repZero_subst _ _ 1 (Or.inl (by decide)),
    repZero_subst _ _ 906 (Or.inr (by decide)), repZero_subst _ _ 907 (Or.inr (by decide)),
    allZero_subst _ 0 (Or.inl (by decide)), allZero_subst _ 1 (Or.inl (by decide)),
    allZero_subst _ 906 (Or.inr (by decide)), allZero_subst _ 907 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free n 907 w (termBelow_not_mem hn (by omega))] at hI
  exact impE hI h

/-- Injectivity of `IncrWorm`: `IsWord a → IsWord b → IncrWorm a x → IncrWorm b x → a = b`. -/
theorem incrWorm_inj {Γ : List Form} {a b x : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hx : TermBelow 800 x)
    (hWa : Prov Γ (IsWord a)) (hWb : Prov Γ (IsWord b))
    (hIa : Prov Γ (IncrWorm a x)) (hIb : Prov Γ (IncrWorm b x)) : Prov Γ (.eq a b) := by
  let F (a_ b_ x_ : Term) : Form := .imp (IsWord b_) (.imp (IncrWorm a_ x_) (.imp (IncrWorm b_ x_) (.eq a_ b_)))
  have hFB : ∀ a b c, AllBoundIn 800 906 (F a b c) := fun _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_eq _ _ _ _)))
  have hFFV : ∀ a b c z, z ∈ (F a b c).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | (h4 | h5)
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · rcases incrWorm_freeVars _ _ z h2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
    · rcases incrWorm_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · exact Or.inl h4
    · exact Or.inr (Or.inl h5)
  have hFSub : ∀ a b c v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a b c).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) := fun _ _ _ v hv _ => by
    have hv9 : v < 900 ∨ 906 ≤ v := by omega
    simp only [F, Form.subst, isWord_subst _ v hv9, incrWorm_subst _ _ v hv9]
  have hR := word_ind_fn2 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI ?_))
      haveP hx0 := incrWorm_elim_nil (tbv 711) (weakHead assumeHead)
      haveP hb0 := impE (andER (incrWorm_zero_iff (tbv 710) (tbv 711) (weakHead (weakHead assumeHead)) assumeHead)) hx0
      exact eqSymm hb0)
    (by
      refine impI (impI (impI ?_))
      let Δ0 := [IncrWorm (.var 710) (.var 711), IncrWorm (consT (.var 702) (.var 703)) (.var 711), IsWord (.var 710),
        .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)]
      have hFr0 : ∀ z, 620 ≤ z → z ≤ 624 → FreshInCtx z Δ0 := fun z _ _ =>
        freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                   rcases hFFV _ _ _ z hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hGNF : ∀ z, 620 ≤ z → z ≤ 624 → z ∉ (Form.eq (consT (.var 702) (.var 703)) (.var 710)).freeVars := fun z _ _ =>
        not_mem_freeVars_eq_pair (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (incrWorm_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)) ?_
      let Δ1 := Form.and (.eq (.var 711) (consT (.succ (.var 702)) (.var 620))) (IncrWorm (.var 703) (.var 620)) :: Δ0
      have hFr1 : ∀ z, 621 ≤ z → z ≤ 624 → FreshInCtx z Δ1 := fun z _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr0 z (by omega) (by omega))
      refine isWord_cases 621 622 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
      · haveP hx0 := incrWorm_elim_nil (tbv 711) (incrWorm_congr (to900v 710) (to900v 711) (to900 tb0) (to900v 711) assumeHead (eqRefl _) (weakHead (weakHead assumeHead)))
        exact botE (negE (cons_ne_zero (.succ (.var 702)) (.var 620)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) hx0))
      · refine exE 623
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (hFr1 623 (by omega) (by omega))) (hGNF 623 (by omega) (by omega))
          (incrWorm_elim_cons 623 (by decide) (tbv 621) (tbv 622) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
            (incrWorm_congr (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 621) (tbv 622))) (to900v 711) (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))) ?_
        haveP hc := cons_inj (eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) (andEL assumeHead))
        haveP hHd := succInj (andEL hc)
        haveP hIH := inst_all_fn2 (F (.var 703)) (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv _ => by simp only [hFSub _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 622) (tbv 620) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        haveP hTl := impE (impE (impE hIH (andER (weakHead assumeHead))) (andER (weakHead (weakHead assumeHead))))
          (incrWorm_congr (to900v 622) (to900v 623) (to900v 622) (to900v 620) (eqRefl _) (eqSymm (andER hc)) (andER assumeHead))
        exact eqTrans (cons_congr hHd hTl) (eqSymm (andEL (weakHead assumeHead))))
    ha hb hx hWa
  exact impE (impE (impE hR hWb) hIa) hIb

/-- `IsWord u → AllGt c u → AllGt c v → App u v w → AllGt c w`. -/
theorem allGt_app {Γ : List Form} {c u v w : Term}
    (hc : TermBelow 800 c) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hGu : Prov Γ (AllGt c u)) (hGv : Prov Γ (AllGt c v)) (hAp : Prov Γ (App u v w)) :
    Prov Γ (AllGt c w) := by
  let F (u_ c_ v_ w_ : Term) : Form := .imp (AllGt c_ u_) (.imp (AllGt c_ v_) (.imp (App u_ v_ w_) (AllGt c_ w_)))
  have hFB : ∀ a b c d, AllBoundIn 800 906 (F a b c d) := fun _ _ _ _ =>
    allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _) (allGt_boundIn _ _)))
  have hFFV : ∀ a b c d z, z ∈ (F a b c d).freeVars → z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4
    · rcases allGt_freeVars _ _ z h1 with h | h; exact Or.inr (Or.inl h); exact Or.inl h
    · rcases allGt_freeVars _ _ z h2 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    · rcases app_freeVars _ _ _ z h3 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
    · rcases allGt_freeVars _ _ z h4 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))
  have hFSub : ∀ a b c d v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a b c d).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) := fun _ _ _ _ v hv _ => by
    have hv9 : v < 900 ∨ 906 ≤ v := by omega
    simp only [F, Form.subst, allGt_subst _ _ v hv9, app_subst _ _ _ v hv9]
  have hR := word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (impI ?_))
      exact allGt_congr (to900v 710) (to900v 711) (to900v 710) (to900v 712) (eqRefl _) (eqSymm (app_elim_nil (tbv 711) (tbv 712) assumeHead)) (weakHead assumeHead))
    (by
      refine impI (impI (impI ?_))
      refine exE 620
        (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                   rcases hFFV _ _ _ _ 620 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))))
        (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 711) (tbv 712) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead) ?_
      haveP hGc := allGt_elim_cons (tbv 710) (tbv 702) (tbv 703) (weakHead (weakHead (weakHead assumeHead)))
      haveP hIH := inst_all_fn3 (F (.var 703)) (fun _ _ _ => hFB _ _ _ _)
        (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv _ => by simp only [hFSub _ _ _ _ v (hv.imp (fun h => h.2) id), Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (tbv 620) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      haveP hG620 := impE (impE (impE hIH (andER hGc)) (weakHead (weakHead assumeHead))) (andER assumeHead)
      exact allGt_congr (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 620))) (to900v 710) (to900v 712)
        (eqRefl _) (eqSymm (andEL assumeHead)) (allGt_cons (tbv 710) (tbv 702) (tbv 620) (andEL hGc) hG620))
    hu hc hv hw hWu
  exact impE (impE (impE hR hGu) hGv) hAp

/-- Tail dominance for `RawCanonWorm`: if `IsCNF e`, `e ≠ 0`, `IsCNF (consO e t)`,
    `RawCanonWorm e we`, `IncrWorm we ue`, `B0 = ue ++ [0]`, and `RawCanonWorm t wt`,
    then `DomByStream B0 B0 wt`. -/
theorem domByStream_tail_of_le {Γ : List Form} {e t we ue B0 wt : Term}
    (he : TermBelow 800 e) (ht : TermBelow 800 t) (hwe : TermBelow 800 we)
    (hue : TermBelow 800 ue) (hB0 : TermBelow 800 B0) (hwt : TermBelow 800 wt)
    (hCe : Prov Γ (IsCNF e)) (hneE : Prov Γ (.neg (.eq e zeroO)))
    (hCet : Prov Γ (IsCNF (consO e t)))
    (hRe : Prov Γ (RawCanonWorm e we)) (hI : Prov Γ (IncrWorm we ue))
    (hApB : Prov Γ (App ue (consT .zero .zero) B0)) (hRt : Prov Γ (RawCanonWorm t wt)) :
    Prov Γ (DomByStream B0 B0 wt) := by
  let F : Form := .all 700 (.all 701 (.all 702 (.all 703 (.all 704
    (.imp (IsCNF (.var 700)) (.imp (.neg (.eq (.var 700) zeroO)) (.imp (IsCNF (consO (.var 700) (.var 0)))
    (.imp (RawCanonWorm (.var 700) (.var 701)) (.imp (IncrWorm (.var 701) (.var 702))
    (.imp (App (.var 702) (consT .zero .zero) (.var 703)) (.imp (RawCanonWorm (.var 0) (.var 704))
      (DomByStream (.var 703) (.var 703) (.var 704)))))))))))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_imp (validIndBound_of_boundIn (isCNF_boundIn _))
    (validIndBound_imp (validIndBound_neg (validIndBound_eq _ _))
    (validIndBound_imp (validIndBound_of_boundIn (isCNF_boundIn _))
    (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _))
    (validIndBound_imp (validIndBound_of_boundIn (incrWorm_boundIn _ _))
    (validIndBound_imp (validIndBound_of_boundIn (app_boundIn _ _ _))
    (validIndBound_imp (validIndBound_of_boundIn (rawCanonWorm_boundIn _ _))
      (validIndBound_of_boundIn (domByStream_boundIn _ _ _)))))))))))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq, Term.vars] at hu
    rcases hu with ⟨⟨⟨⟨⟨h1 | (h2 | h3) | h4 | h5 | h6 | h7 | h8 | h9, h4n⟩, h3n⟩, h2n⟩, h1n⟩, h0n⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ u h1; simp [Term.vars] at this; exact absurd this h0n
    · simp at h2; exact absurd h2 h0n
    · nomatch h3
    · have := hornDerivable_freeVars isCNFBody_valid _ u h4
      rcases (consO_vars (.var 700) (.var 0) u).mp this with h | h <;> simp [Term.vars] at h; exact absurd h h0n; exact h
    · rcases rawCanonWorm_freeVars _ _ u h5 with h | h <;> simp [Term.vars] at h; exact absurd h h0n; exact absurd h h1n
    · rcases incrWorm_freeVars _ _ u h6 with h | h <;> simp [Term.vars] at h; exact absurd h h1n; exact absurd h h2n
    · rcases app_freeVars _ _ _ u h7 with h | h | h
      · simp [Term.vars] at h; exact absurd h h2n
      · exact absurd h (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
      · simp [Term.vars] at h; exact absurd h h3n
    · rcases rawCanonWorm_freeVars _ _ u h8 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h h4n
    · rcases domByStream_freeVars _ _ _ u h9 with h | h | h <;> simp [Term.vars] at h
      · exact absurd h h3n
      · exact absurd h h3n
      · exact absurd h h4n
  have hFSub : ∀ s, F.subst 0 s = .all 700 (.all 701 (.all 702 (.all 703 (.all 704
      (.imp (IsCNF (.var 700)) (.imp (.neg (.eq (.var 700) zeroO)) (.imp (IsCNF (consO (.var 700) s))
      (.imp (RawCanonWorm (.var 700) (.var 701)) (.imp (IncrWorm (.var 701) (.var 702))
      (.imp (App (.var 702) (consT .zero .zero) (.var 703)) (.imp (RawCanonWorm s (.var 704))
        (DomByStream (.var 703) (.var 703) (.var 704))))))))))))) := fun s => by
    simp only [F, Form.subst,
      show (700 : Nat) ≠ 0 by decide, show (701 : Nat) ≠ 0 by decide, show (702 : Nat) ≠ 0 by decide,
      show (703 : Nat) ≠ 0 by decide, show (704 : Nat) ≠ 0 by decide, ↓reduceIte,
      isCNF_subst (x := 0) (Or.inl (by decide)), rawCanonWorm_subst _ _ 0 (Or.inl (by decide)),
      incrWorm_subst _ _ 0 (Or.inl (by decide)), app_subst _ _ _ 0 (Or.inl (by decide)),
      domByStream_subst _ _ _ 0 (Or.inl (by decide)), consO_subst, Term.subst]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 700 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 704 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (impI (impI (impI (impI (impI (impI (impI ?_))))))))))))
    let Δ0 := [RawCanonWorm (.var 0) (.var 704), App (.var 702) (consT .zero .zero) (.var 703),
      IncrWorm (.var 701) (.var 702), RawCanonWorm (.var 700) (.var 701), IsCNF (consO (.var 700) (.var 0)),
      .neg (.eq (.var 700) zeroO), IsCNF (.var 700),
      .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                  (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
                    (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ (DomByStream (.var 703) (.var 703) (.var 704)).freeVars := fun z hz =>
      domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    haveP hW701 := rawCanonWorm_isWord (tbv 700) (tbv 701) (isCNF_to_raw (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead (weakHead (weakHead assumeHead)))
    haveP hW702 := incrWorm_isWord (tbv 701) (tbv 702) hW701 (weakHead (weakHead assumeHead))
    haveP hG702 := incrWorm_allGt0 (tbv 701) (tbv 702) hW701 (weakHead (weakHead assumeHead))
    haveP hNe701 := rawCanonWorm_ne_zero (tbv 700) (tbv 701) (isCNF_to_raw (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead assumeHead)))
    haveP hNe702 : Form.neg (.eq (.var 702) .zero) := negI (negE (weakHead hNe701) (impE (andER (incrWorm_zero_iff (tbv 701) (tbv 702) (weakHead hW701) (weakHead (weakHead (weakHead assumeHead))))) assumeHead))
    haveP hW703 := app_isWord (tbv 702) (termBelow_consT tb0 tb0) (tbv 703) hW702 (isWord_cons tb0 tb0 isWord_nil) (weakHead assumeHead)
    haveP hCNFt := andER (isCNF_cons_inv (tbv 700) (tbv 0) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by rcases domByStream_freeVars _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (isCNF_to_raw (tbv 0) hCNFt) ?_ ?_
    · -- t = 0: wt = 0
      haveP hWt0 := rawCanonWorm_elim_zero (tbv 704) (rawCanonWorm_congr (to900v 0) (to900v 704) (to900 tb0) (to900v 704) assumeHead (eqRefl _) (weakHead assumeHead))
      exact domByStream_congr (to900v 703) (to900v 703) (to900 tb0) (to900v 703) (to900v 703) (to900v 704)
        (eqRefl _) (eqRefl _) (eqSymm hWt0) (domByStream_nil (tbv 703) (tbv 703))
    · -- t = consO 10 11
      let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hCNF_t := isCNF_cons_inv (tbv 10) (tbv 11) (isCNF_congr (tbv 0) (termBelow_consT (tbv 10) (tbv 11)) (andEL assumeHead) (weakHead hCNFt))
      haveP hOrd := isCNF_cons_cons_inv (tbv 700) (tbv 10) (tbv 11)
        (isCNF_congr (termBelow_consT (tbv 700) (tbv 0)) (termBelow_consT (tbv 700) (termBelow_consT (tbv 10) (tbv 11)))
          (consO_congr (eqRefl _) (andEL assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hRt_c := rawCanonWorm_congr (to900v 0) (to900v 704) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 704) (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · -- e' = 0: wt = 0 :: wr', ue = y :: ys with 0 < y, so B0 = y :: ...
        haveP hEx := rawCanonWorm_elim_cons0 (tbv 11) (tbv 704)
          (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 704) (to900 (termBelow_consT tb0 (tbv 11))) (to900v 704)
            (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hRt_c))
        refine exE_as 820 12 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (rawCanonWorm_boundIn _ _)) (by decide)
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr1 12 (Or.inl (by omega)))) (hGNF 12 (Or.inl (by omega)))
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        haveP h12 : Form.and (.eq (.var 704) (consT .zero (.var 12))) (RawCanonWorm (.var 11) (.var 12)) := by
          simpa only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (704 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
        have hFr2 : ∀ z, 13 ≤ z → z ≤ 15 → FreshInCtx z ((Form.and (.eq (.var 704) (consT .zero (.var 820))) (RawCanonWorm (.var 11) (.var 820))).subst 820 (.var 12) :: Form.eq (.var 10) zeroO :: Δ1) := fun z _ _ =>
          freshInCtx_cons (by simp only [Form.and, Form.subst, consT_subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (704 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide]
                              exact not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))) (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (hFr1 z (Or.inl (by omega))))
        refine isWord_cases 13 14 (by decide) (by decide) (by decide) (tbv 702) (by simp [Term.vars]) (by simp [Term.vars])
          (hFr2 13 (by omega) (by omega)) (hFr2 14 (by omega) (by omega)) (hGNF 13 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
          (weakHead (weakHead (weakHead hW702))) (botE (negE (weakHead (weakHead (weakHead (weakHead hNe702)))) assumeHead)) ?_
        haveP hGt := allGt_elim_cons tb0 (tbv 13) (tbv 14)
          (allGt_congr (to900 tb0) (to900v 702) (to900 tb0) (to900 (termBelow_consT (tbv 13) (tbv 14))) (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead hG702)))))
        refine exE 15 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars]))) (hFr2 15 (by omega) (by omega)))
          (hGNF 15 (Or.inl (by omega)))
          (app_elim_cons 15 (by decide) (tbv 13) (tbv 14) (termBelow_consT tb0 tb0) (tbv 703) (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
            (app_congr (to900v 702) (to900 (termBelow_consT tb0 tb0)) (to900v 703) (to900 (termBelow_consT (tbv 13) (tbv 14))) (to900 (termBelow_consT tb0 tb0)) (to900v 703)
              (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_
        exact domByStream_congr (to900v 703) (to900 (termBelow_consT (tbv 13) (tbv 15))) (to900 (termBelow_consT tb0 (tbv 12)))
          (to900v 703) (to900v 703) (to900v 704) (eqRefl _) (eqSymm (andEL assumeHead)) (eqSymm (andEL (weakHead (weakHead h12))))
          (domByStream_lt (tbv 703) (tbv 13) (tbv 15) tb0 (tbv 12) (andEL (weakHead hGt)))
      · -- e' ≠ 0: split LtO 10 700 vs 700 = 10
        let Δ2 := Form.neg (.eq (.var 10) zeroO) :: Δ1
        have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr1 z hz)
        refine orE (weakHead hOrd) ?_ ?_
        · -- 700 = 10 (e = e')
          refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
          · -- r' = 0: wt = ue, and ue ++ [0] = B0 → domByStream_of_prefix
            haveP hRu := rawCanonWorm_omegaPow_pos (tbv 700) (tbv 701) (tbv 702)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            haveP hEqWt := rawCanonWorm_unique (termBelow_consT (tbv 700) tb0) (tbv 702) (tbv 704)
              (isRawE0_cons (tbv 700) tb0 (isCNF_to_raw (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))) isRawE0_zero)
              hRu (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 704) (to900 (termBelow_consT (tbv 700) tb0)) (to900v 704)
                (consO_congr (eqSymm (weakHead assumeHead)) assumeHead) (eqRefl _) (weakHead (weakHead (weakHead hRt_c))))
            exact domByStream_congr (to900v 703) (to900v 703) (to900v 702) (to900v 703) (to900v 703) (to900v 704)
              (eqRefl _) (eqRefl _) hEqWt
              (domByStream_of_prefix (tbv 702) (termBelow_consT tb0 tb0) (tbv 703) (tbv 703)
                (weakHead (weakHead (weakHead (weakHead hW702)))) (isWord_cons tb0 tb0 isWord_nil)
                (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          · -- r' ≠ 0: wt = ue ++ 0 :: wr' = B0 ++ wr', IH on r' < t gives DomByStream B0 B0 wr', prepend_period gives DomByStream B0 B0 wt
            haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 704) (weakHead (weakHead assumeHead)) assumeHead (weakHead (weakHead (weakHead hRt_c)))
            have hFr3 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z (Form.neg (.eq (.var 11) zeroO) :: Form.eq (.var 700) (.var 10) :: Δ2) := fun z hz =>
              freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr2 z hz))
            refine exE3_820 12 13 14 hEx
              (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
              ⟨by omega, by omega, by omega⟩
              (hFr3 820 (Or.inr (by omega))) (hFr3 821 (Or.inr (by omega))) (hFr3 822 (Or.inr (by omega)))
              (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
              (hFr3 12 (Or.inl (by omega))) (hFr3 13 (Or.inl (by omega))) (hFr3 14 (Or.inl (by omega)))
              (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
              (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
            haveP hW : Form.and (RawCanonWorm (.var 10) (.var 12)) (.and (IncrWorm (.var 12) (.var 13)) (.and (RawCanonWorm (.var 11) (.var 14)) (App (.var 13) (consT .zero (.var 14)) (.var 704)))) := by
              simpa only [Form.and, Form.subst, consT_subst,
                rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
                show (704 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 821 by decide, show (704 : Nat) ≠ 822 by decide,
                show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
            haveP hEq12 := rawCanonWorm_unique (tbv 700) (tbv 701) (tbv 12)
              (isCNF_to_raw (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (rawCanonWorm_congr (to900v 10) (to900v 12) (to900v 700) (to900v 12) (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _) (andEL hW))
            haveP hEq13 := incrWorm_unique (tbv 701) (tbv 702) (tbv 13)
              (weakHead (weakHead (weakHead (weakHead (weakHead hW701)))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
              (incrWorm_congr (to900v 12) (to900v 13) (to900v 701) (to900v 13) (eqSymm hEq12) (eqRefl _) (andEL (andER hW)))
            haveP hApB0 := app_assoc_rev (tbv 702) (termBelow_consT tb0 tb0) (tbv 14) (tbv 703) (termBelow_consT tb0 (tbv 14)) (tbv 704)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
              (app_cons tb0 tb0 (tbv 14) (tbv 14) (app_nil (tbv 14)))
              (app_congr (to900v 13) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 704) (to900v 702) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 704)
                (eqSymm hEq13) (eqRefl _) (eqRefl _) (andER (andER (andER hW))))
            haveP hIH0 := useIH1 hFB (allFreeBelow_of_only0 hF0)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              (a := .var 11) (tbv7 11) (ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (consO_tail_lt (.var 10) (.var 11)))
            rw [hFSub (.var 11)] at hIH0
            -- Instantiate 700..704 to 700, 701, 702, 703, 14 (wait: 700..703 are NOT < 700, so just instantiate 700..703 to themselves via `allE` with `safe_of_not_bound`!)
            let inner (a b c d e f : Term) : Form :=
              .imp (IsCNF a) (.imp (.neg (.eq a zeroO)) (.imp (IsCNF (consO a b))
              (.imp (RawCanonWorm a c) (.imp (IncrWorm c d)
              (.imp (App d (consT .zero .zero) e) (.imp (RawCanonWorm b f)
                (DomByStream e e f)))))))
            have hBi : ∀ a b c d e f, AllBoundIn 800 906 (inner a b c d e f) := fun _ _ _ _ _ _ =>
              allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (isCNF_boundIn _)
                (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _)
                  (allBoundIn_imp (rawCanonWorm_boundIn _ _) (domByStream_boundIn _ _ _)))))))
            have hIH_step : ∀ {Γ' : List Form},
                Prov Γ' (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (inner (.var 700) (.var 11) (.var 701) (.var 702) (.var 703) (.var 704))))))) →
                Prov Γ' (inner (.var 700) (.var 11) (.var 701) (.var 702) (.var 703) (.var 14)) := fun hA => by
              have h1 := allE 700 (.var 700) _ (safe_of_not_bound fun y hy hm => by
                simp only [Term.vars, List.mem_singleton] at hm; cases hm
                change 700 ∈ 701 :: 702 :: 703 :: 704 :: boundVars (inner (.var 700) (.var 11) (.var 701) (.var 702) (.var 703) (.var 704)) at hy
                simp only [List.mem_cons] at hy
                rcases hy with h | h | h | h | h
                · omega
                · omega
                · omega
                · omega
                · have := hBi _ _ _ _ _ _ 700 h; omega) hA
              rw [form_subst_self] at h1
              have h2 := allE 701 (.var 701) _ (safe_of_not_bound fun y hy hm => by
                simp only [Term.vars, List.mem_singleton] at hm; cases hm
                change 701 ∈ 702 :: 703 :: 704 :: boundVars (inner (.var 700) (.var 11) (.var 701) (.var 702) (.var 703) (.var 704)) at hy
                simp only [List.mem_cons] at hy
                rcases hy with h | h | h | h; omega; omega; omega
                have := hBi _ _ _ _ _ _ 701 h; omega) h1
              rw [form_subst_self] at h2
              have h3 := allE 702 (.var 702) _ (safe_of_not_bound fun y hy hm => by
                simp only [Term.vars, List.mem_singleton] at hm; cases hm
                change 702 ∈ 703 :: 704 :: boundVars (inner (.var 700) (.var 11) (.var 701) (.var 702) (.var 703) (.var 704)) at hy
                simp only [List.mem_cons] at hy
                rcases hy with h | h | h; omega; omega
                have := hBi _ _ _ _ _ _ 702 h; omega) h2
              rw [form_subst_self] at h3
              have h4 := allE 703 (.var 703) _ (safe_of_not_bound fun y hy hm => by
                simp only [Term.vars, List.mem_singleton] at hm; cases hm
                change 703 ∈ 704 :: boundVars (inner (.var 700) (.var 11) (.var 701) (.var 702) (.var 703) (.var 704)) at hy
                simp only [List.mem_cons] at hy
                rcases hy with h | h; omega
                have := hBi _ _ _ _ _ _ 703 h; omega) h3
              rw [form_subst_self] at h4
              have h5 := allE 704 (.var 14) _ (safe_of_boundIn_below (hBi _ _ _ _ _ _) (tbv 14)) h4
              simpa only [inner, Form.subst, isCNF_subst (x := 704) (Or.inl (by decide)), rawCanonWorm_subst _ _ 704 (Or.inl (by decide)),
                incrWorm_subst _ _ 704 (Or.inl (by decide)), app_subst _ _ _ 704 (Or.inl (by decide)),
                domByStream_subst _ _ _ 704 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte,
                show (700 : Nat) ≠ 704 by decide, show (701 : Nat) ≠ 704 by decide, show (702 : Nat) ≠ 704 by decide,
                show (703 : Nat) ≠ 704 by decide, show (11 : Nat) ≠ 704 by decide] using h5
            haveP hCNF_700_11 := isCNF_congr (termBelow_consT (tbv 10) (tbv 11)) (termBelow_consT (tbv 700) (tbv 11))
              (consO_congr (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _))
              (isCNF_congr (tbv 0) (termBelow_consT (tbv 10) (tbv 11)) (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead (weakHead (weakHead hCNFt))))))
            haveP hD14 := impE (impE (impE (impE (impE (impE (impE (hIH_step hIH0)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
              hCNF_700_11)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
              (andEL (andER (andER hW)))
            haveP hB0ne : Form.neg (.eq (.var 703) .zero) := negI (by
              haveP hAp0 := app_congr (to900v 702) (to900 (termBelow_consT tb0 tb0)) (to900v 703) (to900v 702) (to900 (termBelow_consT tb0 tb0)) (to900 tb0)
                (eqRefl _) (eqRefl _) assumeHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
              exact isWord_cases 15 16 (by decide) (by decide) (by decide) (tbv 702) (by simp [Term.vars]) (by simp [Term.vars])
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by
                  simp only [Form.and, Form.subst, consT_subst,
                    rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                    incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                    app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                    show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                    show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                    show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
                    show (704 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 821 by decide, show (704 : Nat) ≠ 822 by decide,
                    show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide]
                  exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) (hFr3 15 (Or.inl (by omega)))))
                (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by
                  simp only [Form.and, Form.subst, consT_subst,
                    rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                    incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                    app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                    show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                    show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                    show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
                    show (704 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 821 by decide, show (704 : Nat) ≠ 822 by decide,
                    show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide]
                  exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) (hFr3 16 (Or.inl (by omega)))))
                (by decide) (by decide) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hW702))))))
                (negE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNe702))))))) assumeHead)
                (exE 17 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
                    (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (freshInCtx_cons (by
                      simp only [Form.and, Form.subst, consT_subst,
                        rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                        incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                        app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                        show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                        show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                        show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
                        show (704 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 821 by decide, show (704 : Nat) ≠ 822 by decide,
                        show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide]
                      exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) (hFr3 17 (Or.inl (by omega))))))
                  (by decide)
                  (app_elim_cons 17 (by decide) (tbv 15) (tbv 16) (termBelow_consT tb0 tb0) tb0 (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
                    (app_congr (to900v 702) (to900 (termBelow_consT tb0 tb0)) (to900 tb0) (to900 (termBelow_consT (tbv 15) (tbv 16))) (to900 (termBelow_consT tb0 tb0)) (to900 tb0)
                      (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hAp0)))
                  (negE (cons_ne_zero (.var 15) (.var 17)) (eqSymm (andEL assumeHead)))))
            exact domByStream_prepend_period (tbv 703) (tbv 14) (tbv 704) (tbv 703)
              (weakHead (weakHead (weakHead (weakHead (weakHead hW703))))) hB0ne hApB0 hD14
        · -- LtO 10 700 (e' < e): get we' (12), ue' (13), rawCanonWorm_mono + incrWorm_ltLex gives ue' < ue, then domByStream_of_ltLex!
          let ΔL := LtO (.var 10) (.var 700) :: Δ2
          have hFrL : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z ΔL := fun z hz =>
            freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)) (hFr2 z hz)
          refine exE_as 820 12 (rawCanonWorm_total (tbv 10) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead hCNF_t))))) (rawCanonWorm_boundIn _ _) (by decide)
            (hFrL 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
            (hFrL 12 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
            (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
          haveP hR12 : RawCanonWorm (.var 10) (.var 12) := by
            simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (10 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
          haveP hW12 := rawCanonWorm_isWord (tbv 10) (tbv 12) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead hCNF_t))))) hR12
          let ΔL1 := (RawCanonWorm (.var 10) (.var 820)).subst 820 (.var 12) :: ΔL
          have hFrL1 : ∀ z, (13 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z ΔL1 := fun z hz =>
            freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, show (10 : Nat) ≠ 820 by decide, ↓reduceIte]
                                exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (hFrL z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
          refine exE 13 (hFrL1 13 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega))) (incrWorm_total 13 (by decide) (tbv 12) (by simp [Term.vars]) hW12) ?_
          haveP hW13 := incrWorm_isWord (tbv 12) (tbv 13) (weakHead hW12) assumeHead
          haveP hLtWe := rawCanonWorm_mono (tbv 10) (tbv 700) (tbv 12) (tbv 701)
            (andEL (weakHead (weakHead (weakHead (weakHead hCNF_t)))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
            (weakHead (weakHead assumeHead)) (weakHead hR12)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          haveP hLtUe := incrWorm_ltLex (tbv 12) (tbv 701) (tbv 13) (tbv 702) (weakHead hW12)
            (weakHead (weakHead (weakHead (weakHead (weakHead hW701))))) assumeHead
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hLtWe
          haveP hRv : Form.or (.eq (.var 704) (.var 13)) (.ex 820 (App (.var 13) (consT .zero (.var 820)) (.var 704))) :=
            orE (em (.eq (.var 11) zeroO))
              (by haveP hRu := rawCanonWorm_omegaPow_pos (tbv 10) (tbv 12) (tbv 13) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead hR12)) (weakHead assumeHead)
                  haveP hEq := rawCanonWorm_unique (termBelow_consT (tbv 10) tb0) (tbv 704) (tbv 13)
                    (isRawE0_cons (tbv 10) tb0 (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_t))))))) isRawE0_zero)
                    (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 704) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 704)
                      (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead hRt_c)))))) hRu
                  exact orIL hEq)
              (by haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 704) (weakHead (weakHead (weakHead (weakHead assumeHead)))) assumeHead
                    (weakHead (weakHead (weakHead (weakHead (weakHead hRt_c)))))
                  have hFrL2 : ∀ z, (14 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → FreshInCtx z (Form.neg (.eq (.var 11) zeroO) :: IncrWorm (.var 12) (.var 13) :: ΔL1) := fun z hz =>
                    freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                      (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                        (hFrL1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h)))
                  have hRNF : ∀ z, (14 ≤ z ∧ z ≤ 20) ∨ 800 ≤ z → z ∉ (Form.or (.eq (.var 704) (.var 13)) (.ex 820 (App (.var 13) (consT .zero (.var 820)) (.var 704)))).freeVars := fun z hz =>
                    not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                      (by by_cases h8 : z = 820; exact not_mem_freeVars_ex (Or.inl h8)
                          exact not_mem_freeVars_ex (Or.inr (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))))
                  refine exE3_820 14 15 16 hEx
                    (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
                    ⟨by omega, by omega, by omega⟩
                    (hFrL2 820 (Or.inr (by omega))) (hFrL2 821 (Or.inr (by omega))) (hFrL2 822 (Or.inr (by omega)))
                    (hRNF 820 (Or.inr (by omega))) (hRNF 821 (Or.inr (by omega))) (hRNF 822 (Or.inr (by omega)))
                    (hFrL2 14 (Or.inl (by omega))) (hFrL2 15 (Or.inl (by omega))) (hFrL2 16 (Or.inl (by omega)))
                    (hRNF 14 (Or.inl (by omega))) (hRNF 15 (Or.inl (by omega))) (hRNF 16 (Or.inl (by omega)))
                    (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
                    (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
                    (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
                  haveP hW : Form.and (RawCanonWorm (.var 10) (.var 14)) (.and (IncrWorm (.var 14) (.var 15)) (.and (RawCanonWorm (.var 11) (.var 16)) (App (.var 15) (consT .zero (.var 16)) (.var 704)))) := by
                    simpa only [Form.and, Form.subst, consT_subst,
                      rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                      incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                      app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                      show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                      show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                      show (14 : Nat) ≠ 821 by decide, show (14 : Nat) ≠ 822 by decide, show (15 : Nat) ≠ 822 by decide,
                      show (704 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 821 by decide, show (704 : Nat) ≠ 822 by decide,
                      show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
                  haveP hEq14 := rawCanonWorm_unique (tbv 10) (tbv 12) (tbv 14) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_t)))))))) (weakHead (weakHead (weakHead hR12))) (andEL hW)
                  haveP hEq15 := incrWorm_unique (tbv 12) (tbv 13) (tbv 15) (weakHead (weakHead (weakHead hW12))) (weakHead (weakHead assumeHead))
                    (incrWorm_congr (to900v 14) (to900v 15) (to900v 12) (to900v 15) (eqSymm hEq14) (eqRefl _) (andEL (andER hW)))
                  refine orIR (exI_below 820 (.var 16) _ (app_boundIn _ _ _) (tbv 16) ?_)
                  simp only [app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide]
                  exact app_congr (to900v 15) (to900 (termBelow_consT tb0 (tbv 16))) (to900v 704) (to900v 13) (to900 (termBelow_consT tb0 (tbv 16))) (to900v 704)
                    (eqSymm hEq15) (eqRefl _) (eqRefl _) (andER (andER (andER hW))))
          exact domByStream_of_ltLex (tbv 702) (tbv 13) (tbv 703) (tbv 703) (tbv 704)
            (weakHead (weakHead (weakHead (weakHead (weakHead hW702))))) hW13
            (weakHead (weakHead (weakHead (weakHead (weakHead hG702))))) hLtUe
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hRv
  -- Instantiate closed theorem `hCl0` via `inst_closed_fn6` (variables `700, 710..714`)!
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsCNF (.var 700)) (.imp (.neg (.eq (.var 700) zeroO)) (.imp (IsCNF (consO (.var 700) (.var 710)))
      (.imp (RawCanonWorm (.var 700) (.var 711)) (.imp (IncrWorm (.var 711) (.var 712))
      (.imp (App (.var 712) (consT .zero .zero) (.var 713)) (.imp (RawCanonWorm (.var 710) (.var 714))
        (DomByStream (.var 713) (.var 713) (.var 714))))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI (impI ?_))))))))))))
    -- Instantiate `0 ↦ 710`, then `700 ↦ 700`, `701 ↦ 711`, `702 ↦ 712`, `703 ↦ 713`, `704 ↦ 714` via `allE` with `safe_of_not_bound`
    let inner2 (a b c d e f : Term) : Form :=
      .imp (IsCNF a) (.imp (.neg (.eq a zeroO)) (.imp (IsCNF (consO a b))
      (.imp (RawCanonWorm a c) (.imp (IncrWorm c d) (.imp (App d (consT .zero .zero) e) (.imp (RawCanonWorm b f) (DomByStream e e f)))))))
    have hBi : ∀ a b c d e f, AllBoundIn 800 906 (inner2 a b c d e f) := fun _ _ _ _ _ _ =>
      allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (isCNF_boundIn _)
        (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _)
          (allBoundIn_imp (rawCanonWorm_boundIn _ _) (domByStream_boundIn _ _ _)))))))
    haveP h0 := allE 0 (.var 710) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 710 ∈ 700 :: 701 :: 702 :: 703 :: 704 :: boundVars (inner2 (.var 700) (.var 0) (.var 701) (.var 702) (.var 703) (.var 704)) at hy
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h | h | h | h; omega; omega; omega; omega; omega
      have := hBi _ _ _ _ _ _ 710 h; omega) (ofDerives hCl0)
    rw [hFSub (.var 710)] at h0
    haveP h1 := allE 700 (.var 700) _ (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 701 :: 702 :: 703 :: 704 :: boundVars (inner2 (.var 700) (.var 710) (.var 701) (.var 702) (.var 703) (.var 704)) at hy
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h | h | h; omega; omega; omega; omega; have := hBi _ _ _ _ _ _ 700 h; omega) h0
    rw [form_subst_self] at h1
    haveP h2 := allE 701 (.var 711) _ (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 711 ∈ 702 :: 703 :: 704 :: boundVars (inner2 (.var 700) (.var 710) (.var 701) (.var 702) (.var 703) (.var 704)) at hy
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h | h; omega; omega; omega; have := hBi _ _ _ _ _ _ 711 h; omega) h1
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide, ↓reduceIte,
      isCNF_subst (x := 701) (Or.inl (by decide)), rawCanonWorm_subst _ _ 701 (Or.inl (by decide)),
      incrWorm_subst _ _ 701 (Or.inl (by decide)), app_subst _ _ _ 701 (Or.inl (by decide)),
      domByStream_subst _ _ _ 701 (Or.inl (by decide)), consO_subst, Term.subst,
      show (700 : Nat) ≠ 701 by decide, show (710 : Nat) ≠ 701 by decide] at h2
    haveP h3 := allE 702 (.var 712) _ (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 712 ∈ 703 :: 704 :: boundVars (inner2 (.var 700) (.var 710) (.var 711) (.var 702) (.var 703) (.var 704)) at hy
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h; omega; omega; have := hBi _ _ _ _ _ _ 712 h; omega) h2
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, ↓reduceIte,
      isCNF_subst (x := 702) (Or.inl (by decide)), rawCanonWorm_subst _ _ 702 (Or.inl (by decide)),
      incrWorm_subst _ _ 702 (Or.inl (by decide)), app_subst _ _ _ 702 (Or.inl (by decide)),
      domByStream_subst _ _ _ 702 (Or.inl (by decide)), consO_subst, Term.subst,
      show (700 : Nat) ≠ 702 by decide, show (710 : Nat) ≠ 702 by decide, show (711 : Nat) ≠ 702 by decide] at h3
    haveP h4 := allE 703 (.var 713) _ (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 713 ∈ 704 :: boundVars (inner2 (.var 700) (.var 710) (.var 711) (.var 712) (.var 703) (.var 704)) at hy
      simp only [List.mem_cons] at hy
      rcases hy with h | h; omega; have := hBi _ _ _ _ _ _ 713 h; omega) h3
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, ↓reduceIte,
      isCNF_subst (x := 703) (Or.inl (by decide)), rawCanonWorm_subst _ _ 703 (Or.inl (by decide)),
      incrWorm_subst _ _ 703 (Or.inl (by decide)), app_subst _ _ _ 703 (Or.inl (by decide)),
      domByStream_subst _ _ _ 703 (Or.inl (by decide)), consO_subst, Term.subst,
      show (700 : Nat) ≠ 703 by decide, show (710 : Nat) ≠ 703 by decide, show (711 : Nat) ≠ 703 by decide, show (712 : Nat) ≠ 703 by decide] at h4
    haveP h5 := allE 704 (.var 714) _ (safe_of_boundIn_below (hBi _ _ _ _ _ _) (tbv 714)) h4
    simp only [inner2, Form.subst, ↓reduceIte,
      isCNF_subst (x := 704) (Or.inl (by decide)), rawCanonWorm_subst _ _ 704 (Or.inl (by decide)),
      incrWorm_subst _ _ 704 (Or.inl (by decide)), app_subst _ _ _ 704 (Or.inl (by decide)),
      domByStream_subst _ _ _ 704 (Or.inl (by decide)), consO_subst, Term.subst,
      show (700 : Nat) ≠ 704 by decide, show (710 : Nat) ≠ 704 by decide, show (711 : Nat) ≠ 704 by decide,
      show (712 : Nat) ≠ 704 by decide, show (713 : Nat) ≠ 704 by decide] at h5
    exact impE (impE (impE (impE (impE (impE (impE h5
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead assumeHead)))
      (weakHead assumeHead)) assumeHead
  have hInst := inst_closed_fn6 (Γ := Γ) (fun e_ t_ we_ ue_ b0_ wt_ =>
      .imp (IsCNF e_) (.imp (.neg (.eq e_ zeroO)) (.imp (IsCNF (consO e_ t_))
      (.imp (RawCanonWorm e_ we_) (.imp (IncrWorm we_ ue_)
      (.imp (App ue_ (consT .zero .zero) b0_) (.imp (RawCanonWorm t_ wt_) (DomByStream b0_ b0_ wt_))))))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_imp (rawCanonWorm_boundIn _ _) (domByStream_boundIn _ _ _))))))))
    (fun _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [Form.subst, isCNF_subst (x := v) hv9, rawCanonWorm_subst _ _ v hv9, incrWorm_subst _ _ v hv9,
        app_subst _ _ _ v hv9, domByStream_subst _ _ _ v hv9, consO_subst, Term.subst])
    he ht hwe hue hB0 hwt hCl
  exact impE (impE (impE (impE (impE (impE (impE hInst hCe) hneE) hCet) hRe) hI) hApB) hRt

end Stair28ToHardy.WormOrdPA
