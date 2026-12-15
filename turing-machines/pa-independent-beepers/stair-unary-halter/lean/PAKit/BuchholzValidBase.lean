import PAKit.BuchholzInst
import PAKit.CNFPeel

/-!
# Buchholz Proof-Code Calculus: Core Syntax, `IsAll`, and `Valid` (`BuchholzValidBase`)

Defines the finite Buchholz proof-code calculus over closed folded NNF formulas in `BeeperPA.Spec.PA`:
- 13 `ProofCode` constructors (`pTrue`, `pOr1`, `pOr2`, `pAnd`, `pEx`, `pCut`, `pAllLeaf`,
  `pLazy`, `pInvAndL`, `pInvAndR`, `pAppAll`, `pRed`, `pElim`),
- `IsPosF` polarity predicates and `FormOk nilL` / `NegF` inversions,
- `NormLeP`, `WithinBoundP`, `StepBoundP`, `RankLt`, `RankLe`, `AddOneLt` helpers,
- `IsAll h F` (the 6-clause recursive predicate identifying ground `All` derivations),
- `BuchholzOracle` (abstract finite `AllLeaf` and `LazyLeaf` interface, independent of `ObjectCon`),
- `Valid O p h Γ α r s` (13-clause Horn predicate) and all 13 constructors.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 0. Generic List-Quantifier, Disjunction, and Tuple Helpers -/

macro "hv8"  : term => `((808 : Nat))
macro "hv9"  : term => `((809 : Nat))
macro "hv10" : term => `((810 : Nat))

private theorem consL_vars (a b : Term) (z : Nat) : z ∈ (consL a b).vars ↔ z ∈ a.vars ∨ z ∈ b.vars := by
  simp [consL, consT, pairT_vars, Term.vars]

def exList : List Nat → Form → Form
  | [], p => p
  | y :: ys, p => .ex y (exList ys p)

def substVars : List Nat → List Nat → Form → Form
  | y :: ys, v :: vs, p => substVars ys vs (p.subst y (.var v))
  | _, _, p => p

def substTerms : List Nat → List Term → Form → Form
  | y :: ys, t :: ts, p => substTerms ys ts (p.subst y t)
  | _, _, p => p

def hbExList : List Nat → HornBody → HornBody
  | [], b => b
  | y :: ys, b => .ex y (hbExList ys b)

theorem exList_eval (H : Term → Form) : ∀ ys b, (hbExList ys b).eval H = exList ys (b.eval H)
  | [], _ => rfl
  | y :: ys, b => by simp [hbExList, HornBody.eval, exList, exList_eval H ys b]

theorem hbExList_valid : ∀ (ys bound : List Nat) (b : HornBody),
    (∀ y ∈ ys, 800 ≤ y ∧ y < hornV) → ys.Nodup → (∀ y ∈ ys, y ∉ bound) →
    b.Valid (ys.reverse ++ bound) → (hbExList ys b).Valid bound
  | [], _, _, _, _, _, hb => hb
  | y :: ys, bound, b, hRng, hNd, hDisj, hb => by
    rcases List.nodup_cons.mp hNd with ⟨hyYs, hNd'⟩
    have hyR := hRng y List.mem_cons_self
    have hyB := hDisj y List.mem_cons_self
    refine ⟨hyR.1, hyR.2, hyB, hbExList_valid ys (y :: bound) b
      (fun z hz => hRng z (List.mem_cons_of_mem _ hz)) hNd'
      (fun z hz hm => by
        rcases List.mem_cons.mp hm with rfl | hmb
        · exact hyYs hz
        · exact hDisj z (List.mem_cons_of_mem _ hz) hmb) ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using hb

theorem exList_boundIn {lo hi : Nat} : ∀ (ys : List Nat) {p : Form},
    (∀ y ∈ ys, lo ≤ y ∧ y < hi) → AllBoundIn lo hi p → AllBoundIn lo hi (exList ys p)
  | [], _, _, hp => hp
  | y :: ys, _, hys, hp =>
    allBoundIn_ex (hys y List.mem_cons_self).1 (hys y List.mem_cons_self).2
      (exList_boundIn ys (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hp)

theorem exList_subst_of_not_mem {z : Nat} {s : Term} : ∀ (ys : List Nat) (p : Form),
    z ∉ ys → (exList ys p).subst z s = exList ys (p.subst z s)
  | [], _, _ => rfl
  | y :: ys, p, hz => by
    have hzy : y ≠ z := fun h => hz (h ▸ List.mem_cons_self)
    have hzs : z ∉ ys := fun h => hz (List.mem_cons_of_mem _ h)
    simp only [exList, form_subst_ex_ne hzy, exList_subst_of_not_mem ys p hzs]

theorem allFreeBelow_exList_tail {N : Nat} {y : Nat} {ys : List Nat} {p : Form}
    (h : AllFreeBelow N (exList (y :: ys) p)) {v : Nat} (hv : N ≤ v) (hy : y ∉ ys) :
    AllFreeBelow (v + 1) (exList ys (p.subst y (.var v))) := by
  have h1 := allFreeBelow_ex_subst h hv
  rwa [exList_subst_of_not_mem ys p hy] at h1

theorem exE_list_700_head {Γ : List Form} {q : Form} :
    ∀ (ys vs : List Nat) {N : Nat} {p : Form},
    ys.length = vs.length →
    (∀ y ∈ ys, 700 ≤ y ∧ y < 906) → ys.Nodup →
    (∀ v ∈ vs, N ≤ v ∧ v < 700) → vs.Pairwise (· < ·) →
    AllBoundIn 700 906 p → CtxFreeBelow N Γ → AllFreeBelow N q → AllFreeBelow N (exList ys p) →
    (CtxFreeBelow (vs.getLastD N + 1) (substVars ys vs p :: Γ) → Prov (substVars ys vs p :: Γ) q) →
    Prov (exList ys p :: Γ) q
  | [], [], N, _, _, _, _, _, _, _, hΓ, _, hp, hbody => by
    simp only [exList, substVars, List.getLastD_nil] at hbody hp ⊢
    exact hbody (ctxFreeBelow_cons (allFreeBelow_mono (by omega) hp) (ctxFreeBelow_mono (by omega) hΓ))
  | y :: ys, v :: vs, N, p, hLen, hYR, hYNd, hVR, hVPw, hBp, hΓ, hq, hp, hbody => by
    rcases List.nodup_cons.mp hYNd with ⟨hyYs, hYNd'⟩
    rcases List.pairwise_cons.mp hVPw with ⟨hvLt, hVPw'⟩
    have hyR := hYR y List.mem_cons_self
    have hvR := hVR v List.mem_cons_self
    refine exE1_700_head y v hyR.1 hvR
      (exList_boundIn ys (fun z hz => hYR z (List.mem_cons_of_mem _ hz)) hBp) hΓ hq hp fun hCtx1 => ?_
    rw [exList_subst_of_not_mem ys p hyYs] at hCtx1 ⊢
    cases ys with
    | nil =>
      cases vs with
      | nil =>
        simp only [exList, substVars, List.getLastD] at hbody hCtx1 ⊢
        exact hbody hCtx1
      | cons _ _ => simp at hLen
    | cons y2 ys2 =>
      cases vs with
      | nil => simp at hLen
      | cons v2 vs2 =>
        have hCtxMono : CtxFreeBelow (v + 1) Γ := ctxFreeBelow_mono (by omega) hΓ
        have hqMono : AllFreeBelow (v + 1) q := allFreeBelow_mono (by omega) hq
        have hp' : AllFreeBelow (v + 1) (exList (y2 :: ys2) (p.subst y (.var v))) :=
          allFreeBelow_exList_tail hp hvR.1 hyYs
        have hBp' : AllBoundIn 700 906 (p.subst y (.var v)) := fun z hz => by
          rw [boundVars_subst] at hz; exact hBp z hz
        have hLast : (v :: v2 :: vs2).getLastD N = (v2 :: vs2).getLastD (v + 1) := by
          simp [List.getLastD]
        rw [hLast] at hbody
        exact exE_list_700_head (y2 :: ys2) (v2 :: vs2) (by simpa using hLen)
          (fun z hz => hYR z (List.mem_cons_of_mem _ hz)) hYNd'
          (fun w hw => ⟨hvLt w hw, (hVR w (List.mem_cons_of_mem _ hw)).2⟩) hVPw'
          hBp' hCtxMono hqMono hp' hbody
  | [], _ :: _, _, _, hLen, _, _, _, _, _, _, _, _, _ => by simp at hLen
  | _ :: _, [], _, _, hLen, _, _, _, _, _, _, _, _, _ => by simp at hLen

theorem exI_list_b {Γ : List Form} :
    ∀ (ys : List Nat) (ts : List Term) (p : Form),
    ys.length = ts.length →
    (∀ y ∈ ys, 800 ≤ y ∧ y < 906) → ys.Nodup →
    (∀ t ∈ ts, TermBelow 800 t) →
    AllBoundIn 800 906 p →
    Prov Γ (substTerms ys ts p) → Prov Γ (exList ys p)
  | [], [], _, _, _, _, _, _, h => h
  | y :: ys, t :: ts, p, hLen, hYR, hYNd, hTR, hBp, h => by
    rcases List.nodup_cons.mp hYNd with ⟨hyYs, hYNd'⟩
    have ht : TermBelow 800 t := hTR t List.mem_cons_self
    refine exI_b y t (exList ys p)
      (exList_boundIn ys (fun z hz => hYR z (List.mem_cons_of_mem _ hz)) hBp) ht ?_
    rw [exList_subst_of_not_mem ys p hyYs]
    exact exI_list_b ys ts (p.subst y t) (by simpa using hLen)
      (fun z hz => hYR z (List.mem_cons_of_mem _ hz)) hYNd'
      (fun u hu => hTR u (List.mem_cons_of_mem _ hu))
      (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz) h
  | [], _ :: _, _, hLen, _, _, _, _, _ => by simp at hLen
  | _ :: _, [], _, hLen, _, _, _, _, _ => by simp at hLen

theorem orE13_head {Γ : List Form} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 q : Form}
    (h0 : Prov (a0 :: Γ) q) (h1 : Prov (a1 :: Γ) q) (h2 : Prov (a2 :: Γ) q)
    (h3 : Prov (a3 :: Γ) q) (h4 : Prov (a4 :: Γ) q) (h5 : Prov (a5 :: Γ) q)
    (h6 : Prov (a6 :: Γ) q) (h7 : Prov (a7 :: Γ) q) (h8 : Prov (a8 :: Γ) q)
    (h9 : Prov (a9 :: Γ) q) (h10 : Prov (a10 :: Γ) q) (h11 : Prov (a11 :: Γ) q) (h12 : Prov (a12 :: Γ) q) :
    Prov (.or a0 (.or a1 (.or a2 (.or a3 (.or a4 (.or a5 (.or a6 (.or a7 (.or a8 (.or a9 (.or a10 (.or a11 a12))))))))))) :: Γ) q :=
  orE6_head h0 h1 h2 h3 h4 (orE2_head h5 (orE7_head h6 h7 h8 h9 h10 h11 h12))

/-- Packed 6-tuple for `Valid`: `((p, h), (Γ, α), (r, s))`. -/
abbrev validTuple (p h Γ α r s : Term) : Term := pair3T (pairT p h) (pairT Γ α) (pairT r s)

theorem termBelow_validTuple {N : Nat} {p h Γ α r s : Term}
    (hp : TermBelow N p) (hh : TermBelow N h) (hG : TermBelow N Γ)
    (ha : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s) :
    TermBelow N (validTuple p h Γ α r s) :=
  termBelow_pair3T (termBelow_pairT hp hh) (termBelow_pairT hG ha) (termBelow_pairT hr hs)

theorem valid_term_validTuple {bound : List Nat} {p h Γ α r s : Term}
    (hp : ∀ x ∈ p.vars, x = hornV ∨ x ∈ bound) (hh : ∀ x ∈ h.vars, x = hornV ∨ x ∈ bound)
    (hG : ∀ x ∈ Γ.vars, x = hornV ∨ x ∈ bound) (ha : ∀ x ∈ α.vars, x = hornV ∨ x ∈ bound)
    (hr : ∀ x ∈ r.vars, x = hornV ∨ x ∈ bound) (hs : ∀ x ∈ s.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (validTuple p h Γ α r s).vars, x = hornV ∨ x ∈ bound :=
  valid_term_pair3 (valid_term_pair hp hh) (valid_term_pair hG ha) (valid_term_pair hr hs)

theorem validTuple_vars (p h Γ α r s : Term) (z : Nat) :
    z ∈ (validTuple p h Γ α r s).vars ↔
      z ∈ p.vars ∨ z ∈ h.vars ∨ z ∈ Γ.vars ∨ z ∈ α.vars ∨ z ∈ r.vars ∨ z ∈ s.vars := by
  simp only [validTuple, pairT_vars, or_assoc]

theorem validTuple_congr {Γ0 : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (hp : Prov Γ0 (.eq p1 p2)) (hh : Prov Γ0 (.eq h1 h2)) (hG : Prov Γ0 (.eq G1 G2))
    (ha : Prov Γ0 (.eq a1 a2)) (hr : Prov Γ0 (.eq r1 r2)) (hs : Prov Γ0 (.eq s1 s2)) :
    Prov Γ0 (.eq (validTuple p1 h1 G1 a1 r1 s1) (validTuple p2 h2 G2 a2 r2 s2)) :=
  pair3_congr (pair_congr hp hh) (pair_congr hG ha) (pair_congr hr hs)

theorem validTuple_inj1 {Γ0 : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (he : Prov Γ0 (.eq (validTuple p1 h1 G1 a1 r1 s1) (validTuple p2 h2 G2 a2 r2 s2))) :
    Prov Γ0 (.eq p1 p2) := pair_injL (pair_injL (pair_injL he))
theorem validTuple_inj2 {Γ0 : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (he : Prov Γ0 (.eq (validTuple p1 h1 G1 a1 r1 s1) (validTuple p2 h2 G2 a2 r2 s2))) :
    Prov Γ0 (.eq h1 h2) := pair_injR (pair_injL (pair_injL he))
theorem validTuple_inj3 {Γ0 : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (he : Prov Γ0 (.eq (validTuple p1 h1 G1 a1 r1 s1) (validTuple p2 h2 G2 a2 r2 s2))) :
    Prov Γ0 (.eq G1 G2) := pair_injL (pair_injR (pair_injL he))
theorem validTuple_inj4 {Γ0 : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (he : Prov Γ0 (.eq (validTuple p1 h1 G1 a1 r1 s1) (validTuple p2 h2 G2 a2 r2 s2))) :
    Prov Γ0 (.eq a1 a2) := pair_injR (pair_injR (pair_injL he))
theorem validTuple_inj5 {Γ0 : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (he : Prov Γ0 (.eq (validTuple p1 h1 G1 a1 r1 s1) (validTuple p2 h2 G2 a2 r2 s2))) :
    Prov Γ0 (.eq r1 r2) := pair_injL (pair_injR he)
theorem validTuple_inj6 {Γ0 : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (he : Prov Γ0 (.eq (validTuple p1 h1 G1 a1 r1 s1) (validTuple p2 h2 G2 a2 r2 s2))) :
    Prov Γ0 (.eq s1 s2) := pair_injR (pair_injR he)

/-! ## 1. `FormOk nilL`, `NegF`, and Positive Polarity (`IsPosF`) Helpers -/

theorem formOk_nil_bin_inv (k : Nat) (hk : k = 6 ∨ k = 7) {Γ : List Form} {a b : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (FormOk nilL (tagT k (pairT a b)))) :
    Prov Γ (.and (FormOk nilL a) (FormOk nilL b)) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (FormOk nilL (tagT k (pairT (.var 0) (.var 1))))
      (.and (FormOk nilL (.var 0)) (FormOk nilL (.var 1)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    have hCtx : CtxFreeBelow 2 [FormOk nilL (tagT k (pairT (.var 0) (.var 1)))] :=
      ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 2)
        (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))))
        (ctxFreeBelow_nil 2)
    have hG : AllFreeBelow 2 (.and (FormOk nilL (.var 0)) (FormOk nilL (.var 1))) :=
      allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 2) (termBelow_var (x := 0) (by omega))))
        (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 2) (termBelow_var (x := 1) (by omega))))
    have hC := allFreeBelow_closedFormCases (termBelow_tagT k (termBelow_pairT (termBelow_var (N := 2) (x := 0) (by omega)) (termBelow_var (N := 2) (x := 1) (by omega))))
    have hKill2 : ∀ (m : Nat), k ≠ m → ∀ (p : Form), AllBoundIn 800 906 p →
        AllFreeBelow 2 (.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1)))) p))) →
        Prov [.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1)))) p)),
          FormOk nilL (tagT k (pairT (.var 0) (.var 1)))] (.and (FormOk nilL (.var 0)) (FormOk nilL (.var 1))) := fun m hne p hBp hF => by
      refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) hBp) (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_mono (by omega) hF) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact tag_contra hne (andEL assumeHead)
    have hMatch : ∀ (m : Nat), k = m →
        AllFreeBelow 2 (.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1))))
          (.and (FormOk nilL (.var fb0)) (FormOk nilL (.var fb1)))))) →
        Prov [.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1))))
          (.and (FormOk nilL (.var fb0)) (FormOk nilL (.var fb1))))),
          FormOk nilL (tagT k (pairT (.var 0) (.var 1)))] (.and (FormOk nilL (.var 0)) (FormOk nilL (.var 1))) := fun m heq hF => by
      subst heq
      refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG) (allFreeBelow_mono (by omega) hF) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact andI
        (formOk_congr (termBelow_zero 800) (tbV8 10) (termBelow_zero 800) (tbV8 0) (eqRefl _) (eqSymm (pair_injL (tag_inj (andEL assumeHead)))) (andEL (andER assumeHead)))
        (formOk_congr (termBelow_zero 800) (tbV8 11) (termBelow_zero 800) (tbV8 1) (eqRefl _) (eqSymm (pair_injR (tag_inj (andEL assumeHead)))) (andER (andER assumeHead)))
    refine impE (impI (orE6_head
      (tag_contra (by omega) assumeHead)
      (tag_contra (by omega) assumeHead)
      (by rcases hk with rfl | rfl
          · exact hMatch 6 rfl (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hC)))
          · exact hKill2 6 (by omega) _ (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hC))))
      (by rcases hk with rfl | rfl
          · exact hKill2 7 (by omega) _ (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC))))
          · exact hMatch 7 rfl (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC)))))
      (hKill2 8 (by omega) _ (formOk_boundIn _ _) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC))))))
      (hKill2 9 (by omega) _ (formOk_boundIn _ _) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC))))))))
      (formOk_nil_cases (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) assumeHead)
  have hi := inst01 (Γ := Γ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _))) ha hb
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem formOk_nil_q_inv (k : Nat) (hk : k = 8 ∨ k = 9) {Γ : List Form} {x a : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (h : Prov Γ (FormOk nilL (tagT k (pairT x a)))) :
    Prov Γ (FormOk (consL x nilL) a) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (FormOk nilL (tagT k (pairT (.var 0) (.var 1))))
      (FormOk (consL (.var 0) nilL) (.var 1))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    have hCtx : CtxFreeBelow 2 [FormOk nilL (tagT k (pairT (.var 0) (.var 1)))] :=
      ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 2)
        (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))))
        (ctxFreeBelow_nil 2)
    have hG : AllFreeBelow 2 (FormOk (consL (.var 0) nilL) (.var 1)) :=
      allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_consL (termBelow_var (x := 0) (by omega)) (termBelow_zero 2)) (termBelow_var (x := 1) (by omega)))
    have hC := allFreeBelow_closedFormCases (termBelow_tagT k (termBelow_pairT (termBelow_var (N := 2) (x := 0) (by omega)) (termBelow_var (N := 2) (x := 1) (by omega))))
    have hKill2 : ∀ (m : Nat), k ≠ m → ∀ (p : Form), AllBoundIn 800 906 p →
        AllFreeBelow 2 (.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1)))) p))) →
        Prov [.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1)))) p)),
          FormOk nilL (tagT k (pairT (.var 0) (.var 1)))] (FormOk (consL (.var 0) nilL) (.var 1)) := fun m hne p hBp hF => by
      refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) hBp) (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_mono (by omega) hF) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact tag_contra hne (andEL assumeHead)
    have hMatch : ∀ (m : Nat), k = m →
        AllFreeBelow 2 (.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1))))
          (FormOk (consL (.var fb0) nilL) (.var fb1))))) →
        Prov [.ex fb0 (.ex fb1 (.and (.eq (tagT k (pairT (.var 0) (.var 1))) (tagT m (pairT (.var fb0) (.var fb1))))
          (FormOk (consL (.var fb0) nilL) (.var fb1)))),
          FormOk nilL (tagT k (pairT (.var 0) (.var 1)))] (FormOk (consL (.var 0) nilL) (.var 1)) := fun m heq hF => by
      subst heq
      refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG) (allFreeBelow_mono (by omega) hF) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact formOk_congr (termBelow_consL (tbV8 10) (termBelow_zero 800)) (tbV8 11) (termBelow_consL (tbV8 0) (termBelow_zero 800)) (tbV8 1)
        (cons_congr (eqSymm (pair_injL (tag_inj (andEL assumeHead)))) (eqRefl _))
        (eqSymm (pair_injR (tag_inj (andEL assumeHead)))) (andER assumeHead)
    refine impE (impI (orE6_head
      (tag_contra (by omega) assumeHead)
      (tag_contra (by omega) assumeHead)
      (hKill2 6 (by omega) _ (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hC))))
      (hKill2 7 (by omega) _ (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC)))))
      (by rcases hk with rfl | rfl
          · exact hMatch 8 rfl (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC)))))
          · exact hKill2 8 (by omega) _ (formOk_boundIn _ _) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC))))))
      (by rcases hk with rfl | rfl
          · exact hKill2 9 (by omega) _ (formOk_boundIn _ _) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC)))))
          · exact hMatch 9 rfl (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC))))))))
      (formOk_nil_cases (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) assumeHead)
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (formOk_boundIn _ _) (formOk_boundIn _ _)) hx ha
  simp only [Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free x 907 a (termBelow_not_mem hx (by omega))] at hi
  exact impE hi h

theorem negF_and_inv {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hok : Prov Γ (FormOk nilL (andF a b))) (hn : Prov Γ (NegF (andF a b) c)) :
    Prov Γ (.ex fb0 (.ex fb1 (.and (.eq c (orF (.var fb0) (.var fb1))) (.and (NegF a (.var fb0)) (NegF b (.var fb1)))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FormOk nilL (andF (.var 0) (.var 1))) (.imp (NegF (andF (.var 0) (.var 1)) (.var 2))
      (.ex fb0 (.ex fb1 (.and (.eq (.var 2) (orF (.var fb0) (.var fb1))) (.and (NegF (.var 0) (.var fb0)) (NegF (.var 1) (.var fb1))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hokAB : Prov [NegF (andF (.var 0) (.var 1)) (.var 2), FormOk nilL (andF (.var 0) (.var 1))] (.and (FormOk nilL (.var 0)) (FormOk nilL (.var 1))) :=
      formOk_nil_bin_inv 6 (Or.inl rfl) (tbV8 0) (tbV8 1) (weakHead assumeHead)
    have hCtx3 : CtxFreeBelow 3 [NegF (andF (.var 0) (.var 1)) (.var 2), FormOk nilL (andF (.var 0) (.var 1))] :=
      ctxFreeBelow_cons (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_andF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 3) (termBelow_andF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 3))
    have hG3 : AllFreeBelow 3 (.ex fb0 (.ex fb1 (.and (.eq (.var 2) (orF (.var fb0) (.var fb1))) (.and (NegF (.var 0) (.var fb0)) (NegF (.var 1) (.var fb1)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
        · exact Or.inr (by omega)
        · exact Or.inl rfl
        · exact absurd rfl hz.2
        · have h := (pairT_vars (.var 0) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pairT_vars (.var 1) (.var fb1) z).mp (hornDerivable_freeVars negFBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact absurd rfl hz.2
    refine exE1_low fb2 10 (negF_total (termBelow_zero 800) (tbV8 0) (andEL hokAB)) (by omega) ⟨by omega, by omega⟩
      (negF_boundIn _ _) (ctxFreeBelow_mono (N := 10) (by omega) hCtx3) (allFreeBelow_mono (by omega) hG3)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.var 0) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx11 => ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega] at hCtx11 ⊢
    refine exE1_low fb2 11 (negF_total (termBelow_zero 800) (tbV8 1) (weakHead (andER hokAB))) (by omega) ⟨by omega, by omega⟩
      (negF_boundIn _ _) hCtx11 (allFreeBelow_mono (by omega) hG3)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.var 1) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb2 by omega]
    refine exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))) (tbV8 10) ?_
    simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega]
    refine exI_b fb1 (.var 11) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))) (tbV8 11) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega]
    exact andI (negF_unique (termBelow_andF (tbV8 0) (tbV8 1)) (tbV8 2) (termBelow_orF (tbV8 10) (tbV8 11))
        (weakHead (weakHead assumeHead)) (negF_and (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (weakHead assumeHead) assumeHead))
      (andI (weakHead assumeHead) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (negF_boundIn _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))))))) ha hb hc
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb1 ≠ 0 by omega),
    form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb1 ≠ 1 by omega), form_subst_ex_ne (show fb0 ≠ 2 by omega), form_subst_ex_ne (show fb1 ≠ 2 by omega),
    form_subst_ex_ne (show fb0 ≠ 906 by omega), form_subst_ex_ne (show fb1 ≠ 906 by omega), form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb1 ≠ 907 by omega),
    form_subst_ex_ne (show fb0 ≠ 908 by omega), form_subst_ex_ne (show fb1 ≠ 908 by omega), tagT_subst, Code.pairT_subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega, show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega, show fb0 ≠ 908 by omega,
    show fb1 ≠ 0 by omega, show fb1 ≠ 1 by omega, show fb1 ≠ 2 by omega, show fb1 ≠ 906 by omega, show fb1 ≠ 907 by omega, show fb1 ≠ 908 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 c (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 c (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE hi hok) hn

theorem negF_all_inv {Γ : List Form} {x a c : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hc : TermBelow 800 c)
    (hok : Prov Γ (FormOk nilL (allF x a))) (hn : Prov Γ (NegF (allF x a) c)) :
    Prov Γ (.ex fb0 (.and (.eq c (exF x (.var fb0))) (NegF a (.var fb0)))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FormOk nilL (allF (.var 0) (.var 1))) (.imp (NegF (allF (.var 0) (.var 1)) (.var 2))
      (.ex fb0 (.and (.eq (.var 2) (exF (.var 0) (.var fb0))) (NegF (.var 1) (.var fb0))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hokA : Prov [NegF (allF (.var 0) (.var 1)) (.var 2), FormOk nilL (allF (.var 0) (.var 1))] (FormOk (consL (.var 0) nilL) (.var 1)) :=
      formOk_nil_q_inv 8 (Or.inl rfl) (tbV8 0) (tbV8 1) (weakHead assumeHead)
    have hCtx3 : CtxFreeBelow 3 [NegF (allF (.var 0) (.var 1)) (.var 2), FormOk nilL (allF (.var 0) (.var 1))] :=
      ctxFreeBelow_cons (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_allF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 3) (termBelow_allF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 3))
    have hG3 : AllFreeBelow 3 (.ex fb0 (.and (.eq (.var 2) (exF (.var 0) (.var fb0))) (NegF (.var 1) (.var fb0)))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | h1
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl rfl
        · have h := (pairT_vars (.var 1) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    refine exE1_low fb2 10 (negF_total (termBelow_consL (tbV8 0) (termBelow_zero 800)) (tbV8 1) hokA) (by omega) ⟨by omega, by omega⟩
      (negF_boundIn _ _) (ctxFreeBelow_mono (N := 10) (by omega) hCtx3) (allFreeBelow_mono (by omega) hG3)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.var 1) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb2 by omega]
    refine exI_b fb0 (.var 10) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)) (tbV8 10) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega]
    exact andI (negF_unique (termBelow_allF (tbV8 0) (tbV8 1)) (tbV8 2) (termBelow_exF (tbV8 0) (tbV8 10))
        (weakHead assumeHead) (negF_all (tbV8 0) (tbV8 1) (tbV8 10) assumeHead)) assumeHead
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (negF_boundIn _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _))))) hx ha hc
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb0 ≠ 2 by omega),
    form_subst_ex_ne (show fb0 ≠ 906 by omega), form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb0 ≠ 908 by omega), tagT_subst, Code.pairT_subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega, show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega, show fb0 ≠ 908 by omega,
    term_subst_of_not_free x 907 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 c (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a 908 c (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hok) hn

/-- Positive closed NNF formula: `trueF`, `andF`, or `allF`. -/
def IsPosF (c : Term) : Form :=
  .or (.eq c trueF)
  (.or (.ex fb0 (.ex fb1 (.eq c (andF (.var fb0) (.var fb1)))))
       (.ex fb0 (.ex fb1 (.eq c (allF (.var fb0) (.var fb1))))))

theorem isPosF_boundIn (c : Term) : AllBoundIn 800 906 (IsPosF c) :=
  allBoundIn_or (allBoundIn_eq _ _ _ _)
    (allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))))

theorem isPosF_subst {z : Nat} (hz0 : z ≠ fb0) (hz1 : z ≠ fb1) (c s : Term) :
    (IsPosF c).subst z s = IsPosF (c.subst z s) := by
  simp only [IsPosF, form_subst_or, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1),
    Form.subst, tagT_subst, Code.pairT_subst, Term.subst, Ne.symm hz0, Ne.symm hz1, ↓reduceIte]

theorem isPosF_freeVars (c : Term) (z : Nat) (hz : z ∈ (IsPosF c).freeVars) : z ∈ c.vars := by
  simp only [IsPosF, Form.or, Form.ex, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq,
    tagT_vars, pairT_vars, Term.vars, List.mem_singleton, List.not_mem_nil] at hz
  rcases hz with (h | h) | (⟨⟨h | h | h, h1⟩, h2⟩ | ⟨⟨h | h | h, h1⟩, h2⟩)
  · exact h
  · exact nomatch h
  · exact h
  · exact absurd h h2
  · exact absurd h h1
  · exact h
  · exact absurd h h2
  · exact absurd h h1

theorem valid_pure_isPosF {bound : List Nat} {c : Term} (hc : ∀ x ∈ c.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (IsPosF c)) :=
  ⟨isPosF_boundIn c, fun z hz => hc z (isPosF_freeVars c z hz)⟩

theorem allFreeBelow_isPosF {N : Nat} {c : Term} (hc : TermBelow N c) : AllFreeBelow N (IsPosF c) :=
  fun z hz => hc z (isPosF_freeVars c z hz)

theorem isPosF_congr {Γ : List Form} {c1 c2 : Term} (hc1 : TermBelow 800 c1) (hc2 : TermBelow 800 c2)
    (he : Prov Γ (.eq c1 c2)) (h : Prov Γ (IsPosF c1)) : Prov Γ (IsPosF c2) := by
  have h1 := eqSubstCtx 0 c1 c2 (IsPosF (.var 0)) (safe_of_boundIn_below (isPosF_boundIn _) hc1) (safe_of_boundIn_below (isPosF_boundIn _) hc2) he
  simp only [isPosF_subst (z := 0) (by omega) (by omega), Term.subst, ↓reduceIte] at h1
  exact h1 h

theorem isPosF_true {Γ : List Form} : Prov Γ (IsPosF trueF) := orIL (eqRefl _)

theorem isPosF_and {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (IsPosF (andF a b)) := by
  refine orIR (orIL (exI_b fb0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) ha ?_))
  simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show fb1 ≠ fb0 by omega, term_subst_of_not_free a fb0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b fb0 a (termBelow_not_mem hb (by omega))]
  refine exI_b fb1 b _ (allBoundIn_eq _ _ _ _) hb ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a fb1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b fb1 b (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem isPosF_all {Γ : List Form} {x a : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) :
    Prov Γ (IsPosF (allF x a)) := by
  refine orIR (orIR (exI_b fb0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hx ?_))
  simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show fb1 ≠ fb0 by omega, term_subst_of_not_free x fb0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a fb0 x (termBelow_not_mem ha (by omega))]
  refine exI_b fb1 a _ (allBoundIn_eq _ _ _ _) ha ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x fb1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a fb1 a (termBelow_not_mem ha (by omega))]
  exact eqRefl _

/-- Every closed well-formed formula or its NNF negation is positive. -/
theorem isPosF_or_neg {Γ : List Form} {c nc : Term} (hc : TermBelow 800 c) (hnc : TermBelow 800 nc)
    (hok : Prov Γ (FormOk nilL c)) (hn : Prov Γ (NegF c nc)) : Prov Γ (.or (IsPosF c) (IsPosF nc)) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (FormOk nilL (.var 0)) (.imp (NegF (.var 0) (.var 1)) (.or (IsPosF (.var 0)) (IsPosF (.var 1))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    have hCtx : CtxFreeBelow 2 [NegF (.var 0) (.var 1), FormOk nilL (.var 0)] :=
      ctxFreeBelow_cons (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 2) (termBelow_var (x := 0) (by omega)))) (ctxFreeBelow_nil 2))
    have hG : AllFreeBelow 2 (.or (IsPosF (.var 0)) (IsPosF (.var 1))) :=
      allFreeBelow_or (allFreeBelow_isPosF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isPosF (termBelow_var (x := 1) (by omega)))
    have hC := allFreeBelow_closedFormCases (termBelow_var (N := 2) (x := 0) (by omega))
    refine impE (impI (orE6_head ?_ ?_ ?_ ?_ ?_ ?_)) (formOk_nil_cases (tbV8 0) (weakHead assumeHead))
    · exact orIL (isPosF_congr (termBelow_trueF 800) (tbV8 0) (eqSymm assumeHead) isPosF_true)
    · exact orIR (isPosF_congr (termBelow_trueF 800) (tbV8 1)
        (eqSymm (negF_unique (termBelow_falseF 800) (tbV8 1) (termBelow_trueF 800)
          (negF_congr (tbV8 0) (tbV8 1) (termBelow_falseF 800) (tbV8 1) assumeHead (eqRefl _) (weakHead assumeHead)) negF_false))
        isPosF_true)
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_mono (by omega) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hC)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact orIL (isPosF_congr (termBelow_andF (tbV8 10) (tbV8 11)) (tbV8 0) (eqSymm (andEL assumeHead)) (isPosF_and (tbV8 10) (tbV8 11)))
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_mono (by omega) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC))))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_orF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))))
          (allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 12) (termBelow_var (x := 10) (by omega))))
            (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 12) (termBelow_var (x := 11) (by omega))))))
        (ctxFreeBelow_mono (by omega) hCtx)
      refine exE1_low fb2 12 (negF_total (termBelow_zero 800) (tbV8 10) (andEL (andER assumeHead))) (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx12 (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_ex fun z hz => by
          have h := (pairT_vars (.var 10) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx13 => ?_
      simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ fb2 by omega] at hCtx13 ⊢
      refine exE1_low fb2 13 (negF_total (termBelow_zero 800) (tbV8 11) (andER (andER (weakHead assumeHead)))) (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx13 (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_ex fun z hz => by
          have h := (pairT_vars (.var 11) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega]
      exact orIR (isPosF_congr (termBelow_andF (tbV8 12) (tbV8 13)) (tbV8 1)
        (eqSymm (negF_unique (termBelow_orF (tbV8 10) (tbV8 11)) (tbV8 1) (termBelow_andF (tbV8 12) (tbV8 13))
          (negF_congr (tbV8 0) (tbV8 1) (termBelow_orF (tbV8 10) (tbV8 11)) (tbV8 1) (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
          (negF_or (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (weakHead assumeHead) assumeHead)))
        (isPosF_and (tbV8 12) (tbV8 13)))
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_mono (by omega) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC)))))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst, formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact orIL (isPosF_congr (termBelow_allF (tbV8 10) (tbV8 11)) (tbV8 0) (eqSymm (andEL assumeHead)) (isPosF_all (tbV8 10) (tbV8 11)))
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_mono (by omega) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hC)))))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst, formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_exF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))))
          (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_consL (termBelow_var (x := 10) (by omega)) (termBelow_zero 12)) (termBelow_var (x := 11) (by omega)))))
        (ctxFreeBelow_mono (by omega) hCtx)
      refine exE1_low fb2 12 (negF_total (termBelow_consL (tbV8 10) (termBelow_zero 800)) (tbV8 11) (andER assumeHead)) (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx12 (allFreeBelow_mono (by omega) hG)
        (allFreeBelow_ex fun z hz => by
          have h := (pairT_vars (.var 11) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega]
      exact orIR (isPosF_congr (termBelow_allF (tbV8 10) (tbV8 12)) (tbV8 1)
        (eqSymm (negF_unique (termBelow_exF (tbV8 10) (tbV8 11)) (tbV8 1) (termBelow_allF (tbV8 10) (tbV8 12))
          (negF_congr (tbV8 0) (tbV8 1) (termBelow_exF (tbV8 10) (tbV8 11)) (tbV8 1) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead assumeHead)))
          (negF_ex (tbV8 10) (tbV8 11) (tbV8 12) assumeHead)))
        (isPosF_all (tbV8 10) (tbV8 12)))
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_or (isPosF_boundIn _) (isPosF_boundIn _)))) hc hnc
  simp only [Form.subst, form_subst_or,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)),
    isPosF_subst (z := 0) (by omega) (by omega), isPosF_subst (z := 1) (by omega) (by omega),
    isPosF_subst (z := 906) (by omega) (by omega), isPosF_subst (z := 907) (by omega) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free c 907 nc (termBelow_not_mem hc (by omega))] at hi
  exact impE (impE hi hok) hn

/-- Negation of a positive closed formula is never `trueF`, `andF`, or `allF`. -/
theorem isPosF_neg_ne_pos {Γ : List Form} {c nc : Term} (hc : TermBelow 800 c) (hnc : TermBelow 800 nc)
    (hok : Prov Γ (FormOk nilL c)) (hp : Prov Γ (IsPosF c)) (hn : Prov Γ (NegF c nc)) :
    Prov Γ (.neg (IsPosF nc)) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (FormOk nilL (.var 0)) (.imp (IsPosF (.var 0)) (.imp (NegF (.var 0) (.var 1)) (.neg (IsPosF (.var 1)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI (impI (negI ?_)))))
    have hKillPos : ∀ {Δ} {u : Term} (k : Nat), k = 1 ∨ k = 7 ∨ k = 9 → TermBelow 800 u →
        Prov Δ (.eq (.var 1) (tagT k u)) → Prov Δ (IsPosF (.var 1)) → Prov Δ Form.bot := fun {Δ u} k hk hu heq hpos => by
      have hSub : ∀ {m : Nat} (hm : m ≠ k), Prov (Form.ex fb0 (Form.ex fb1 (.eq (.var 1) (tagT m (pairT (.var fb0) (.var fb1))))) :: Δ) Form.bot := fun {m} hm => by
        have hC : Derives (.all 0 (.all 1 (.imp (.eq (.var 0) (tagT k (.var 1))) (.imp (.ex fb0 (.ex fb1 (.eq (.var 0) (tagT m (pairT (.var fb0) (.var fb1)))))) Form.bot)))) := by
          refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
          refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
            (allBoundIn_eq _ _ _ _)
            (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_tagT k (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 10))
            (allFreeBelow_neg (allFreeBelow_eq (termBelow_zero 10) (termBelow_zero 10)))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
              rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
          simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
          exact tag_contra hm (eqTrans (eqSymm assumeHead) (weakHead assumeHead))
        have hi := inst01 (Γ := Form.ex fb0 (Form.ex fb1 (.eq (.var 1) (tagT m (pairT (.var fb0) (.var fb1))))) :: Δ) hC
          (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))) (tbV8 1) hu
        simp only [Form.bot, Form.subst, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb1 ≠ 0 by omega),
          form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb1 ≠ 1 by omega),
          form_subst_ex_ne (show fb0 ≠ 906 by omega), form_subst_ex_ne (show fb1 ≠ 906 by omega),
          form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb1 ≠ 907 by omega),
          tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
          show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega,
          show fb1 ≠ 0 by omega, show fb1 ≠ 1 by omega, show fb1 ≠ 906 by omega, show fb1 ≠ 907 by omega] at hi
        exact impE (impE hi (weakHead heq)) assumeHead
      exact impE (impI (orE2_head (tag_contra (by rcases hk with rfl | rfl | rfl <;> omega) (eqTrans (eqSymm assumeHead) (weakHead heq)))
        (orE2_head (hSub (m := 6) (by rcases hk with rfl | rfl | rfl <;> omega)) (hSub (m := 8) (by rcases hk with rfl | rfl | rfl <;> omega))))) hpos
    have hCtx : CtxFreeBelow 2 [IsPosF (.var 1), NegF (.var 0) (.var 1), IsPosF (.var 0), FormOk nilL (.var 0)] :=
      ctxFreeBelow_cons (allFreeBelow_isPosF (termBelow_var (x := 1) (by omega)))
        (ctxFreeBelow_cons (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_isPosF (termBelow_var (x := 0) (by omega)))
            (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 2) (termBelow_var (x := 0) (by omega)))) (ctxFreeBelow_nil 2))))
    refine impE (impI (orE2_head ?_ (orE2_head ?_ ?_))) (weakHead (weakHead assumeHead))
    · exact hKillPos 1 (Or.inl rfl) (termBelow_zero 800)
        (negF_unique (termBelow_trueF 800) (tbV8 1) (termBelow_falseF 800)
          (negF_congr (tbV8 0) (tbV8 1) (termBelow_trueF 800) (tbV8 1) assumeHead (eqRefl _) (weakHead (weakHead assumeHead))) negF_true)
        (weakHead assumeHead)
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_neg (allFreeBelow_eq (termBelow_zero 10) (termBelow_zero 10)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_andF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx)
      refine exE2_low fb0 fb1 12 13
        (negF_and_inv (tbV8 10) (tbV8 11) (tbV8 1)
          (formOk_congr (termBelow_zero 800) (tbV8 0) (termBelow_zero 800) (termBelow_andF (tbV8 10) (tbV8 11)) (eqRefl _) assumeHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (negF_congr (tbV8 0) (tbV8 1) (termBelow_andF (tbV8 10) (tbV8 11)) (tbV8 1) assumeHead (eqRefl _) (weakHead (weakHead assumeHead))))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))) hCtx12 (allFreeBelow_neg (allFreeBelow_eq (termBelow_zero 12) (termBelow_zero 12)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have h := (pairT_vars (.var 10) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pairT_vars (.var 11) (.var fb1) z).mp (hornDerivable_freeVars negFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega,
        show (1 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (12 : Nat) ≠ fb1 by omega]
      exact hKillPos 7 (Or.inr (Or.inl rfl)) (termBelow_pairT (tbV8 12) (tbV8 13)) (andEL assumeHead) (weakHead (weakHead assumeHead))
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx) (allFreeBelow_neg (allFreeBelow_eq (termBelow_zero 10) (termBelow_zero 10)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_allF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx)
      refine exE1_low fb0 12
        (negF_all_inv (tbV8 10) (tbV8 11) (tbV8 1)
          (formOk_congr (termBelow_zero 800) (tbV8 0) (termBelow_zero 800) (termBelow_allF (tbV8 10) (tbV8 11)) (eqRefl _) assumeHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (negF_congr (tbV8 0) (tbV8 1) (termBelow_allF (tbV8 10) (tbV8 11)) (tbV8 1) assumeHead (eqRefl _) (weakHead (weakHead assumeHead))))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)) hCtx12 (allFreeBelow_neg (allFreeBelow_eq (termBelow_zero 12) (termBelow_zero 12)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with (rfl | rfl | rfl) | h1
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · have h := (pairT_vars (.var 11) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega]
      exact hKillPos 9 (Or.inr (Or.inr rfl)) (termBelow_pairT (tbV8 10) (tbV8 12)) (andEL assumeHead) (weakHead (weakHead assumeHead))
  have hi := inst01 (Γ := Γ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (isPosF_boundIn _) (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_neg (isPosF_boundIn _))))) hc hnc
  simp only [Form.subst, formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)),
    isPosF_subst (z := 0) (by omega) (by omega), isPosF_subst (z := 1) (by omega) (by omega),
    isPosF_subst (z := 906) (by omega) (by omega), isPosF_subst (z := 907) (by omega) (by omega),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free c 907 nc (termBelow_not_mem hc (by omega))] at hi
  exact impE (impE (impE hi hok) hp) hn

theorem isPosF_neg_or_inv {Γ : List Form} {c e f : Term} (hc : TermBelow 800 c) (he : TermBelow 800 e) (hf : TermBelow 800 f)
    (hok : Prov Γ (FormOk nilL c)) (hp : Prov Γ (IsPosF c)) (hn : Prov Γ (NegF c (orF e f))) :
    Prov Γ (.ex fb0 (.ex fb1 (.and (.eq c (andF (.var fb0) (.var fb1))) (.and (NegF (.var fb0) e) (NegF (.var fb1) f))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FormOk nilL (.var 0)) (.imp (IsPosF (.var 0)) (.imp (NegF (.var 0) (orF (.var 1) (.var 2)))
      (.ex fb0 (.ex fb1 (.and (.eq (.var 0) (andF (.var fb0) (.var fb1))) (.and (NegF (.var fb0) (.var 1)) (NegF (.var fb1) (.var 2)))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    have hCtx3 : CtxFreeBelow 3 [NegF (.var 0) (orF (.var 1) (.var 2)), IsPosF (.var 0), FormOk nilL (.var 0)] :=
      ctxFreeBelow_cons (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_orF (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))))
        (ctxFreeBelow_cons (allFreeBelow_isPosF (termBelow_var (x := 0) (by omega)))
          (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 3) (termBelow_var (x := 0) (by omega)))) (ctxFreeBelow_nil 3)))
    have hG3 : AllFreeBelow 3 (.ex fb0 (.ex fb1 (.and (.eq (.var 0) (andF (.var fb0) (.var fb1))) (.and (NegF (.var fb0) (.var 1)) (NegF (.var fb1) (.var 2)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
        · exact Or.inr (by omega)
        · exact Or.inl rfl
        · exact absurd rfl hz.2
        · have h := (pairT_vars (.var fb0) (.var 1) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega)
        · have h := (pairT_vars (.var fb1) (.var 2) z).mp (hornDerivable_freeVars negFBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact absurd rfl hz.2; exact Or.inr (by omega)
    refine impE (impI (orE2_head ?_ (orE2_head ?_ ?_))) (weakHead assumeHead)
    · exact tag_contra (by omega) (negF_unique (termBelow_trueF 800) (termBelow_orF (tbV8 1) (tbV8 2)) (termBelow_falseF 800)
        (negF_congr (tbV8 0) (termBelow_orF (tbV8 1) (tbV8 2)) (termBelow_trueF 800) (termBelow_orF (tbV8 1) (tbV8 2)) assumeHead (eqRefl _) (weakHead assumeHead)) negF_true)
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx3) (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_andF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx3)
      refine exE2_low fb0 fb1 12 13
        (negF_and_inv (tbV8 10) (tbV8 11) (termBelow_orF (tbV8 1) (tbV8 2))
          (formOk_congr (termBelow_zero 800) (tbV8 0) (termBelow_zero 800) (termBelow_andF (tbV8 10) (tbV8 11)) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead))))
          (negF_congr (tbV8 0) (termBelow_orF (tbV8 1) (tbV8 2)) (termBelow_andF (tbV8 10) (tbV8 11)) (termBelow_orF (tbV8 1) (tbV8 2)) assumeHead (eqRefl _) (weakHead assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))) hCtx12 (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with ((rfl | rfl) | rfl | rfl) | (h1 | h2)
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have h := (pairT_vars (.var 10) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pairT_vars (.var 11) (.var fb1) z).mp (hornDerivable_freeVars negFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega,
        show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (12 : Nat) ≠ fb1 by omega]
      refine exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))) (tbV8 10) ?_
      simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega]
      refine exI_b fb1 (.var 11) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))) (tbV8 11) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact andI (weakHead assumeHead) (andI
        (negF_congr (tbV8 10) (tbV8 12) (tbV8 10) (tbV8 1) (eqRefl _) (eqSymm (pair_injL (tag_inj (andEL assumeHead)))) (andEL (andER assumeHead)))
        (negF_congr (tbV8 11) (tbV8 13) (tbV8 11) (tbV8 2) (eqRefl _) (eqSymm (pair_injR (tag_inj (andEL assumeHead)))) (andER (andER assumeHead))))
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx3) (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_allF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx3)
      refine exE1_low fb0 12
        (negF_all_inv (tbV8 10) (tbV8 11) (termBelow_orF (tbV8 1) (tbV8 2))
          (formOk_congr (termBelow_zero 800) (tbV8 0) (termBelow_zero 800) (termBelow_allF (tbV8 10) (tbV8 11)) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead))))
          (negF_congr (tbV8 0) (termBelow_orF (tbV8 1) (tbV8 2)) (termBelow_allF (tbV8 10) (tbV8 11)) (termBelow_orF (tbV8 1) (tbV8 2)) assumeHead (eqRefl _) (weakHead assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)) hCtx12 (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with ((rfl | rfl) | rfl | rfl) | h1
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · have h := (pairT_vars (.var 11) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega]
      exact tag_contra (by omega) (andEL assumeHead)
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (isPosF_boundIn _) (allBoundIn_imp (negF_boundIn _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))))))) hc he hf
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb1 ≠ 0 by omega),
    form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb1 ≠ 1 by omega), form_subst_ex_ne (show fb0 ≠ 2 by omega), form_subst_ex_ne (show fb1 ≠ 2 by omega),
    form_subst_ex_ne (show fb0 ≠ 906 by omega), form_subst_ex_ne (show fb1 ≠ 906 by omega), form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb1 ≠ 907 by omega),
    form_subst_ex_ne (show fb0 ≠ 908 by omega), form_subst_ex_ne (show fb1 ≠ 908 by omega), tagT_subst, Code.pairT_subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    isPosF_subst (z := 0) (by omega) (by omega), isPosF_subst (z := 1) (by omega) (by omega), isPosF_subst (z := 2) (by omega) (by omega),
    isPosF_subst (z := 906) (by omega) (by omega), isPosF_subst (z := 907) (by omega) (by omega), isPosF_subst (z := 908) (by omega) (by omega),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega, show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega, show fb0 ≠ 908 by omega,
    show fb1 ≠ 0 by omega, show fb1 ≠ 1 by omega, show fb1 ≠ 2 by omega, show fb1 ≠ 906 by omega, show fb1 ≠ 907 by omega, show fb1 ≠ 908 by omega,
    term_subst_of_not_free c 907 e (termBelow_not_mem hc (by omega)), term_subst_of_not_free c 908 f (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free e 908 f (termBelow_not_mem he (by omega))] at hi
  exact impE (impE (impE hi hok) hp) hn

theorem isPosF_neg_ex_inv {Γ : List Form} {c x e : Term} (hc : TermBelow 800 c) (hx : TermBelow 800 x) (he : TermBelow 800 e)
    (hok : Prov Γ (FormOk nilL c)) (hp : Prov Γ (IsPosF c)) (hn : Prov Γ (NegF c (exF x e))) :
    Prov Γ (.ex fb0 (.and (.eq c (allF x (.var fb0))) (NegF (.var fb0) e))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FormOk nilL (.var 0)) (.imp (IsPosF (.var 0)) (.imp (NegF (.var 0) (exF (.var 1) (.var 2)))
      (.ex fb0 (.and (.eq (.var 0) (allF (.var 1) (.var fb0))) (NegF (.var fb0) (.var 2)))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    have hCtx3 : CtxFreeBelow 3 [NegF (.var 0) (exF (.var 1) (.var 2)), IsPosF (.var 0), FormOk nilL (.var 0)] :=
      ctxFreeBelow_cons (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_exF (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))))
        (ctxFreeBelow_cons (allFreeBelow_isPosF (termBelow_var (x := 0) (by omega)))
          (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 3) (termBelow_var (x := 0) (by omega)))) (ctxFreeBelow_nil 3)))
    have hG3 : AllFreeBelow 3 (.ex fb0 (.and (.eq (.var 0) (allF (.var 1) (.var fb0))) (NegF (.var fb0) (.var 2)))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | h1
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl rfl
        · have h := (pairT_vars (.var fb0) (.var 2) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega)
    refine impE (impI (orE2_head ?_ (orE2_head ?_ ?_))) (weakHead assumeHead)
    · exact tag_contra (by omega) (negF_unique (termBelow_trueF 800) (termBelow_exF (tbV8 1) (tbV8 2)) (termBelow_falseF 800)
        (negF_congr (tbV8 0) (termBelow_exF (tbV8 1) (tbV8 2)) (termBelow_trueF 800) (termBelow_exF (tbV8 1) (tbV8 2)) assumeHead (eqRefl _) (weakHead assumeHead)) negF_true)
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx3) (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_andF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx3)
      refine exE2_low fb0 fb1 12 13
        (negF_and_inv (tbV8 10) (tbV8 11) (termBelow_exF (tbV8 1) (tbV8 2))
          (formOk_congr (termBelow_zero 800) (tbV8 0) (termBelow_zero 800) (termBelow_andF (tbV8 10) (tbV8 11)) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead))))
          (negF_congr (tbV8 0) (termBelow_exF (tbV8 1) (tbV8 2)) (termBelow_andF (tbV8 10) (tbV8 11)) (termBelow_exF (tbV8 1) (tbV8 2)) assumeHead (eqRefl _) (weakHead assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))) hCtx12 (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with ((rfl | rfl) | rfl | rfl) | (h1 | h2)
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have h := (pairT_vars (.var 10) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pairT_vars (.var 11) (.var fb1) z).mp (hornDerivable_freeVars negFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega,
        show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (12 : Nat) ≠ fb1 by omega]
      exact tag_contra (by omega) (andEL assumeHead)
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_mono (N := 10) (by omega) hCtx3) (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (0 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_allF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx3)
      refine exE1_low fb0 12
        (negF_all_inv (tbV8 10) (tbV8 11) (termBelow_exF (tbV8 1) (tbV8 2))
          (formOk_congr (termBelow_zero 800) (tbV8 0) (termBelow_zero 800) (termBelow_allF (tbV8 10) (tbV8 11)) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead))))
          (negF_congr (tbV8 0) (termBelow_exF (tbV8 1) (tbV8 2)) (termBelow_allF (tbV8 10) (tbV8 11)) (termBelow_exF (tbV8 1) (tbV8 2)) assumeHead (eqRefl _) (weakHead assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)) hCtx12 (allFreeBelow_mono (by omega) hG3)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with ((rfl | rfl) | rfl | rfl) | h1
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · have h := (pairT_vars (.var 11) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega]
      refine exI_b fb0 (.var 11) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)) (tbV8 11) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega]
      exact andI
        (eqTrans (weakHead assumeHead) (tag_congr 8 (pair_congr (eqSymm (pair_injL (tag_inj (andEL assumeHead)))) (eqRefl _))))
        (negF_congr (tbV8 11) (tbV8 12) (tbV8 11) (tbV8 2) (eqRefl _) (eqSymm (pair_injR (tag_inj (andEL assumeHead)))) (andER assumeHead))
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (isPosF_boundIn _) (allBoundIn_imp (negF_boundIn _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)))))) hc hx he
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb0 ≠ 2 by omega),
    form_subst_ex_ne (show fb0 ≠ 906 by omega), form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb0 ≠ 908 by omega), tagT_subst, Code.pairT_subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    isPosF_subst (z := 0) (by omega) (by omega), isPosF_subst (z := 1) (by omega) (by omega), isPosF_subst (z := 2) (by omega) (by omega),
    isPosF_subst (z := 906) (by omega) (by omega), isPosF_subst (z := 907) (by omega) (by omega), isPosF_subst (z := 908) (by omega) (by omega),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega, show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega, show fb0 ≠ 908 by omega,
    term_subst_of_not_free c 907 x (termBelow_not_mem hc (by omega)), term_subst_of_not_free c 908 e (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free x 908 e (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE (impE hi hok) hp) hn

/-! ## 2. Ordinal and Bound Helpers (`AddOneLt`, `NormLeP`, `WithinBoundP`, `StepBoundP`, `RankLt`, `RankLe`) -/

theorem zeroO_leO {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (hra : Prov Γ (IsRawE0 a)) :
    Prov Γ (LeO zeroO a) :=
  orE3 (ltO_trichotomy (termBelow_zeroO 800) ha isRawE0_zero hra)
    (orIL assumeHead) (orIR assumeHead) (botE (negE (ltO_zero_neg ha) assumeHead))

theorem addO_cons_one {Γ : List Form} {μ b b' : Term}
    (hμ : TermBelow 800 μ) (hb : TermBelow 800 b) (hb' : TermBelow 800 b')
    (hrμ : Prov Γ (IsRawE0 μ)) (hadd : Prov Γ (AddO b oneO b')) :
    Prov Γ (AddO (consO μ b) oneO (consO μ b')) :=
  addO_cons_ge hμ hb (termBelow_zeroO 800) (termBelow_zeroO 800) hb'
    (orE (zeroO_leO hμ hrμ) (orIR assumeHead) (orIL (eqSymm assumeHead))) hadd

theorem isCNF_cons_of_le_omegaPow {Γ : List Form} {μ b : Term}
    (hμ : TermBelow 800 μ) (hb : TermBelow 800 b)
    (hcμ : Prov Γ (IsCNF μ)) (hcb : Prov Γ (IsCNF b)) (hle : Prov Γ (LeO b (omegaPowO μ))) :
    Prov Γ (IsCNF (consO μ b)) :=
  addO_isCNF (termBelow_omegaPowO hμ) hb (termBelow_consO hμ hb)
    (isCNF_omegaPow hμ hcμ) hcb
    (addO_omegaPow_of_le hμ hb (isCNF_to_raw hμ hcμ) (isCNF_to_raw hb hcb) hle)

/-- `AddOneLt a b`: `a + 1 < b`. -/
def AddOneLt (a b : Term) : Form := .ex fb0 (.and (AddO a oneO (.var fb0)) (LtO (.var fb0) b))

theorem addOneLt_boundIn (a b : Term) : AllBoundIn 800 906 (AddOneLt a b) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_and (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))

theorem addOneLt_subst {z : Nat} (hz0 : z ≠ fb0) (hz : z < 900 ∨ 906 ≤ z) (a b s : Term) :
    (AddOneLt a b).subst z s = AddOneLt (a.subst z s) (b.subst z s) := by
  simp only [AddOneLt, form_subst_ex_ne (Ne.symm hz0), form_subst_and, addO_subst hz, cmpO_subst hz, consO_subst, Term.subst, Ne.symm hz0, ↓reduceIte]

theorem addOneLt_freeVars (a b : Term) (z : Nat) (hz : z ∈ (AddOneLt a b).freeVars) : z ∈ a.vars ∨ z ∈ b.vars := by
  simp only [AddOneLt, Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  rcases hz.1 with h1 | h2
  · have h := (pair3T_vars a oneO (.var fb0) z).mp (hornDerivable_freeVars addBody_valid _ z h1)
    simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at h
    rcases h with h | (h | h) | rfl
    · exact Or.inl h
    · exact nomatch h
    · exact nomatch h
    · exact absurd rfl hz.2
  · have h := (pair3T_vars (.var fb0) b .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z h2)
    simp only [Term.vars, List.mem_singleton, List.not_mem_nil] at h
    rcases h with rfl | h | h
    · exact absurd rfl hz.2
    · exact Or.inr h
    · exact nomatch h

theorem valid_pure_addOneLt {bound : List Nat} {a b : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (AddOneLt a b)) :=
  ⟨addOneLt_boundIn a b, fun z hz => (addOneLt_freeVars a b z hz).elim (ha z) (hb z)⟩

theorem addOneLt_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (he1 : Prov Γ (.eq a1 a2)) (he2 : Prov Γ (.eq b1 b2)) (h : Prov Γ (AddOneLt a1 b1)) :
    Prov Γ (AddOneLt a2 b2) := by
  have hClosed2 : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) (.imp (AddOneLt (.var 0) (.var 1)) (AddOneLt (.var 2) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    exact (eqSubstCtx 1 (.var 1) (.var 3) (AddOneLt (.var 2) (.var 1)) (safe_of_boundIn_below (addOneLt_boundIn _ _) (tbV8 1)) (safe_of_boundIn_below (addOneLt_boundIn _ _) (tbV8 3)) (weakHead assumeHead)
      |> fun s2 => by
        simp only [addOneLt_subst (z := 1) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (2 : Nat) ≠ 1 by omega] at s2
        exact s2 (eqSubstCtx 0 (.var 0) (.var 2) (AddOneLt (.var 0) (.var 1)) (safe_of_boundIn_below (addOneLt_boundIn _ _) (tbV8 0)) (safe_of_boundIn_below (addOneLt_boundIn _ _) (tbV8 2)) (weakHead (weakHead assumeHead))
          |> fun s1 => by
            simp only [addOneLt_subst (z := 0) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega] at s1
            exact s1 assumeHead))
  have hi := inst0123 (Γ := Γ) hClosed2 (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (addOneLt_boundIn _ _) (addOneLt_boundIn _ _)))) ha1 hb1 ha2 hb2
  simp only [Form.subst, addOneLt_subst (z := 0) (by omega) (Or.inl (by omega)), addOneLt_subst (z := 1) (by omega) (Or.inl (by omega)),
    addOneLt_subst (z := 2) (by omega) (Or.inl (by omega)), addOneLt_subst (z := 3) (by omega) (Or.inl (by omega)),
    addOneLt_subst (z := 906) (by omega) (Or.inr (by omega)), addOneLt_subst (z := 907) (by omega) (Or.inr (by omega)),
    addOneLt_subst (z := 908) (by omega) (Or.inr (by omega)), addOneLt_subst (z := 909) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a1 907 b1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a1 908 a2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a1 909 b2 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free b1 908 a2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b1 909 b2 (termBelow_not_mem hb1 (by omega)),
    term_subst_of_not_free a2 909 b2 (termBelow_not_mem ha2 (by omega))] at hi
  exact impE (impE (impE hi he1) he2) h

theorem addOneLt_intro {Γ : List Form} {a a' b : Term}
    (ha : TermBelow 800 a) (ha' : TermBelow 800 a') (hb : TermBelow 800 b)
    (hadd : Prov Γ (AddO a oneO a')) (hlt : Prov Γ (LtO a' b)) : Prov Γ (AddOneLt a b) := by
  refine exI_b fb0 a' _ (allBoundIn_and (addO_boundIn _ _ _) (cmpO_boundIn _ _ _)) ha' ?_
  simp only [form_subst_and, addO_subst (x := fb0) (Or.inl (by omega)), cmpO_subst (x := fb0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a fb0 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b fb0 a' (termBelow_not_mem hb (by omega))]
  exact andI hadd hlt

theorem addOneLt_lt {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hra : Prov Γ (IsRawE0 a)) (hrb : Prov Γ (IsRawE0 b)) (h : Prov Γ (AddOneLt a b)) : Prov Γ (LtO a b) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1)) (.imp (AddOneLt (.var 0) (.var 1)) (LtO (.var 0) (.var 1))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI (impI ?_))))
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))
      (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 1) (by omega)))
        (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 0) (by omega))) (ctxFreeBelow_nil 10)))
      (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_zero 10)))
      (allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair3T_vars (.var 0) oneO (.var fb0) z).mp (hornDerivable_freeVars addBody_valid _ z h1)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at h; rcases h with rfl | (h | h) | rfl; exact Or.inr (by omega); exact nomatch h; exact nomatch h; exact Or.inl rfl
        · have h := (pair3T_vars (.var fb0) (.var 1) .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton, List.not_mem_nil] at h; rcases h with rfl | rfl | h; exact Or.inl rfl; exact Or.inr (by omega); exact nomatch h) ?_
    simp only [form_subst_and, addO_subst (x := fb0) (Or.inl (by omega)), cmpO_subst (x := fb0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega]
    exact ltO_trans (tbV8 0) (tbV8 10) (tbV8 1) (ltO_addOneO (tbV8 0) (tbV8 10) (weakHead (weakHead assumeHead)) (andEL assumeHead)) (andER assumeHead)
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addOneLt_boundIn _ _) (cmpO_boundIn _ _ _)))) ha hb
  simp only [Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    addOneLt_subst (z := 0) (by omega) (Or.inl (by omega)), addOneLt_subst (z := 1) (by omega) (Or.inl (by omega)),
    addOneLt_subst (z := 906) (by omega) (Or.inr (by omega)), addOneLt_subst (z := 907) (by omega) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE (impE hi hra) hrb) h

theorem addOneLt_omegaPow {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hra : Prov Γ (IsRawE0 a)) (hlt : Prov Γ (LtO a b)) : Prov Γ (AddOneLt (omegaPowO a) (omegaPowO b)) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (LtO (.var 0) (.var 1)) (AddOneLt (omegaPowO (.var 0)) (omegaPowO (.var 1))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    have hCtx : CtxFreeBelow 2 [LtO (.var 0) (.var 1), IsRawE0 (.var 0)] :=
      ctxFreeBelow_cons (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_zero 2)))
        (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 0) (by omega))) (ctxFreeBelow_nil 2))
    refine exE1_low hv0 10 (addO_total (termBelow_omegaPowO (tbV8 0)) (termBelow_oneO 800) (isRawE0_omegaPow (tbV8 0) (weakHead assumeHead)) isRawE0_one)
      (by omega) ⟨by omega, by omega⟩ (addO_boundIn _ _ _) (ctxFreeBelow_mono (N := 10) (by omega) hCtx)
      (allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair3T_vars (omegaPowO (.var 0)) oneO (.var fb0) z).mp (hornDerivable_freeVars addBody_valid _ z h1)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at h; rcases h with (rfl | h) | (h | h) | rfl; exact Or.inr (by omega); exact nomatch h; exact nomatch h; exact nomatch h; exact Or.inl rfl
        · have h := (pair3T_vars (.var fb0) (omegaPowO (.var 1)) .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z h2)
          simp only [consO_vars, Term.vars, List.mem_singleton, List.not_mem_nil] at h; rcases h with rfl | (rfl | h) | h; exact Or.inl rfl; exact Or.inr (by omega); exact nomatch h; exact nomatch h)
      (allFreeBelow_ex fun z hz => by
        have h := (pair3T_vars (omegaPowO (.var 0)) oneO (.var hv0) z).mp (hornDerivable_freeVars addBody_valid _ z hz)
        simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at h; rcases h with (rfl | h) | (h | h) | rfl; exact Or.inr (by omega); exact nomatch h; exact nomatch h; exact nomatch h; exact Or.inl rfl) fun _ => ?_
    simp only [addO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact addOneLt_intro (termBelow_omegaPowO (tbV8 0)) (tbV8 10) (termBelow_omegaPowO (tbV8 1)) assumeHead
      (omegaPowO_add_one_lt (tbV8 0) (tbV8 1) (tbV8 10) (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _) (addOneLt_boundIn _ _))) ha hb
  simp only [Form.subst, consO_subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    addOneLt_subst (z := 0) (by omega) (Or.inl (by omega)), addOneLt_subst (z := 1) (by omega) (Or.inl (by omega)),
    addOneLt_subst (z := 906) (by omega) (Or.inr (by omega)), addOneLt_subst (z := 907) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hra) hlt

theorem addOneLt_consO {Γ : List Form} {μ b1 b2 : Term}
    (hμ : TermBelow 800 μ) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (hrμ : Prov Γ (IsRawE0 μ)) (hr1 : Prov Γ (IsRawE0 b1)) (hr2 : Prov Γ (IsRawE0 b2))
    (hle2 : Prov Γ (LeO b2 (omegaPowO μ))) (h : Prov Γ (AddOneLt b1 b2)) :
    Prov Γ (AddOneLt (consO μ b1) (consO μ b2)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1)) (.imp (IsRawE0 (.var 2))
      (.imp (LeO (.var 2) (omegaPowO (.var 0))) (.imp (AddOneLt (.var 1) (.var 2)) (AddOneLt (consO (.var 0) (.var 1)) (consO (.var 0) (.var 2))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_)))))))
    have hCtx : CtxFreeBelow 3 [LeO (.var 2) (omegaPowO (.var 0)), IsRawE0 (.var 2), IsRawE0 (.var 1), IsRawE0 (.var 0)] :=
      ctxFreeBelow_cons (allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (x := 2) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 0) (by omega))) (termBelow_zero 3)))
        (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 0) (by omega)))))
        (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 2) (by omega)))
          (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 1) (by omega)))
            (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 0) (by omega))) (ctxFreeBelow_nil 3))))
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))
      (ctxFreeBelow_mono (N := 10) (by omega) hCtx)
      (allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair3T_vars (consO (.var 0) (.var 1)) oneO (.var fb0) z).mp (hornDerivable_freeVars addBody_valid _ z h1)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at h; rcases h with (rfl | rfl) | (h | h) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact nomatch h; exact nomatch h; exact Or.inl rfl
        · have h := (pair3T_vars (.var fb0) (consO (.var 0) (.var 2)) .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z h2)
          simp only [consO_vars, Term.vars, List.mem_singleton, List.not_mem_nil] at h; rcases h with rfl | (rfl | rfl) | h; exact Or.inl rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact nomatch h)
      (allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair3T_vars (.var 1) oneO (.var fb0) z).mp (hornDerivable_freeVars addBody_valid _ z h1)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at h; rcases h with rfl | (h | h) | rfl; exact Or.inr (by omega); exact nomatch h; exact nomatch h; exact Or.inl rfl
        · have h := (pair3T_vars (.var fb0) (.var 2) .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton, List.not_mem_nil] at h; rcases h with rfl | rfl | h; exact Or.inl rfl; exact Or.inr (by omega); exact nomatch h) ?_
    simp only [form_subst_and, addO_subst (x := fb0) (Or.inl (by omega)), cmpO_subst (x := fb0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega]
    exact addOneLt_intro (termBelow_consO (tbV8 0) (tbV8 1)) (termBelow_consO (tbV8 0) (tbV8 10)) (termBelow_consO (tbV8 0) (tbV8 2))
      (addO_cons_one (tbV8 0) (tbV8 1) (tbV8 10) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andEL assumeHead))
      (ltO_cons_intro_tail (tbV8 0) (tbV8 10) (tbV8 2) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead))
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (addOneLt_boundIn _ _) (addOneLt_boundIn _ _)))))) hμ hb1 hb2
  simp only [Form.subst, form_subst_or, consO_subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 2) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    addOneLt_subst (z := 0) (by omega) (Or.inl (by omega)), addOneLt_subst (z := 1) (by omega) (Or.inl (by omega)), addOneLt_subst (z := 2) (by omega) (Or.inl (by omega)),
    addOneLt_subst (z := 906) (by omega) (Or.inr (by omega)), addOneLt_subst (z := 907) (by omega) (Or.inr (by omega)), addOneLt_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free μ 907 b1 (termBelow_not_mem hμ (by omega)), term_subst_of_not_free μ 908 b2 (termBelow_not_mem hμ (by omega)),
    term_subst_of_not_free b1 908 b2 (termBelow_not_mem hb1 (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hrμ) hr1) hr2) hle2) h

/-- `NormLeP p α s`: `p = pairT ctx cap` and `NormLeO α (s + (cap + 4))`. -/
def NormLeP (p α s : Term) : Form :=
  .ex fb0 (.ex fb1 (.and (.eq p (pairT (.var fb0) (.var fb1))) (NormLeO α (.add s (.add (.var fb1) (.num 4))))))

/-- `WithinBoundP p s n`: `p = pairT ctx cap` and `n ≤ 2^((s + 2) * (cap + 2))`. -/
def WithinBoundP (p s n : Term) : Form :=
  .ex fb0 (.ex fb1 (.ex fb2 (.and (.eq p (pairT (.var fb0) (.var fb1)))
    (.and (Pow2O (.mul (.succ (.succ s)) (.succ (.succ (.var fb1)))) (.var fb2)) (.le n (.var fb2))))))

/-- `StepBoundP p s s'`: `p = pairT ctx cap` and `s' ≤ 8 * 2^((s + 2) * (cap + 2))`. -/
def StepBoundP (p s s' : Term) : Form :=
  .ex fb0 (.ex fb1 (.ex fb2 (.and (.eq p (pairT (.var fb0) (.var fb1)))
    (.and (Pow2O (.mul (.succ (.succ s)) (.succ (.succ (.var fb1)))) (.var fb2)) (.le s' (.mul (.num 8) (.var fb2)))))))

/-- `RankLt C r`: `∃ k, RankF C k ∧ k < r`. -/
def RankLt (c r : Term) : Form := .ex fb0 (.and (RankF c (.var fb0)) (.lt (.var fb0) r))

/-- `RankLe C r`: `∃ k, RankF C k ∧ k ≤ r`. -/
def RankLe (c r : Term) : Form := .ex fb0 (.and (RankF c (.var fb0)) (.le (.var fb0) r))

theorem normLeP_boundIn (p α s : Term) : AllBoundIn 800 906 (NormLeP p α s) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _)))

theorem withinBoundP_boundIn (p s n : Term) : AllBoundIn 800 906 (WithinBoundP p s n) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))))

theorem stepBoundP_boundIn (p s s' : Term) : AllBoundIn 800 906 (StepBoundP p s s') :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))))

theorem rankLt_boundIn (c r : Term) : AllBoundIn 800 906 (RankLt c r) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _))

theorem rankLe_boundIn (c r : Term) : AllBoundIn 800 906 (RankLe c r) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _))

theorem normLeP_subst {z : Nat} (hz0 : z ≠ fb0) (hz1 : z ≠ fb1) (hz : z < 900 ∨ 906 ≤ z) (p α s u : Term) :
    (NormLeP p α s).subst z u = NormLeP (p.subst z u) (α.subst z u) (s.subst z u) := by
  simp only [NormLeP, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1), form_subst_and, Form.subst,
    Code.pairT_subst, normLeO_subst hz, Term.subst, Term.num, Ne.symm hz0, Ne.symm hz1, ↓reduceIte]

theorem withinBoundP_subst {z : Nat} (hz0 : z ≠ fb0) (hz1 : z ≠ fb1) (hz2 : z ≠ fb2) (hz : z < 900 ∨ 906 ≤ z) (p s n u : Term) :
    (WithinBoundP p s n).subst z u = WithinBoundP (p.subst z u) (s.subst z u) (n.subst z u) := by
  simp only [WithinBoundP, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1), form_subst_ex_ne (Ne.symm hz2),
    form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst hz, Term.subst, Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, ↓reduceIte]

theorem stepBoundP_subst {z : Nat} (hz0 : z ≠ fb0) (hz1 : z ≠ fb1) (hz2 : z ≠ fb2) (hz : z < 900 ∨ 906 ≤ z) (p s s' u : Term) :
    (StepBoundP p s s').subst z u = StepBoundP (p.subst z u) (s.subst z u) (s'.subst z u) := by
  simp only [StepBoundP, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1), form_subst_ex_ne (Ne.symm hz2),
    form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst hz, Term.subst, Term.num, Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, ↓reduceIte]

theorem rankLt_subst {z : Nat} (hz0 : z ≠ fb0) (hz : z < 900 ∨ 906 ≤ z) (c r u : Term) :
    (RankLt c r).subst z u = RankLt (c.subst z u) (r.subst z u) := by
  simp only [RankLt, form_subst_ex_ne (Ne.symm hz0), form_subst_and, Form.subst, rankF_subst hz, Term.subst, Ne.symm hz0, ↓reduceIte]

theorem rankLe_subst {z : Nat} (hz0 : z ≠ fb0) (hz : z < 900 ∨ 906 ≤ z) (c r u : Term) :
    (RankLe c r).subst z u = RankLe (c.subst z u) (r.subst z u) := by
  simp only [RankLe, form_subst_ex_ne (Ne.symm hz0), form_subst_and, subst_le, rankF_subst hz, Term.subst, Ne.symm hz0, ↓reduceIte]

theorem normLeP_freeVars (p α s : Term) (z : Nat) (hz : z ∈ (NormLeP p α s).freeVars) :
    z ∈ p.vars ∨ z ∈ α.vars ∨ z ∈ s.vars := by
  simp only [NormLeP, Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  rcases hz.1.1 with h1 | h2
  · simp only [pairT_vars, Term.vars, List.mem_singleton] at h1
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact absurd h hz.2
    · exact absurd h hz.1.2
  · have h := (pairT_vars α (.add s (.add (.var fb1) (.num 4))) z).mp (hornDerivable_freeVars normLeBody_valid _ z h2)
    simp only [Term.vars, Term.num, List.mem_append, List.mem_singleton, List.not_mem_nil] at h
    rcases h with h | h | rfl | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd rfl hz.1.2
    · exact nomatch h

theorem withinBoundP_freeVars (p s n : Term) (z : Nat) (hz : z ∈ (WithinBoundP p s n).freeVars) :
    z ∈ p.vars ∨ z ∈ s.vars ∨ z ∈ n.vars := by
  simp only [WithinBoundP, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  rcases hz.1.1.1 with h1 | (h2 | h3)
  · simp only [pairT_vars, Term.vars, List.mem_singleton] at h1
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact absurd h hz.2
    · exact absurd h hz.1.2
  · have h := (pairT_vars (.mul (.succ (.succ s)) (.succ (.succ (.var fb1)))) (.var fb2) z).mp (hornDerivable_freeVars pow2Body_valid _ z h2)
    simp only [Term.vars, List.mem_append, List.mem_singleton] at h
    rcases h with (h | rfl) | rfl
    · exact Or.inr (Or.inl h)
    · exact absurd rfl hz.1.2
    · exact absurd rfl hz.1.1.2
  · simp only [Term.vars, List.mem_singleton] at h3
    rcases h3 with h | rfl
    · exact Or.inr (Or.inr h)
    · exact absurd rfl hz.1.1.2

theorem stepBoundP_freeVars (p s s' : Term) (z : Nat) (hz : z ∈ (StepBoundP p s s').freeVars) :
    z ∈ p.vars ∨ z ∈ s.vars ∨ z ∈ s'.vars := by
  simp only [StepBoundP, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  rcases hz.1.1.1 with h1 | (h2 | h3)
  · simp only [pairT_vars, Term.vars, List.mem_singleton] at h1
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact absurd h hz.2
    · exact absurd h hz.1.2
  · have h := (pairT_vars (.mul (.succ (.succ s)) (.succ (.succ (.var fb1)))) (.var fb2) z).mp (hornDerivable_freeVars pow2Body_valid _ z h2)
    simp only [Term.vars, List.mem_append, List.mem_singleton] at h
    rcases h with (h | rfl) | rfl
    · exact Or.inr (Or.inl h)
    · exact absurd rfl hz.1.2
    · exact absurd rfl hz.1.1.2
  · simp only [Term.vars, Term.num, List.mem_append, List.mem_singleton, List.not_mem_nil] at h3
    rcases h3 with h | h | rfl
    · exact Or.inr (Or.inr h)
    · exact nomatch h
    · exact absurd rfl hz.1.1.2

theorem rankLt_freeVars (c r : Term) (z : Nat) (hz : z ∈ (RankLt c r).freeVars) : z ∈ c.vars ∨ z ∈ r.vars := by
  simp only [RankLt, Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  rcases hz.1 with h1 | h2
  · have h := (pairT_vars c (.var fb0) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
    simp only [Term.vars, List.mem_singleton] at h; rcases h with h | rfl; exact Or.inl h; exact absurd rfl hz.2
  · simp only [Term.vars, List.mem_singleton] at h2; rcases h2 with rfl | h; exact absurd rfl hz.2; exact Or.inr h

theorem rankLe_freeVars (c r : Term) (z : Nat) (hz : z ∈ (RankLe c r).freeVars) : z ∈ c.vars ∨ z ∈ r.vars := by
  simp only [RankLe, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  rcases hz.1 with h1 | h2
  · have h := (pairT_vars c (.var fb0) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
    simp only [Term.vars, List.mem_singleton] at h; rcases h with h | rfl; exact Or.inl h; exact absurd rfl hz.2
  · simp only [Term.vars, List.mem_singleton] at h2; rcases h2 with rfl | h; exact absurd rfl hz.2; exact Or.inr h

theorem valid_pure_normLeP {bound : List Nat} {p α s : Term}
    (hp : ∀ x ∈ p.vars, x = hornV ∨ x ∈ bound) (ha : ∀ x ∈ α.vars, x = hornV ∨ x ∈ bound)
    (hs : ∀ x ∈ s.vars, x = hornV ∨ x ∈ bound) : HornBody.Valid bound (.pure (NormLeP p α s)) :=
  ⟨normLeP_boundIn p α s, fun z hz => by rcases normLeP_freeVars p α s z hz with h | h | h; exact hp z h; exact ha z h; exact hs z h⟩

theorem valid_pure_withinBoundP {bound : List Nat} {p s n : Term}
    (hp : ∀ x ∈ p.vars, x = hornV ∨ x ∈ bound) (hs : ∀ x ∈ s.vars, x = hornV ∨ x ∈ bound)
    (hn : ∀ x ∈ n.vars, x = hornV ∨ x ∈ bound) : HornBody.Valid bound (.pure (WithinBoundP p s n)) :=
  ⟨withinBoundP_boundIn p s n, fun z hz => by rcases withinBoundP_freeVars p s n z hz with h | h | h; exact hp z h; exact hs z h; exact hn z h⟩

theorem valid_pure_rankLt {bound : List Nat} {c r : Term}
    (hc : ∀ x ∈ c.vars, x = hornV ∨ x ∈ bound) (hr : ∀ x ∈ r.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (RankLt c r)) :=
  ⟨rankLt_boundIn c r, fun z hz => (rankLt_freeVars c r z hz).elim (hc z) (hr z)⟩

theorem valid_pure_rankLe {bound : List Nat} {c r : Term}
    (hc : ∀ x ∈ c.vars, x = hornV ∨ x ∈ bound) (hr : ∀ x ∈ r.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (RankLe c r)) :=
  ⟨rankLe_boundIn c r, fun z hz => (rankLe_freeVars c r z hz).elim (hc z) (hr z)⟩

theorem normLeP_intro {Γ : List Form} {ctx cap α s : Term}
    (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (hn : Prov Γ (NormLeO α (.add s (.add cap (.num 4))))) : Prov Γ (NormLeP (pairT ctx cap) α s) := by
  refine exI_b fb0 ctx _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _))) hctx ?_
  simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, Code.pairT_subst,
    normLeO_subst (x := fb0) (Or.inl (by omega)), Term.subst, Term.num, ↓reduceIte, show fb1 ≠ fb0 by omega,
    term_subst_of_not_free ctx fb0 ctx (termBelow_not_mem hctx (by omega)), term_subst_of_not_free cap fb0 ctx (termBelow_not_mem hcap (by omega)),
    term_subst_of_not_free α fb0 ctx (termBelow_not_mem ha (by omega)), term_subst_of_not_free s fb0 ctx (termBelow_not_mem hs (by omega))]
  refine exI_b fb1 cap _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _)) hcap ?_
  simp only [form_subst_and, Form.subst, Code.pairT_subst, normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free ctx fb1 cap (termBelow_not_mem hctx (by omega)), term_subst_of_not_free cap fb1 cap (termBelow_not_mem hcap (by omega)),
    term_subst_of_not_free α fb1 cap (termBelow_not_mem ha (by omega)), term_subst_of_not_free s fb1 cap (termBelow_not_mem hs (by omega))]
  exact andI (eqRefl _) hn

theorem normLeP_elim {Γ : List Form} {ctx cap α s : Term}
    (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (h : Prov Γ (NormLeP (pairT ctx cap) α s)) : Prov Γ (NormLeO α (.add s (.add cap (.num 4)))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (NormLeP (pairT (.var 0) (.var 1)) (.var 2) (.var 3))
      (NormLeO (.var 2) (.add (.var 3) (.add (.var 1) (.num 4))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _)) (ctxFreeBelow_nil 10)
      (allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_add (termBelow_var (x := 3) (by omega)) (termBelow_add (termBelow_var (x := 1) (by omega)) (termBelow_num 10 4)))))
      (fun z hz => by rcases normLeP_freeVars (pairT (.var 0) (.var 1)) (.var 2) (.var 3) z hz with h | h | h; simp [pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> omega; simp [Term.vars] at h; omega; simp [Term.vars] at h; omega) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    exact normLeO_congr (tbV8 2) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
      (tbV8 2) (termBelow_add (tbV8 3) (termBelow_add (tbV8 1) (termBelow_num 800 4)))
      (eqRefl _) (congrAddR (.var 3) (congrAddL (.num 4) (eqSymm (pair_injR (andEL assumeHead))))) (andER assumeHead)
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (normLeP_boundIn _ _ _) (normLeO_boundIn _ _)) hctx hcap ha hs
  simp only [Form.subst, Code.pairT_subst,
    normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    normLeP_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 2) (Or.inl (by omega)), normLeO_subst (x := 3) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)), normLeO_subst (x := 908) (Or.inr (by omega)), normLeO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free ctx 907 cap (termBelow_not_mem hctx (by omega)), term_subst_of_not_free ctx 908 α (termBelow_not_mem hctx (by omega)), term_subst_of_not_free ctx 909 s (termBelow_not_mem hctx (by omega)),
    term_subst_of_not_free cap 908 α (termBelow_not_mem hcap (by omega)), term_subst_of_not_free cap 909 s (termBelow_not_mem hcap (by omega)),
    term_subst_of_not_free α 909 s (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem normLeP_mono_s {Γ : List Form} {p α s1 s2 : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 α) (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2)
    (hra : Prov Γ (IsRawE0 α)) (hle : Prov Γ (.le s1 s2)) (hn : Prov Γ (NormLeP p α s1)) : Prov Γ (NormLeP p α s2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsRawE0 (.var 1)) (.imp (.le (.var 2) (.var 3)) (.imp (NormLeP (.var 0) (.var 1) (.var 2)) (NormLeP (.var 0) (.var 1) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _))
      (ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))
        (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 10)))
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 1) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 1) (.var 2) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    suffices h : Prov _ ((NormLeP (.var 0) (.var 1) (.var 3)).subst 0 (.var 0)) by
      simpa only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega] using h
    refine eqSubstCtx 0 (pairT (.var 10) (.var 11)) (.var 0) (NormLeP (.var 0) (.var 1) (.var 3))
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) (termBelow_pairT (tbV8 10) (tbV8 11))) (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (eqSymm (andEL assumeHead)) ?_
    simp only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega]
    exact normLeP_intro (tbV8 10) (tbV8 11) (tbV8 1) (tbV8 3)
      (normLeO_mono (tbV8 1) (termBelow_add (tbV8 2) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (weakHead (weakHead assumeHead)) (addLeAddR (.add (.var 11) (.num 4)) (weakHead assumeHead)) (andER assumeHead))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (normLeP_boundIn _ _ _) (normLeP_boundIn _ _ _)))) hp ha hs1 hs2
  simp only [Form.subst, subst_le,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    normLeP_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free p 907 α (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 908 s1 (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 909 s2 (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free α 908 s1 (termBelow_not_mem ha (by omega)), term_subst_of_not_free α 909 s2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free s1 909 s2 (termBelow_not_mem hs1 (by omega))] at hi
  exact impE (impE (impE hi hra) hle) hn

theorem normLeP_omegaPow {Γ : List Form} {p α s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (hn : Prov Γ (NormLeP p α s)) : Prov Γ (NormLeP p (omegaPowO α) s) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (NormLeP (.var 0) (.var 1) (.var 2)) (NormLeP (.var 0) (omegaPowO (.var 1)) (.var 2)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _)) (ctxFreeBelow_nil 10)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (omegaPowO (.var 1)) (.var 2) z hz with h | h | h; simp [Term.vars] at h; omega; simp [consO_vars, Term.vars] at h; omega; simp [Term.vars] at h; omega)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 1) (.var 2) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    suffices h : Prov _ ((NormLeP (.var 0) (omegaPowO (.var 1)) (.var 2)).subst 0 (.var 0)) by
      simpa only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega] using h
    refine eqSubstCtx 0 (pairT (.var 10) (.var 11)) (.var 0) (NormLeP (.var 0) (omegaPowO (.var 1)) (.var 2))
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) (termBelow_pairT (tbV8 10) (tbV8 11))) (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (eqSymm (andEL assumeHead)) ?_
    simp only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega]
    exact normLeP_intro (tbV8 10) (tbV8 11) (termBelow_omegaPowO (tbV8 1)) (tbV8 2)
      (normLeO_omegaPow (tbV8 1) (termBelow_add (tbV8 2) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (leTransCtx (succLeOfLt (zeroLtSucc (.num 3))) (leTransCtx (rightLeAdd (.var 11) (.num 4)) (rightLeAdd (.var 2) (.add (.var 11) (.num 4)))))
        (andER assumeHead))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (normLeP_boundIn _ _ _) (normLeP_boundIn _ _ _)) hp ha hs
  simp only [Form.subst, consO_subst,
    normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free p 907 α (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 908 s (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free α 908 s (termBelow_not_mem ha (by omega))] at hi
  exact impE hi hn

theorem normLeP_consO_of_le {Γ : List Form} {p μ b s : Term}
    (hp : TermBelow 800 p) (hμ : TermBelow 800 μ) (hb : TermBelow 800 b) (hs : TermBelow 800 s)
    (hrμ : Prov Γ (IsRawE0 μ)) (hrb : Prov Γ (IsRawE0 b)) (hle : Prov Γ (LeO b (omegaPowO μ)))
    (hnμ : Prov Γ (NormLeP p μ s)) (hnb : Prov Γ (NormLeP p b s)) : Prov Γ (NormLeP p (consO μ b) s) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsRawE0 (.var 1)) (.imp (IsRawE0 (.var 2))
      (.imp (LeO (.var 2) (omegaPowO (.var 1))) (.imp (NormLeP (.var 0) (.var 1) (.var 3))
      (.imp (NormLeP (.var 0) (.var 2) (.var 3)) (NormLeP (.var 0) (consO (.var 1) (.var 2)) (.var 3))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_))))))))
    have hCtx4 : CtxFreeBelow 4 [NormLeP (.var 0) (.var 1) (.var 3), LeO (.var 2) (omegaPowO (.var 1)), IsRawE0 (.var 2), IsRawE0 (.var 1)] :=
      ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 1) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (ctxFreeBelow_cons (allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (x := 2) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 1) (by omega))) (termBelow_zero 4)))
          (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 1) (by omega)))))
          (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 2) (by omega)))
            (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 4))))
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _)) (ctxFreeBelow_mono (N := 10) (by omega) hCtx4)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (consO (.var 1) (.var 2)) (.var 3) z hz with h | h | h; simp [Term.vars] at h; omega; simp [consO_vars, Term.vars] at h; rcases h with rfl | rfl <;> omega; simp [Term.vars] at h; omega)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 2) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    suffices h : Prov _ ((NormLeP (.var 0) (consO (.var 1) (.var 2)) (.var 3)).subst 0 (.var 0)) by
      simpa only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega] using h
    refine eqSubstCtx 0 (pairT (.var 10) (.var 11)) (.var 0) (NormLeP (.var 0) (consO (.var 1) (.var 2)) (.var 3))
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) (termBelow_pairT (tbV8 10) (tbV8 11))) (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (eqSymm (andEL assumeHead)) ?_
    simp only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega]
    refine normLeP_intro (tbV8 10) (tbV8 11) (termBelow_consO (tbV8 1) (tbV8 2)) (tbV8 3)
      (normLeO_omegaPow_add_of_le (tbV8 1) (tbV8 2) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4))) (termBelow_consO (tbV8 1) (tbV8 2))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead))
        (leTransCtx (succLeOfLt (succLtSucc (zeroLtSucc (.num 2)))) (leTransCtx (rightLeAdd (.var 11) (.num 4)) (rightLeAdd (.var 3) (.add (.var 11) (.num 4)))))
        (normLeP_elim (tbV8 10) (tbV8 11) (tbV8 1) (tbV8 3) ?_)
        (andER assumeHead)
        (addO_omegaPow_of_le (tbV8 1) (tbV8 2) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead))))
    suffices h1 : Prov _ ((NormLeP (.var 0) (.var 1) (.var 3)).subst 0 (pairT (.var 10) (.var 11))) by
      simpa only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega] using h1
    refine eqSubstCtx 0 (.var 0) (pairT (.var 10) (.var 11)) (NormLeP (.var 0) (.var 1) (.var 3))
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (safe_of_boundIn_below (normLeP_boundIn _ _ _) (termBelow_pairT (tbV8 10) (tbV8 11))) (andEL assumeHead) ?_
    simp only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega]
    exact weakHead assumeHead
  have hi := inst0123 (Γ := Γ) hClosed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (normLeP_boundIn _ _ _) (normLeP_boundIn _ _ _)))))) hp hμ hb hs
  simp only [Form.subst, form_subst_or, consO_subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    normLeP_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free p 907 μ (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 908 b (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 909 s (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free μ 908 b (termBelow_not_mem hμ (by omega)), term_subst_of_not_free μ 909 s (termBelow_not_mem hμ (by omega)),
    term_subst_of_not_free b 909 s (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hrμ) hrb) hle) hnμ) hnb

theorem normLeP_addOne {Γ : List Form} {p a b s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hs : TermBelow 800 s)
    (hra : Prov Γ (IsRawE0 a)) (hn : Prov Γ (NormLeP p a s)) (hadd : Prov Γ (AddO a oneO b)) :
    Prov Γ (NormLeP p b (.succ s)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsRawE0 (.var 1)) (.imp (AddO (.var 1) oneO (.var 2))
      (.imp (NormLeP (.var 0) (.var 1) (.var 3)) (NormLeP (.var 0) (.var 2) (.succ (.var 3)))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    have hCtx4 : CtxFreeBelow 4 [AddO (.var 1) oneO (.var 2), IsRawE0 (.var 1)] :=
      ctxFreeBelow_cons (allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_var (x := 1) (by omega)) (termBelow_oneO 4) (termBelow_var (x := 2) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 4))
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _)) (ctxFreeBelow_mono (N := 10) (by omega) hCtx4)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 2) (.succ (.var 3)) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 1) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    suffices h : Prov _ ((NormLeP (.var 0) (.var 2) (.succ (.var 3))).subst 0 (.var 0)) by
      simpa only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega] using h
    refine eqSubstCtx 0 (pairT (.var 10) (.var 11)) (.var 0) (NormLeP (.var 0) (.var 2) (.succ (.var 3)))
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) (termBelow_pairT (tbV8 10) (tbV8 11))) (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (eqSymm (andEL assumeHead)) ?_
    simp only [normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega]
    exact normLeP_intro (tbV8 10) (tbV8 11) (tbV8 2) (termBelow_succ (tbV8 3))
      (normLeO_congr (tbV8 2) (termBelow_succ (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4))))
        (tbV8 2) (termBelow_add (termBelow_succ (tbV8 3)) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (eqRefl _) (eqSymm (succAdd (.var 3) (.add (.var 11) (.num 4))))
        (normLeO_addOne (tbV8 1) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4))) (tbV8 2)
          (weakHead (weakHead assumeHead)) (andER assumeHead) (weakHead assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (normLeP_boundIn _ _ _) (normLeP_boundIn _ _ _)))) hp ha hb hs
  simp only [Form.subst, consO_subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)), addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)), addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)),
    normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    normLeP_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free p 907 a (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 908 b (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 909 s (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 909 s (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 909 s (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE hi hra) hadd) hn

theorem withinBoundP_mono_s {Γ : List Form} {p s1 s2 n : Term}
    (hp : TermBelow 800 p) (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2) (hn : TermBelow 800 n)
    (hle : Prov Γ (.le s1 s2)) (hw : Prov Γ (WithinBoundP p s1 n)) : Prov Γ (WithinBoundP p s2 n) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.le (.var 1) (.var 2)) (.imp (WithinBoundP (.var 0) (.var 1) (.var 3)) (WithinBoundP (.var 0) (.var 2) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    refine exE3_low_head fb0 fb1 fb2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
      (ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 10))
      (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 2) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 1) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp only [form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega,
      show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega,
      show fb1 ≠ fb0 by omega, show fb2 ≠ fb0 by omega, show fb2 ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
    have hCtx13 : CtxFreeBelow 13 _ := ctxFreeBelow_cons
      (allFreeBelow_and (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))))
        (allFreeBelow_and (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_mul (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))) (termBelow_succ (termBelow_succ (termBelow_var (x := 11) (by omega))))) (termBelow_var (x := 12) (by omega))))
          (allFreeBelow_le (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 12) (by omega)))))
      (ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 13))
    refine exE1_low hv0 13 (pow2O_total (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 2))) (termBelow_succ (termBelow_succ (tbV8 11)))))
      (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _) hCtx13
      (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 2) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.mul (.succ (.succ (.var 2))) (.succ (.succ (.var 11)))) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
        simp only [Term.vars, List.mem_append, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (2 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega]
    refine exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))))) (tbV8 10) ?_
    simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_ex_ne (show fb2 ≠ fb0 by omega), form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst (x := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega, show fb2 ≠ fb0 by omega]
    refine exI_b fb1 (.var 11) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))) (tbV8 11) ?_
    simp only [form_subst_ex_ne (show fb2 ≠ fb1 by omega), form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega, show fb2 ≠ fb1 by omega]
    refine exI_b fb2 (.var 13) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) (tbV8 13) ?_
    simp only [form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst (x := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
    exact andI (andEL (weakHead assumeHead)) (andI assumeHead
      (leTransCtx (andER (andER (weakHead assumeHead)))
        (pow2O_mono (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 1))) (termBelow_succ (termBelow_succ (tbV8 11))))
          (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 2))) (termBelow_succ (termBelow_succ (tbV8 11)))) (tbV8 12) (tbV8 13)
          (mulLeMulR (.succ (.succ (.var 11))) (succLeOfLt (succLtSucc (leLtTransCtx (weakHead (weakHead assumeHead)) (ltSuccSelf _)))))
          (andEL (andER (weakHead assumeHead))) assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (withinBoundP_boundIn _ _ _) (withinBoundP_boundIn _ _ _))) hp hs1 hs2 hn
  simp only [Form.subst, subst_le,
    withinBoundP_subst (z := 0) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 2) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 3) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 907) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    withinBoundP_subst (z := 908) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 909) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free p 907 s1 (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 908 s2 (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 909 n (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free s1 908 s2 (termBelow_not_mem hs1 (by omega)), term_subst_of_not_free s1 909 n (termBelow_not_mem hs1 (by omega)),
    term_subst_of_not_free s2 909 n (termBelow_not_mem hs2 (by omega))] at hi
  exact impE (impE hi hle) hw

theorem stepBoundP_succ_of_normLeP {Γ : List Form} {p α s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (hn : Prov Γ (NormLeP p α s)) : Prov Γ (StepBoundP p s (.succ s)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (NormLeP (.var 0) (.var 1) (.var 2)) (StepBoundP (.var 0) (.var 2) (.succ (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _)) (ctxFreeBelow_nil 10)
      (fun z hz => by rcases stepBoundP_freeVars (.var 0) (.var 2) (.succ (.var 2)) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 1) (.var 2) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons
      (allFreeBelow_and (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))))
        (allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (x := 1) (by omega)) (termBelow_add (termBelow_var (x := 2) (by omega)) (termBelow_add (termBelow_var (x := 11) (by omega)) (termBelow_num 12 4))))))
      (ctxFreeBelow_nil 12)
    refine exE1_low hv0 12 (pow2O_total (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 2))) (termBelow_succ (termBelow_succ (tbV8 11)))))
      (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _) hCtx12
      (fun z hz => by rcases stepBoundP_freeVars (.var 0) (.var 2) (.succ (.var 2)) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.mul (.succ (.succ (.var 2))) (.succ (.succ (.var 11)))) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
        simp only [Term.vars, List.mem_append, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (2 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega]
    refine exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))))) (tbV8 10) ?_
    simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_ex_ne (show fb2 ≠ fb0 by omega), form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst (x := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega, show fb2 ≠ fb0 by omega]
    refine exI_b fb1 (.var 11) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))) (tbV8 11) ?_
    simp only [form_subst_ex_ne (show fb2 ≠ fb1 by omega), form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega, show fb2 ≠ fb1 by omega]
    refine exI_b fb2 (.var 12) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) (tbV8 12) ?_
    simp only [form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst (x := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
    -- s + 1 ≤ (s + 2) ≤ (s + 2) * (cap + 2) < b ≤ 8 * b
    exact andI (andEL (weakHead assumeHead)) (andI assumeHead
      (leTransCtx (leOfLt (ltSuccSelf (.succ (.var 2))))
        (leTransCtx
          (leRwL _ (eqTrans (mulSucc (.succ (.succ (.var 2))) .zero) (eqTrans (congrAddL _ (mulZero _)) (zeroAdd _)))
            (mulLeMulL (.succ (.succ (.var 2))) (succLeOfLt (zeroLtSucc (.succ (.var 11))))))
          (leTransCtx (leOfLt (pow2O_gt (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 2))) (termBelow_succ (termBelow_succ (tbV8 11)))) (tbV8 12) assumeHead))
            (leRwL _ (eqTrans (succMul .zero (.var 12)) (eqTrans (congrAddL _ (zeroMul _)) (zeroAdd _)))
              (mulLeMulR (.var 12) (succLeOfLt (zeroLtSucc (.num 7)))))))))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (normLeP_boundIn _ _ _) (stepBoundP_boundIn _ _ _)) hp ha hs
  simp only [Form.subst,
    normLeP_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)),
    normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), normLeP_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    stepBoundP_subst (z := 0) (by omega) (by omega) (by omega) (Or.inl (by omega)), stepBoundP_subst (z := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)), stepBoundP_subst (z := 2) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), stepBoundP_subst (z := 907) (by omega) (by omega) (by omega) (Or.inr (by omega)), stepBoundP_subst (z := 908) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free p 907 α (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 908 s (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free α 908 s (termBelow_not_mem ha (by omega))] at hi
  exact impE hi hn

theorem rankLt_intro {Γ : List Form} {c k r : Term} (hc : TermBelow 800 c) (hk : TermBelow 800 k) (hr : TermBelow 800 r)
    (hrk : Prov Γ (RankF c k)) (hlt : Prov Γ (.lt k r)) : Prov Γ (RankLt c r) := by
  refine exI_b fb0 k _ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _)) hk ?_
  simp only [form_subst_and, Form.subst, rankF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free c fb0 k (termBelow_not_mem hc (by omega)), term_subst_of_not_free r fb0 k (termBelow_not_mem hr (by omega))]
  exact andI hrk hlt

theorem rankLe_intro {Γ : List Form} {c k r : Term} (hc : TermBelow 800 c) (hk : TermBelow 800 k) (hr : TermBelow 800 r)
    (hrk : Prov Γ (RankF c k)) (hle : Prov Γ (.le k r)) : Prov Γ (RankLe c r) := by
  refine exI_b fb0 k _ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _)) hk ?_
  simp only [form_subst_and, subst_le, rankF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free c fb0 k (termBelow_not_mem hc (by omega)), term_subst_of_not_free r fb0 k (termBelow_not_mem hr (by omega))]
  exact andI hrk hle

theorem rankLt_zero_false {Γ : List Form} {c : Term} (hc : TermBelow 800 c) (h : Prov Γ (RankLt c .zero)) : Prov Γ Form.bot := by
  have hClosed : Derives (.all 0 (.imp (RankLt (.var 0) .zero) Form.bot)) := by
    refine allI 0 (freshInCtx_nil _) (impI ?_)
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _))
      (ctxFreeBelow_nil 10) (allFreeBelow_neg (allFreeBelow_eq (termBelow_zero 10) (termBelow_zero 10)))
      (fun z hz => by rcases rankLt_freeVars (.var 0) .zero z hz with h | h <;> simp [Term.vars] at h; omega) ?_
    simp only [form_subst_and, Form.subst, rankF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega]
    exact negE (ltZeroCtx (.var 10)) (andER assumeHead)
  have hi := allE 0 c _ (safe_of_boundIn_below (allBoundIn_imp (rankLt_boundIn _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))) hc) (ofDerives (Γ := Γ) hClosed)
  simp only [Form.subst, rankLt_subst (z := 0) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact impE hi h

/-! ## 3. `ProofCode` Constructors (13 Disjoint Tags `0..12`) -/

abbrev pTrue : Term := tagT 0 .zero
abbrev pOr1 (a b d : Term) : Term := tagT 1 (pair3T a b d)
abbrev pOr2 (a b d : Term) : Term := tagT 2 (pair3T a b d)
abbrev pAnd (a b d1 d2 : Term) : Term := tagT 3 (pair4T a b d1 d2)
abbrev pEx (x a n d : Term) : Term := tagT 4 (pair4T x a n d)
abbrev pCut (c d1 d2 : Term) : Term := tagT 5 (pair3T c d1 d2)
abbrev pAllLeaf (x a tag : Term) : Term := tagT 6 (pair3T x a tag)
abbrev pLazy (tag : Term) : Term := tagT 7 tag
abbrev pInvAndL (a b d : Term) : Term := tagT 8 (pair3T a b d)
abbrev pInvAndR (a b d : Term) : Term := tagT 9 (pair3T a b d)
abbrev pAppAll (x a n d : Term) : Term := tagT 10 (pair4T x a n d)
abbrev pRed (μ c d1 d2 : Term) : Term := tagT 11 (pair4T μ c d1 d2)
abbrev pElim (d : Term) : Term := tagT 12 d

theorem pOr1_lt {Γ : List Form} (a b d : Term) : Prov Γ (.lt d (pOr1 a b d)) :=
  ltTransCtx (pair_snd_lt (pairT a b) d) (tag_arg_lt 1 _)
theorem pOr2_lt {Γ : List Form} (a b d : Term) : Prov Γ (.lt d (pOr2 a b d)) :=
  ltTransCtx (pair_snd_lt (pairT a b) d) (tag_arg_lt 2 _)
theorem pAnd_lt1 {Γ : List Form} (a b d1 d2 : Term) : Prov Γ (.lt d1 (pAnd a b d1 d2)) :=
  ltTransCtx (ltTransCtx (pair_snd_lt (pairT a b) d1) (pair_fst_lt (pair3T a b d1) d2)) (tag_arg_lt 3 _)
theorem pAnd_lt2 {Γ : List Form} (a b d1 d2 : Term) : Prov Γ (.lt d2 (pAnd a b d1 d2)) :=
  ltTransCtx (pair_snd_lt (pair3T a b d1) d2) (tag_arg_lt 3 _)
theorem pEx_lt {Γ : List Form} (x a n d : Term) : Prov Γ (.lt d (pEx x a n d)) :=
  ltTransCtx (pair_snd_lt (pair3T x a n) d) (tag_arg_lt 4 _)
theorem pCut_lt1 {Γ : List Form} (c d1 d2 : Term) : Prov Γ (.lt d1 (pCut c d1 d2)) :=
  ltTransCtx (ltTransCtx (pair_snd_lt c d1) (pair_fst_lt (pairT c d1) d2)) (tag_arg_lt 5 _)
theorem pCut_lt2 {Γ : List Form} (c d1 d2 : Term) : Prov Γ (.lt d2 (pCut c d1 d2)) :=
  ltTransCtx (pair_snd_lt (pairT c d1) d2) (tag_arg_lt 5 _)
theorem pInvAndL_lt {Γ : List Form} (a b d : Term) : Prov Γ (.lt d (pInvAndL a b d)) :=
  ltTransCtx (pair_snd_lt (pairT a b) d) (tag_arg_lt 8 _)
theorem pInvAndR_lt {Γ : List Form} (a b d : Term) : Prov Γ (.lt d (pInvAndR a b d)) :=
  ltTransCtx (pair_snd_lt (pairT a b) d) (tag_arg_lt 9 _)
theorem pAppAll_lt {Γ : List Form} (x a n d : Term) : Prov Γ (.lt d (pAppAll x a n d)) :=
  ltTransCtx (pair_snd_lt (pair3T x a n) d) (tag_arg_lt 10 _)
theorem pRed_lt1 {Γ : List Form} (μ c d1 d2 : Term) : Prov Γ (.lt d1 (pRed μ c d1 d2)) :=
  ltTransCtx (ltTransCtx (pair_snd_lt (pairT μ c) d1) (pair_fst_lt (pair3T μ c d1) d2)) (tag_arg_lt 11 _)
theorem pRed_lt2 {Γ : List Form} (μ c d1 d2 : Term) : Prov Γ (.lt d2 (pRed μ c d1 d2)) :=
  ltTransCtx (pair_snd_lt (pair3T μ c d1) d2) (tag_arg_lt 11 _)
theorem pElim_lt {Γ : List Form} (d : Term) : Prov Γ (.lt d (pElim d)) := tag_arg_lt 12 d

/-! ## 4. `IsAll h F` (Ground `All` Derivation Predicate) -/

def isAllBody : HornBody :=
  .or (hbExList [hv0, hv1, hv2] (.pure (.eq (.var hornV) (pairT (pAllLeaf (.var hv0) (.var hv1) (.var hv2)) (allF (.var hv0) (.var hv1))))))
  (.or (hbExList [hv0, hv1, hv2, hv3] (.and (.pure (.eq (.var hornV) (pairT (pInvAndL (.var hv0) (.var hv1) (.var hv2)) (.var hv3)))) (.req (pairT (.var hv2) (.var hv3)))))
  (.or (hbExList [hv0, hv1, hv2, hv3] (.and (.pure (.eq (.var hornV) (pairT (pInvAndR (.var hv0) (.var hv1) (.var hv2)) (.var hv3)))) (.req (pairT (.var hv2) (.var hv3)))))
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4] (.and (.pure (.eq (.var hornV) (pairT (pAppAll (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (.var hv4))))
        (.and (.pure (.neg (.eq (.var hv4) (allF (.var hv0) (.var hv1))))) (.req (pairT (.var hv3) (.var hv4))))))
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4] (.and (.pure (.eq (.var hornV) (pairT (pRed (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (.var hv4)))) (.req (pairT (.var hv3) (.var hv4)))))
       (hbExList [hv0, hv1] (.and (.pure (.eq (.var hornV) (pairT (pElim (.var hv0)) (.var hv1)))) (.req (pairT (.var hv0) (.var hv1)))))))))

theorem isAllBody_valid : isAllBody.Valid [] := by
  refine ⟨hbExList_valid [hv0, hv1, hv2] [] _ (by decide) (by decide) (by decide)
    (valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
      (valid_term_tag 6 (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
      (valid_term_tag 8 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))))), ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
      (valid_term_tag 8 (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
      (valid_term_var (Or.inr (by simp)))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
      (valid_term_tag 9 (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
      (valid_term_var (Or.inr (by simp)))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
      (valid_term_tag 10 (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
      (valid_term_var (Or.inr (by simp)))),
     ⟨valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_tag 8 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
      valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
      (valid_term_tag 11 (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
      (valid_term_var (Or.inr (by simp)))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩, ?_⟩
  exact hbExList_valid [hv0, hv1] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 12 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
     valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def IsAll (h f : Term) : Form := hornDerivable isAllBody (pairT h f)

theorem isAll_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (h f s : Term) :
    (IsAll h f).subst z s = IsAll (h.subst z s) (f.subst z s) := by
  simp only [IsAll, horn_subst isAllBody_valid hz, Code.pairT_subst]

theorem isAll_boundIn (h f : Term) : AllBoundIn 800 906 (IsAll h f) := hornDerivable_boundIn isAllBody_valid _

theorem isAll_congr {Γ : List Form} {h1 f1 h2 f2 : Term}
    (hh1 : TermBelow 800 h1) (hf1 : TermBelow 800 f1) (hh2 : TermBelow 800 h2) (hf2 : TermBelow 800 f2)
    (he1 : Prov Γ (.eq h1 h2)) (he2 : Prov Γ (.eq f1 f2)) (h : Prov Γ (IsAll h1 f1)) : Prov Γ (IsAll h2 f2) :=
  hornDerivable_congr isAllBody_valid (termBelow_pairT hh1 hf1) (termBelow_pairT hh2 hf2) (pair_congr he1 he2) h

theorem isAll_eval_subst (u : Term) :
    (isAllBody.eval (hornDerivable isAllBody)).subst hornV u =
      .or (exList [hv0, hv1, hv2] (.eq u (pairT (pAllLeaf (.var hv0) (.var hv1) (.var hv2)) (allF (.var hv0) (.var hv1)))))
      (.or (exList [hv0, hv1, hv2, hv3] (.and (.eq u (pairT (pInvAndL (.var hv0) (.var hv1) (.var hv2)) (.var hv3))) (IsAll (.var hv2) (.var hv3))))
      (.or (exList [hv0, hv1, hv2, hv3] (.and (.eq u (pairT (pInvAndR (.var hv0) (.var hv1) (.var hv2)) (.var hv3))) (IsAll (.var hv2) (.var hv3))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4] (.and (.eq u (pairT (pAppAll (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (.var hv4)))
            (.and (.neg (.eq (.var hv4) (allF (.var hv0) (.var hv1)))) (IsAll (.var hv3) (.var hv4)))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4] (.and (.eq u (pairT (pRed (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (.var hv4))) (IsAll (.var hv3) (.var hv4))))
           (exList [hv0, hv1] (.and (.eq u (pairT (pElim (.var hv0)) (.var hv1))) (IsAll (.var hv0) (.var hv1)))))))) := by
  conv => lhs; arg 1; arg 2; unfold isAllBody
  simp only [HornBody.eval, exList_eval, exList, form_subst_or,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, horn_subst isAllBody_valid (x := hornV) (Or.inl (by omega)), IsAll,
    Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]

theorem isAll_allLeaf {Γ : List Form} {x a tag : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (ht : TermBelow 800 tag) :
    Prov Γ (IsAll (pAllLeaf x a tag) (allF x a)) := by
  refine horn_intro isAllBody_valid (termBelow_pairT (termBelow_tagT 6 (termBelow_pair3T hx ha ht)) (termBelow_allF hx ha)) ?_
  rw [isAll_eval_subst]; refine orIL ?_
  refine exI_list_b [hv0, hv1, hv2] [x, a, tag] _ rfl (by decide) (by decide) (by simp [hx, ha, ht]) (allBoundIn_eq _ _ _ _) ?_
  simp only [substTerms, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free x hv1 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free x hv2 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free tag hv0 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free tag hv1 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free tag hv2 _ (termBelow_not_mem ht (by omega))]
  exact eqRefl _

theorem isAll_invAndL {Γ : List Form} {a b d f : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d) (hf : TermBelow 800 f)
    (h : Prov Γ (IsAll d f)) : Prov Γ (IsAll (pInvAndL a b d) f) := by
  refine horn_intro isAllBody_valid (termBelow_pairT (termBelow_tagT 8 (termBelow_pair3T ha hb hd)) hf) ?_
  rw [isAll_eval_subst]; refine orIR (orIL ?_)
  refine exI_list_b [hv0, hv1, hv2, hv3] [a, b, d, f] _ rfl (by decide) (by decide) (by simp [ha, hb, hd, hf]) (allBoundIn_and (allBoundIn_eq _ _ _ _) (isAll_boundIn _ _)) ?_
  simp only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free d hv0 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv1 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv2 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv3 _ (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free f hv0 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv1 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv2 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv3 _ (termBelow_not_mem hf (by omega))]
  exact andI (eqRefl _) h

theorem isAll_invAndR {Γ : List Form} {a b d f : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d) (hf : TermBelow 800 f)
    (h : Prov Γ (IsAll d f)) : Prov Γ (IsAll (pInvAndR a b d) f) := by
  refine horn_intro isAllBody_valid (termBelow_pairT (termBelow_tagT 9 (termBelow_pair3T ha hb hd)) hf) ?_
  rw [isAll_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_list_b [hv0, hv1, hv2, hv3] [a, b, d, f] _ rfl (by decide) (by decide) (by simp [ha, hb, hd, hf]) (allBoundIn_and (allBoundIn_eq _ _ _ _) (isAll_boundIn _ _)) ?_
  simp only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free d hv0 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv1 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv2 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv3 _ (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free f hv0 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv1 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv2 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv3 _ (termBelow_not_mem hf (by omega))]
  exact andI (eqRefl _) h

theorem isAll_appAll {Γ : List Form} {x a n d f : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hn : TermBelow 800 n) (hd : TermBelow 800 d) (hf : TermBelow 800 f)
    (hne : Prov Γ (.neg (.eq f (allF x a)))) (h : Prov Γ (IsAll d f)) : Prov Γ (IsAll (pAppAll x a n d) f) := by
  refine horn_intro isAllBody_valid (termBelow_pairT (termBelow_tagT 10 (termBelow_pair4T hx ha hn hd)) hf) ?_
  rw [isAll_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4] [x, a, n, d, f] _ rfl (by decide) (by decide) (by simp [hx, ha, hn, hd, hf])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (isAll_boundIn _ _))) ?_
  simp only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)), isAll_subst (z := hv4) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free x hv1 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free x hv2 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free x hv3 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free x hv4 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a hv4 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free n hv0 _ (termBelow_not_mem hn (by omega)), term_subst_of_not_free n hv1 _ (termBelow_not_mem hn (by omega)), term_subst_of_not_free n hv2 _ (termBelow_not_mem hn (by omega)), term_subst_of_not_free n hv3 _ (termBelow_not_mem hn (by omega)), term_subst_of_not_free n hv4 _ (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free d hv0 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv1 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv2 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv3 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv4 _ (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free f hv0 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv1 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv2 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv3 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv4 _ (termBelow_not_mem hf (by omega))]
  exact andI (eqRefl _) (andI hne h)

theorem isAll_red {Γ : List Form} {μ c d1 d2 f : Term} (hμ : TermBelow 800 μ) (hc : TermBelow 800 c) (hd1 : TermBelow 800 d1) (hd2 : TermBelow 800 d2) (hf : TermBelow 800 f)
    (h : Prov Γ (IsAll d2 f)) : Prov Γ (IsAll (pRed μ c d1 d2) f) := by
  refine horn_intro isAllBody_valid (termBelow_pairT (termBelow_tagT 11 (termBelow_pair4T hμ hc hd1 hd2)) hf) ?_
  rw [isAll_eval_subst]; refine orIR (orIR (orIR (orIR (orIL ?_))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4] [μ, c, d1, d2, f] _ rfl (by decide) (by decide) (by simp [hμ, hc, hd1, hd2, hf])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (isAll_boundIn _ _)) ?_
  simp only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)), isAll_subst (z := hv4) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free μ hv0 _ (termBelow_not_mem hμ (by omega)), term_subst_of_not_free μ hv1 _ (termBelow_not_mem hμ (by omega)), term_subst_of_not_free μ hv2 _ (termBelow_not_mem hμ (by omega)), term_subst_of_not_free μ hv3 _ (termBelow_not_mem hμ (by omega)), term_subst_of_not_free μ hv4 _ (termBelow_not_mem hμ (by omega)),
    term_subst_of_not_free c hv0 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free c hv1 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free c hv2 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free c hv3 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free c hv4 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free d1 hv0 _ (termBelow_not_mem hd1 (by omega)), term_subst_of_not_free d1 hv1 _ (termBelow_not_mem hd1 (by omega)), term_subst_of_not_free d1 hv2 _ (termBelow_not_mem hd1 (by omega)), term_subst_of_not_free d1 hv3 _ (termBelow_not_mem hd1 (by omega)), term_subst_of_not_free d1 hv4 _ (termBelow_not_mem hd1 (by omega)),
    term_subst_of_not_free d2 hv0 _ (termBelow_not_mem hd2 (by omega)), term_subst_of_not_free d2 hv1 _ (termBelow_not_mem hd2 (by omega)), term_subst_of_not_free d2 hv2 _ (termBelow_not_mem hd2 (by omega)), term_subst_of_not_free d2 hv3 _ (termBelow_not_mem hd2 (by omega)), term_subst_of_not_free d2 hv4 _ (termBelow_not_mem hd2 (by omega)),
    term_subst_of_not_free f hv0 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv1 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv2 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv3 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv4 _ (termBelow_not_mem hf (by omega))]
  exact andI (eqRefl _) h

theorem isAll_elim {Γ : List Form} {d f : Term} (hd : TermBelow 800 d) (hf : TermBelow 800 f)
    (h : Prov Γ (IsAll d f)) : Prov Γ (IsAll (pElim d) f) := by
  refine horn_intro isAllBody_valid (termBelow_pairT (termBelow_tagT 12 hd) hf) ?_
  rw [isAll_eval_subst]; refine orIR (orIR (orIR (orIR (orIR ?_))))
  refine exI_list_b [hv0, hv1] [d, f] _ rfl (by decide) (by decide) (by simp [hd, hf]) (allBoundIn_and (allBoundIn_eq _ _ _ _) (isAll_boundIn _ _)) ?_
  simp only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free d hv0 _ (termBelow_not_mem hd (by omega)), term_subst_of_not_free d hv1 _ (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free f hv0 _ (termBelow_not_mem hf (by omega)), term_subst_of_not_free f hv1 _ (termBelow_not_mem hf (by omega))]
  exact andI (eqRefl _) h

/-- `IsAll h f` implies `∃ x a, f = allF x a` (hence `IsPosF f`). -/
theorem isAll_isAllF_closed :
    Derives (.all 0 (.all 1 (.imp (IsAll (.var 0) (.var 1)) (.ex fb0 (.ex fb1 (.eq (.var 1) (allF (.var fb0) (.var fb1)))))))) := by
  let Q : Form := .ex fb0 (.ex fb1 (.eq (.var 1) (allF (.var fb0) (.var fb1))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by simp [Q, Form.ex, boundVars] at hm
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_ex fun z hz => by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
    rcases hz.1 with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2
  have hQ2AtEq : ∀ h f, TermBelow 700 h → TermBelow 700 f →
      Q2At Q h f = .ex fb0 (.ex fb1 (.eq f (allF (.var fb0) (.var fb1)))) := fun h f hh hf => by
    simp only [Q2At, Q, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb1 ≠ 0 by omega),
      form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb1 ≠ 1 by omega),
      form_subst_ex_ne (show fb0 ≠ 700 by omega), form_subst_ex_ne (show fb1 ≠ 700 by omega),
      form_subst_ex_ne (show fb0 ≠ 701 by omega), form_subst_ex_ne (show fb1 ≠ 701 by omega),
      Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 700 by omega,
      show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 700 by omega, show fb0 ≠ 701 by omega,
      show fb1 ≠ 0 by omega, show fb1 ≠ 1 by omega, show fb1 ≠ 700 by omega, show fb1 ≠ 701 by omega]
  have hInd : Derives (.all 0 (.all 1 (.imp (IsAll (.var 0) (.var 1)) (Q2At Q (.var 0) (.var 1))))) := by
    refine horn_ind2_closed isAllBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval isAllBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb; have := p2_freeBelow1 hQ2 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((isAllBody.eval (fun u => .and (hornDerivable isAllBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (exList [hv0, hv1, hv2] (.eq (.var 1) (pairT (pAllLeaf (.var hv0) (.var hv1) (.var hv2)) (allF (.var hv0) (.var hv1)))))
        (.or (exList [hv0, hv1, hv2, hv3] (.and (.eq (.var 1) (pairT (pInvAndL (.var hv0) (.var hv1) (.var hv2)) (.var hv3))) (.and (IsAll (.var hv2) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv2) (.var hv3))))))
        (.or (exList [hv0, hv1, hv2, hv3] (.and (.eq (.var 1) (pairT (pInvAndR (.var hv0) (.var hv1) (.var hv2)) (.var hv3))) (.and (IsAll (.var hv2) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv2) (.var hv3))))))
        (.or (exList [hv0, hv1, hv2, hv3, hv4] (.and (.eq (.var 1) (pairT (pAppAll (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (.var hv4)))
              (.and (.neg (.eq (.var hv4) (allF (.var hv0) (.var hv1)))) (.and (IsAll (.var hv3) (.var hv4)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv3) (.var hv4)))))))
        (.or (exList [hv0, hv1, hv2, hv3, hv4] (.and (.eq (.var 1) (pairT (pRed (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (.var hv4))) (.and (IsAll (.var hv3) (.var hv4)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv3) (.var hv4))))))
             (exList [hv0, hv1] (.and (.eq (.var 1) (pairT (pElim (.var hv0)) (.var hv1))) (.and (IsAll (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1)))))))))) := by
      conv => lhs; arg 1; arg 2; unfold isAllBody
      simp only [HornBody.eval, exList_eval, exList, form_subst_or,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega),
        form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, horn_subst isAllBody_valid (x := hornV) (Or.inl (by omega)), IsAll,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head ?_ ?_ ?_ ?_ ?_ ?_
    · refine exE_list_700_head [hv0, hv1, hv2] [10, 11, 12] rfl (by decide) (by decide) (by decide) (by decide)
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx13 => ?_
      simp only [substVars, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by decide) hCtx13) (termBelow_tagT 6 (termBelow_pair3T (tbV7 10) (tbV7 11) (tbV7 12))) (termBelow_allF (tbV7 10) (tbV7 11)) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_tagT 6 (termBelow_pair3T (tbV7 10) (tbV7 11) (tbV7 12))) (termBelow_allF (tbV7 10) (tbV7 11))]
      refine exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) (tbV8 10) ?_
      simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ fb0 by omega, show (11 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega]
      refine exI_b fb1 (.var 11) _ (allBoundIn_eq _ _ _ _) (tbV8 11) ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (10 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega]
      exact eqRefl _
    · refine exE_list_700_head [hv0, hv1, hv2, hv3] [10, 11, 12, 13] rfl (by decide) (by decide) (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isAll_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx14 => ?_
      simp only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by decide) hCtx14) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 12) (tbV7 13)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by decide) hCtx14) (termBelow_tagT 8 (termBelow_pair3T (tbV7 10) (tbV7 11) (tbV7 12))) (tbV7 13) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT 8 (termBelow_pair3T (tbV7 10) (tbV7 11) (tbV7 12))) (tbV7 13)]; exact hIH
    · refine exE_list_700_head [hv0, hv1, hv2, hv3] [10, 11, 12, 13] rfl (by decide) (by decide) (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isAll_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx14 => ?_
      simp only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by decide) hCtx14) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 12) (tbV7 13)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by decide) hCtx14) (termBelow_tagT 9 (termBelow_pair3T (tbV7 10) (tbV7 11) (tbV7 12))) (tbV7 13) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT 9 (termBelow_pair3T (tbV7 10) (tbV7 11) (tbV7 12))) (tbV7 13)]; exact hIH
    · refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4] [10, 11, 12, 13, 14] rfl (by decide) (by decide) (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isAll_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx15 => ?_
      simp only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)), isAll_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by decide) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 13) (tbV7 14)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by decide) hCtx15) (termBelow_tagT 10 (termBelow_pair4T (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13))) (tbV7 14) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT 10 (termBelow_pair4T (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13))) (tbV7 14)]; exact hIH
    · refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4] [10, 11, 12, 13, 14] rfl (by decide) (by decide) (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isAll_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))) fun hCtx15 => ?_
      simp only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)), isAll_subst (z := hv2) (Or.inl (by omega)), isAll_subst (z := hv3) (Or.inl (by omega)), isAll_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by decide) hCtx15) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 13) (tbV7 14)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by decide) hCtx15) (termBelow_tagT 11 (termBelow_pair4T (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13))) (tbV7 14) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT 11 (termBelow_pair4T (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13))) (tbV7 14)]; exact hIH
    · refine exE_list_700_head [hv0, hv1] [10, 11] rfl (by decide) (by decide) (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isAll_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))) fun hCtx12 => ?_
      simp only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isAll_subst (z := hv0) (Or.inl (by omega)), isAll_subst (z := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by decide) hCtx12) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by decide) hCtx12) (termBelow_tagT 12 (tbV7 10)) (tbV7 11) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT 12 (tbV7 10)) (tbV7 11)]; exact hIH
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  have h0 := allE (Γ := [IsAll (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0
  rw [form_subst_self, hQ2AtEq _ _ (tbV7 0) (tbV7 1)] at h1
  exact impE h1 assumeHead

theorem isAll_isPosF {Γ : List Form} {h f : Term} (hh : TermBelow 800 h) (hf : TermBelow 800 f)
    (ha : Prov Γ (IsAll h f)) : Prov Γ (IsPosF f) := by
  have hi := inst01 (Γ := Γ) isAll_isAllF_closed (allBoundIn_imp (isAll_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)))) hh hf
  simp only [Form.subst, form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb1 ≠ 0 by omega),
    form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb1 ≠ 1 by omega),
    form_subst_ex_ne (show fb0 ≠ 906 by omega), form_subst_ex_ne (show fb1 ≠ 906 by omega),
    form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb1 ≠ 907 by omega), tagT_subst, Code.pairT_subst,
    isAll_subst (z := 0) (Or.inl (by omega)), isAll_subst (z := 1) (Or.inl (by omega)),
    isAll_subst (z := 906) (Or.inr (by omega)), isAll_subst (z := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega,
    show fb1 ≠ 0 by omega, show fb1 ≠ 1 by omega, show fb1 ≠ 906 by omega, show fb1 ≠ 907 by omega,
    term_subst_of_not_free h 907 f (termBelow_not_mem hh (by omega))] at hi
  exact orIR (orIR (impE hi ha))

/-! ## 5. `BuchholzOracle` and the 13-Clause `Valid` Relation -/

/-- Abstract finite-leaf oracle interface for `Valid`.
    `p` packs `(ctx, cap)` as `pairT ctx cap`. Both `AllLeaf` and `LazyLeaf` may use any Horn
    predicates and existential binders in `[820, 898]`, so substitution commutes for all
    `z < 820 ∨ z = hornV ∨ 906 ≤ z`. -/
structure BuchholzOracle where
  AllLeaf : Term → Term → Term → Term → Term → Term → Term → Term → Form
  LazyLeaf : Term → Term → Term → Term → Term → Term → Form
  allLeaf_boundIn : ∀ p tag x a Γ α r s, AllBoundIn 800 906 (AllLeaf p tag x a Γ α r s)
  lazyLeaf_boundIn : ∀ p tag Γ α r s, AllBoundIn 800 906 (LazyLeaf p tag Γ α r s)
  allLeaf_subst : ∀ {z : Nat}, z < 820 ∨ z = hornV ∨ 906 ≤ z →
    ∀ p tag x a Γ α r s u, (AllLeaf p tag x a Γ α r s).subst z u =
      AllLeaf (p.subst z u) (tag.subst z u) (x.subst z u) (a.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u)
  lazyLeaf_subst : ∀ {z : Nat}, z < 820 ∨ z = hornV ∨ 906 ≤ z →
    ∀ p tag Γ α r s u, (LazyLeaf p tag Γ α r s).subst z u =
      LazyLeaf (p.subst z u) (tag.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u)
  allLeaf_freeVars : ∀ p tag x a Γ α r s z, z ∈ (AllLeaf p tag x a Γ α r s).freeVars →
    z ∈ p.vars ∨ z ∈ tag.vars ∨ z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ Γ.vars ∨ z ∈ α.vars ∨ z ∈ r.vars ∨ z ∈ s.vars
  lazyLeaf_freeVars : ∀ p tag Γ α r s z, z ∈ (LazyLeaf p tag Γ α r s).freeVars →
    z ∈ p.vars ∨ z ∈ tag.vars ∨ z ∈ Γ.vars ∨ z ∈ α.vars ∨ z ∈ r.vars ∨ z ∈ s.vars
  allLeaf_congr : ∀ {Δ p1 t1 x1 a1 G1 α1 r1 s1 p2 t2 x2 a2 G2 α2 r2 s2},
    TermBelow 800 p1 → TermBelow 800 t1 → TermBelow 800 x1 → TermBelow 800 a1 → TermBelow 800 G1 → TermBelow 800 α1 → TermBelow 800 r1 → TermBelow 800 s1 →
    TermBelow 800 p2 → TermBelow 800 t2 → TermBelow 800 x2 → TermBelow 800 a2 → TermBelow 800 G2 → TermBelow 800 α2 → TermBelow 800 r2 → TermBelow 800 s2 →
    Prov Δ (.eq p1 p2) → Prov Δ (.eq t1 t2) → Prov Δ (.eq x1 x2) → Prov Δ (.eq a1 a2) → Prov Δ (.eq G1 G2) → Prov Δ (.eq α1 α2) → Prov Δ (.eq r1 r2) → Prov Δ (.eq s1 s2) →
    Prov Δ (AllLeaf p1 t1 x1 a1 G1 α1 r1 s1) → Prov Δ (AllLeaf p2 t2 x2 a2 G2 α2 r2 s2)
  lazyLeaf_congr : ∀ {Δ p1 t1 G1 α1 r1 s1 p2 t2 G2 α2 r2 s2},
    TermBelow 800 p1 → TermBelow 800 t1 → TermBelow 800 G1 → TermBelow 800 α1 → TermBelow 800 r1 → TermBelow 800 s1 →
    TermBelow 800 p2 → TermBelow 800 t2 → TermBelow 800 G2 → TermBelow 800 α2 → TermBelow 800 r2 → TermBelow 800 s2 →
    Prov Δ (.eq p1 p2) → Prov Δ (.eq t1 t2) → Prov Δ (.eq G1 G2) → Prov Δ (.eq α1 α2) → Prov Δ (.eq r1 r2) → Prov Δ (.eq s1 s2) →
    Prov Δ (LazyLeaf p1 t1 G1 α1 r1 s1) → Prov Δ (LazyLeaf p2 t2 G2 α2 r2 s2)
  allLeaf_weak : ∀ {Δ p tag x a G0 G α r s},
    TermBelow 800 p → TermBelow 800 tag → TermBelow 800 x → TermBelow 800 a → TermBelow 800 G0 → TermBelow 800 G → TermBelow 800 α → TermBelow 800 r → TermBelow 800 s →
    Prov Δ (SubL G0 G) → Prov Δ (AllLeaf p tag x a G0 α r s) → Prov Δ (AllLeaf p tag x a G α r s)
  lazyLeaf_weak : ∀ {Δ p tag G0 G α r s},
    TermBelow 800 p → TermBelow 800 tag → TermBelow 800 G0 → TermBelow 800 G → TermBelow 800 α → TermBelow 800 r → TermBelow 800 s →
    Prov Δ (SubL G0 G) → Prov Δ (LazyLeaf p tag G0 α r s) → Prov Δ (LazyLeaf p tag G α r s)
  allLeaf_mono_s : ∀ {Δ p tag x a G α r s1 s2},
    TermBelow 800 p → TermBelow 800 tag → TermBelow 800 x → TermBelow 800 a → TermBelow 800 G → TermBelow 800 α → TermBelow 800 r → TermBelow 800 s1 → TermBelow 800 s2 →
    Prov Δ (.le s1 s2) → Prov Δ (AllLeaf p tag x a G α r s1) → Prov Δ (AllLeaf p tag x a G α r s2)
  lazyLeaf_mono_s : ∀ {Δ p tag G α r s1 s2},
    TermBelow 800 p → TermBelow 800 tag → TermBelow 800 G → TermBelow 800 α → TermBelow 800 r → TermBelow 800 s1 → TermBelow 800 s2 →
    Prov Δ (.le s1 s2) → Prov Δ (LazyLeaf p tag G α r s1) → Prov Δ (LazyLeaf p tag G α r s2)

/-- 13-clause Horn body defining `Valid O p h Γ α r s`.
    Shared variable convention across clauses: `hv0 = p`, `hv1 = Γ`, `hv2 = α (or β/α0)`, `hv3 = r`, `hv4 = s`. -/
def validBody (O : BuchholzOracle) : HornBody :=
  -- 0. pTrue
  .or (hbExList [hv0, hv1, hv2, hv3, hv4]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) pTrue (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4))) (.pure (MemL trueF (.var hv1)))))))
  -- 1. pOr1 (hv5=A, hv6=B, hv7=d, hv8=α0)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pOr1 (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4)))
    (.and (.pure (MemL (orF (.var hv5) (.var hv6)) (.var hv1))) (.and (.pure (FormOk nilL (orF (.var hv5) (.var hv6))))
    (.and (.pure (AddOneLt (.var hv8) (.var hv2)))
          (.req (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv8) (.var hv3) (.var hv4))))))))))
  -- 2. pOr2 (hv5=A, hv6=B, hv7=d, hv8=α0)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pOr2 (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4)))
    (.and (.pure (MemL (orF (.var hv5) (.var hv6)) (.var hv1))) (.and (.pure (FormOk nilL (orF (.var hv5) (.var hv6))))
    (.and (.pure (AddOneLt (.var hv8) (.var hv2)))
          (.req (validTuple (.var hv0) (.var hv7) (consL (.var hv6) (.var hv1)) (.var hv8) (.var hv3) (.var hv4))))))))))
  -- 3. pAnd (hv5=A, hv6=B, hv7=d1, hv8=d2, hv9=α1, hv10=α2)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pAnd (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4)))
    (.and (.pure (MemL (andF (.var hv5) (.var hv6)) (.var hv1))) (.and (.pure (FormOk nilL (andF (.var hv5) (.var hv6))))
    (.and (.pure (LtO (.var hv9) (.var hv2))) (.and (.pure (LtO (.var hv10) (.var hv2)))
    (.and (.req (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
          (.req (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))))))))))))
  -- 4. pEx (hv5=x, hv6=A, hv7=n, hv8=d, hv9=α0, hv10=An)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pEx (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4)))
    (.and (.pure (MemL (exF (.var hv5) (.var hv6)) (.var hv1))) (.and (.pure (FormOk nilL (exF (.var hv5) (.var hv6))))
    (.and (.pure (WithinBoundP (.var hv0) (.var hv4) (.var hv7))) (.and (.pure (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv10)))
    (.and (.pure (AddOneLt (.var hv9) (.var hv2)))
          (.req (validTuple (.var hv0) (.var hv8) (consL (.var hv10) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))))))))))))
  -- 5. pCut (hv5=C, hv6=nC, hv7=d1, hv8=d2, hv9=α1, hv10=α2)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pCut (.var hv5) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4)))
    (.and (.pure (FormOk nilL (.var hv5))) (.and (.pure (NegF (.var hv5) (.var hv6))) (.and (.pure (RankLt (.var hv5) (.var hv3)))
    (.and (.pure (LtO (.var hv9) (.var hv2))) (.and (.pure (LtO (.var hv10) (.var hv2)))
    (.and (.req (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
          (.req (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))))))))))))
  -- 6. pAllLeaf (hv5=x, hv6=A, hv7=tag)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pAllLeaf (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4)))
    (.and (.pure (MemL (allF (.var hv5) (.var hv6)) (.var hv1))) (.and (.pure (FormOk nilL (allF (.var hv5) (.var hv6))))
          (.pure (O.AllLeaf (.var hv0) (.var hv7) (.var hv5) (.var hv6) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))))))))
  -- 7. pLazy (hv5=tag)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pLazy (.var hv5)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv2))) (.and (.pure (NormLeP (.var hv0) (.var hv2) (.var hv4)))
          (.pure (O.LazyLeaf (.var hv0) (.var hv5) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))))))
  -- 8. pInvAndL (hv5=A, hv6=B, hv7=d)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pInvAndL (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (MemL (.var hv5) (.var hv1))) (.and (.pure (FormOk nilL (andF (.var hv5) (.var hv6))))
          (.req (validTuple (.var hv0) (.var hv7) (consL (andF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))
  -- 9. pInvAndR (hv5=A, hv6=B, hv7=d)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pInvAndR (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (MemL (.var hv6) (.var hv1))) (.and (.pure (FormOk nilL (andF (.var hv5) (.var hv6))))
          (.req (validTuple (.var hv0) (.var hv7) (consL (andF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))
  -- 10. pAppAll (hv5=x, hv6=A, hv7=n, hv8=d, hv9=An)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pAppAll (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))
    (.and (.pure (WithinBoundP (.var hv0) (.var hv4) (.var hv7))) (.and (.pure (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv9)))
    (.and (.pure (MemL (.var hv9) (.var hv1))) (.and (.pure (FormOk nilL (allF (.var hv5) (.var hv6))))
          (.req (validTuple (.var hv0) (.var hv8) (consL (allF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))))
  -- 11. pRed (hv2=β, hv5=μ, hv6=C, hv7=nC, hv8=d1, hv9=d2, hv10=α1)
  (.or (hbExList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pRed (.var hv5) (.var hv6) (.var hv8) (.var hv9)) (.var hv1) (consO (.var hv5) (.var hv2)) (.var hv3) (.var hv4))))
    (.and (.pure (IsCNF (.var hv5))) (.and (.pure (NormLeP (.var hv0) (.var hv5) (.var hv4)))
    (.and (.pure (IsPosF (.var hv6))) (.and (.pure (FormOk nilL (.var hv6))) (.and (.pure (NegF (.var hv6) (.var hv7)))
    (.and (.pure (RankLe (.var hv6) (.var hv3))) (.and (.pure (LeO (.var hv10) (omegaPowO (.var hv5)))) (.and (.pure (LeO (.var hv2) (omegaPowO (.var hv5))))
    (.and (.req (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))
          (.req (validTuple (.var hv0) (.var hv9) (consL (.var hv7) (.var hv1)) (.var hv2) (.var hv3) (.var hv4))))))))))))))
  -- 12. pElim (hv2=α0, hv5=d)
       (hbExList [hv0, hv1, hv2, hv3, hv4, hv5]
    (.and (.pure (.eq (.var hornV) (validTuple (.var hv0) (pElim (.var hv5)) (.var hv1) (omegaPowO (.var hv2)) (.var hv3) (.var hv4))))
          (.req (validTuple (.var hv0) (.var hv5) (.var hv1) (.var hv2) (.succ (.var hv3)) (.var hv4))))))))))))))))

theorem validBody_valid (O : BuchholzOracle) : (validBody O).Valid [] := by
  have v := fun {b : List Nat} {x : Nat} (hx : x ∈ b) => valid_term_var (Or.inr hx)
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 0 valid_term_zero) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
      valid_pure_horn memLBody_valid (valid_term_pair (valid_term_tag 0 valid_term_zero) (v (by simp)))⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 1 (valid_term_pair3 (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (valid_term_tag 7 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 7 (valid_term_pair (v (by simp)) (v (by simp))))),
     ⟨valid_pure_addOneLt (v (by simp)) (v (by simp)),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 2 (valid_term_pair3 (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (valid_term_tag 7 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 7 (valid_term_pair (v (by simp)) (v (by simp))))),
     ⟨valid_pure_addOneLt (v (by simp)) (v (by simp)),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 3 (valid_term_pair4 (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (valid_term_tag 6 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 6 (valid_term_pair (v (by simp)) (v (by simp))))),
     ⟨valid_pure_horn cmpBody_valid (valid_term_pair3 (v (by simp)) (v (by simp)) valid_term_zero),
     ⟨valid_pure_horn cmpBody_valid (valid_term_pair3 (v (by simp)) (v (by simp)) valid_term_zero),
     ⟨valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp)),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩⟩⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 4 (valid_term_pair4 (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (valid_term_tag 9 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 9 (valid_term_pair (v (by simp)) (v (by simp))))),
     ⟨valid_pure_withinBoundP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn instFBody_valid (valid_term_pair4 (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_addOneLt (v (by simp)) (v (by simp)),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩⟩⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 5 (valid_term_pair3 (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (v (by simp))),
     ⟨valid_pure_horn negFBody_valid (valid_term_pair (v (by simp)) (v (by simp))),
     ⟨valid_pure_rankLt (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn cmpBody_valid (valid_term_pair3 (v (by simp)) (v (by simp)) valid_term_zero),
     ⟨valid_pure_horn cmpBody_valid (valid_term_pair3 (v (by simp)) (v (by simp)) valid_term_zero),
     ⟨valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp)),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 6 (valid_term_pair3 (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (valid_term_tag 8 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 8 (valid_term_pair (v (by simp)) (v (by simp))))),
      ⟨O.allLeaf_boundIn _ _ _ _ _ _ _ _, fun z hz => by
        rcases O.allLeaf_freeVars _ _ _ _ _ _ _ _ z hz with h | h | h | h | h | h | h | h <;> (simp [Term.vars] at h; subst h; exact Or.inr (by simp))⟩⟩⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 7 (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
      ⟨O.lazyLeaf_boundIn _ _ _ _ _ _, fun z hz => by
        rcases O.lazyLeaf_freeVars _ _ _ _ _ _ z hz with h | h | h | h | h | h <;> (simp [Term.vars] at h; subst h; exact Or.inr (by simp))⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 8 (valid_term_pair3 (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 6 (valid_term_pair (v (by simp)) (v (by simp))))),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (valid_term_tag 6 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 9 (valid_term_pair3 (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 6 (valid_term_pair (v (by simp)) (v (by simp))))),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (valid_term_tag 6 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 10 (valid_term_pair4 (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_withinBoundP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_horn instFBody_valid (valid_term_pair4 (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn memLBody_valid (valid_term_pair (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (valid_term_tag 8 (valid_term_pair (v (by simp)) (v (by simp))))),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (valid_term_tag 8 (valid_term_pair (v (by simp)) (v (by simp)))) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩⟩⟩, ?_⟩
  refine ⟨hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 11 (valid_term_pair4 (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp)))) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp))),
     ⟨valid_pure_horn isCNFBody_valid (v (by simp)), ⟨valid_pure_normLeP (v (by simp)) (v (by simp)) (v (by simp)),
     ⟨valid_pure_isPosF (v (by simp)), ⟨valid_pure_horn formOkBody_valid (valid_term_pair valid_term_zero (v (by simp))),
     ⟨valid_pure_horn negFBody_valid (valid_term_pair (v (by simp)) (v (by simp))),
     ⟨valid_pure_rankLe (v (by simp)) (v (by simp)),
     ⟨valid_pure_or (valid_pure_horn cmpBody_valid (valid_term_pair3 (v (by simp)) (valid_term_cons (v (by simp)) valid_term_zero) valid_term_zero)) (valid_pure_eq (v (by simp)) (valid_term_cons (v (by simp)) valid_term_zero)),
     ⟨valid_pure_or (valid_pure_horn cmpBody_valid (valid_term_pair3 (v (by simp)) (valid_term_cons (v (by simp)) valid_term_zero) valid_term_zero)) (valid_pure_eq (v (by simp)) (valid_term_cons (v (by simp)) valid_term_zero)),
     ⟨valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp)),
      valid_term_validTuple (v (by simp)) (v (by simp)) (valid_term_cons (v (by simp)) (v (by simp))) (v (by simp)) (v (by simp)) (v (by simp))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ?_⟩
  exact hbExList_valid [hv0, hv1, hv2, hv3, hv4, hv5] [] _ (by decide) (by decide) (by decide)
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_validTuple (v (by simp)) (valid_term_tag 12 (v (by simp))) (v (by simp)) (valid_term_cons (v (by simp)) valid_term_zero) (v (by simp)) (v (by simp))),
     valid_term_validTuple (v (by simp)) (v (by simp)) (v (by simp)) (v (by simp)) (valid_term_succ (v (by simp))) (v (by simp))⟩

def Valid (O : BuchholzOracle) (p h Γ α r s : Term) : Form :=
  hornDerivable (validBody O) (validTuple p h Γ α r s)

theorem valid_subst (O : BuchholzOracle) {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (p h Γ α r s u : Term) :
    (Valid O p h Γ α r s).subst z u = Valid O (p.subst z u) (h.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u) := by
  simp only [Valid, horn_subst (validBody_valid O) hz, Code.pairT_subst]

theorem valid_boundIn (O : BuchholzOracle) (p h Γ α r s : Term) : AllBoundIn 800 906 (Valid O p h Γ α r s) :=
  hornDerivable_boundIn (validBody_valid O) _

theorem valid_congr (O : BuchholzOracle) {Δ : List Form} {p1 h1 G1 a1 r1 s1 p2 h2 G2 a2 r2 s2 : Term}
    (hp1 : TermBelow 800 p1) (hh1 : TermBelow 800 h1) (hG1 : TermBelow 800 G1) (ha1 : TermBelow 800 a1) (hr1 : TermBelow 800 r1) (hs1 : TermBelow 800 s1)
    (hp2 : TermBelow 800 p2) (hh2 : TermBelow 800 h2) (hG2 : TermBelow 800 G2) (ha2 : TermBelow 800 a2) (hr2 : TermBelow 800 r2) (hs2 : TermBelow 800 s2)
    (ep : Prov Δ (.eq p1 p2)) (eh : Prov Δ (.eq h1 h2)) (eG : Prov Δ (.eq G1 G2))
    (ea : Prov Δ (.eq a1 a2)) (er : Prov Δ (.eq r1 r2)) (es : Prov Δ (.eq s1 s2))
    (hv : Prov Δ (Valid O p1 h1 G1 a1 r1 s1)) : Prov Δ (Valid O p2 h2 G2 a2 r2 s2) :=
  hornDerivable_congr (validBody_valid O) (termBelow_validTuple hp1 hh1 hG1 ha1 hr1 hs1) (termBelow_validTuple hp2 hh2 hG2 ha2 hr2 hs2)
    (validTuple_congr ep eh eG ea er es) hv

theorem valid_eval_subst (O : BuchholzOracle) (u : Term) :
    ((validBody O).eval (hornDerivable (validBody O))).subst hornV u =
      .or (exList [hv0, hv1, hv2, hv3, hv4]
        (.and (.eq u (validTuple (.var hv0) pTrue (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4)) (MemL trueF (.var hv1))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
        (.and (.eq u (validTuple (.var hv0) (pOr1 (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (orF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (orF (.var hv5) (.var hv6)))
        (.and (AddOneLt (.var hv8) (.var hv2)) (Valid O (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv8) (.var hv3) (.var hv4)))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
        (.and (.eq u (validTuple (.var hv0) (pOr2 (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (orF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (orF (.var hv5) (.var hv6)))
        (.and (AddOneLt (.var hv8) (.var hv2)) (Valid O (.var hv0) (.var hv7) (consL (.var hv6) (.var hv1)) (.var hv8) (.var hv3) (.var hv4)))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq u (validTuple (.var hv0) (pAnd (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (andF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
        (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
        (.and (Valid O (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))
              (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq u (validTuple (.var hv0) (pEx (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (exF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (exF (.var hv5) (.var hv6)))
        (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv10))
        (.and (AddOneLt (.var hv9) (.var hv2))
              (Valid O (.var hv0) (.var hv8) (consL (.var hv10) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq u (validTuple (.var hv0) (pCut (.var hv5) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (FormOk nilL (.var hv5)) (.and (NegF (.var hv5) (.var hv6)) (.and (RankLt (.var hv5) (.var hv3))
        (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
        (.and (Valid O (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))
              (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
        (.and (.eq u (validTuple (.var hv0) (pAllLeaf (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (allF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (allF (.var hv5) (.var hv6)))
              (O.AllLeaf (.var hv0) (.var hv7) (.var hv5) (.var hv6) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5]
        (.and (.eq u (validTuple (.var hv0) (pLazy (.var hv5)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
              (O.LazyLeaf (.var hv0) (.var hv5) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
        (.and (.eq u (validTuple (.var hv0) (pInvAndL (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (MemL (.var hv5) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
              (Valid O (.var hv0) (.var hv7) (consL (andF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
        (.and (.eq u (validTuple (.var hv0) (pInvAndR (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (MemL (.var hv6) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
              (Valid O (.var hv0) (.var hv7) (consL (andF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]
        (.and (.eq u (validTuple (.var hv0) (pAppAll (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv9))
        (.and (MemL (.var hv9) (.var hv1)) (.and (FormOk nilL (allF (.var hv5) (.var hv6)))
              (Valid O (.var hv0) (.var hv8) (consL (allF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq u (validTuple (.var hv0) (pRed (.var hv5) (.var hv6) (.var hv8) (.var hv9)) (.var hv1) (consO (.var hv5) (.var hv2)) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv5)) (.and (NormLeP (.var hv0) (.var hv5) (.var hv4))
        (.and (IsPosF (.var hv6)) (.and (FormOk nilL (.var hv6)) (.and (NegF (.var hv6) (.var hv7))
        (.and (RankLe (.var hv6) (.var hv3)) (.and (LeO (.var hv10) (omegaPowO (.var hv5))) (.and (LeO (.var hv2) (omegaPowO (.var hv5)))
        (.and (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))
              (Valid O (.var hv0) (.var hv9) (consL (.var hv7) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))))))))
           (exList [hv0, hv1, hv2, hv3, hv4, hv5]
        (.and (.eq u (validTuple (.var hv0) (pElim (.var hv5)) (.var hv1) (omegaPowO (.var hv2)) (.var hv3) (.var hv4)))
              (Valid O (.var hv0) (.var hv5) (.var hv1) (.var hv2) (.succ (.var hv3)) (.var hv4))))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold validBody
  simp only [HornBody.eval, exList_eval, exList, form_subst_or,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    form_subst_ex_ne (show hv6 ≠ hornV by omega), form_subst_ex_ne (show hv7 ≠ hornV by omega),
    form_subst_ex_ne (show hv8 ≠ hornV by omega), form_subst_ex_ne (show hv9 ≠ hornV by omega),
    form_subst_ex_ne (show hv10 ≠ hornV by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst (x := hornV) (Or.inl (by omega)), normLeP_subst (z := hornV) (by omega) (by omega) (Or.inl (by omega)),
    memL_subst (z := hornV) (Or.inl (by omega)), formOk_subst (z := hornV) (Or.inl (by omega)),
    addOneLt_subst (z := hornV) (by omega) (Or.inl (by omega)), cmpO_subst (x := hornV) (Or.inl (by omega)),
    withinBoundP_subst (z := hornV) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    instF_subst (z := hornV) (Or.inl (by omega)), negF_subst (z := hornV) (Or.inl (by omega)),
    rankLt_subst (z := hornV) (by omega) (Or.inl (by omega)), rankLe_subst (z := hornV) (by omega) (Or.inl (by omega)),
    isPosF_subst (z := hornV) (by omega) (by omega),
    O.allLeaf_subst (z := hornV) (Or.inr (Or.inl rfl)), O.lazyLeaf_subst (z := hornV) (Or.inr (Or.inl rfl)),
    horn_subst (validBody_valid O) (x := hornV) (Or.inl (by omega)), Valid,
    Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega,
    show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega, show hv6 ≠ hornV by omega, show hv7 ≠ hornV by omega,
    show hv8 ≠ hornV by omega, show hv9 ≠ hornV by omega, show hv10 ≠ hornV by omega]

/-! ## 6. All 13 Constructors of `Valid` -/

private theorem substTerms_below_clean {ys : List Nat} {ts : List Term} {t : Term}
    (hys : ∀ y ∈ ys, 800 ≤ y) (ht : TermBelow 800 t) :
    (ys.zip ts).foldl (fun acc p => acc.subst p.1 p.2) t = t := by
  induction ys generalizing ts with
  | nil => rfl
  | cons y ys ih =>
    cases ts with
    | nil => rfl
    | cons s ts =>
      simp only [List.zip_cons_cons, List.foldl_cons, term_subst_of_not_free t y s (termBelow_not_mem ht (hys y List.mem_cons_self))]
      exact ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))

/-- Helper: `substTerms` on a `HornBody`-safe conjunction pushes cleanly over `TermBelow 800` witnesses. -/
private theorem tb_sub {t s : Term} (ht : TermBelow 800 t) {y : Nat} (hy : 800 ≤ y) : t.subst y s = t :=
  term_subst_of_not_free t y s (termBelow_not_mem ht hy)

theorem valid_true (O : BuchholzOracle) {Δ : List Form} {p Γ α r s : Term}
    (hp : TermBelow 800 p) (hG : TermBelow 800 Γ) (ha : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL trueF Γ)) :
    Prov Δ (Valid O p pTrue Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 0 (termBelow_zero 800)) hG ha hr hs) ?_
  rw [valid_eval_subst]; refine orIL ?_
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4] [p, Γ, α, r, s] _ rfl (by decide) (by decide) (by simp [hp, hG, ha, hr, hs])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (memL_boundIn _ _)))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)),
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
    tb_sub hp, tb_sub hG, tb_sub ha, tb_sub hr, tb_sub hs]
  exact andI (eqRefl _) (andI hcnf (andI hnorm hmem))

theorem valid_or1 (O : BuchholzOracle) {Δ : List Form} {p a b d Γ α α0 r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα0 : TermBelow 800 α0) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (orF a b) Γ))
    (hok : Prov Δ (FormOk nilL (orF a b))) (hlt : Prov Δ (AddOneLt α0 α))
    (hprem : Prov Δ (Valid O p d (consL a Γ) α0 r s)) :
    Prov Δ (Valid O p (pOr1 a b d) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 1 (termBelow_pair3T ha hb hd)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIL ?_)
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [p, Γ, α, r, s, a, b, d, α0] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, ha, hb, hd, hα0])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _))))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)), isCNF_subst (x := hv6) (Or.inl (by omega)), isCNF_subst (x := hv7) (Or.inl (by omega)), isCNF_subst (x := hv8) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv6) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv7) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv8) (by omega) (by omega) (Or.inl (by omega)),
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)), memL_subst (z := hv8) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)), formOk_subst (z := hv8) (Or.inl (by omega)),
    addOneLt_subst (z := hv0) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv1) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv2) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv3) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv4) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv5) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv6) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv7) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv8) (by omega) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)), valid_subst O (z := hv8) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega, show hv8 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega, show hv8 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega, show hv8 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega, show hv8 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega, show hv8 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv8 ≠ hv5 by omega, show hv7 ≠ hv6 by omega, show hv8 ≠ hv6 by omega, show hv8 ≠ hv7 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub ha, tb_sub hb, tb_sub hd]
  exact andI (eqRefl _) (andI hcnf (andI hnorm (andI hmem (andI hok (andI hlt hprem)))))

theorem valid_or2 (O : BuchholzOracle) {Δ : List Form} {p a b d Γ α α0 r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα0 : TermBelow 800 α0) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (orF a b) Γ))
    (hok : Prov Δ (FormOk nilL (orF a b))) (hlt : Prov Δ (AddOneLt α0 α))
    (hprem : Prov Δ (Valid O p d (consL b Γ) α0 r s)) :
    Prov Δ (Valid O p (pOr2 a b d) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 2 (termBelow_pair3T ha hb hd)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [p, Γ, α, r, s, a, b, d, α0] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, ha, hb, hd, hα0])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _))))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)), isCNF_subst (x := hv6) (Or.inl (by omega)), isCNF_subst (x := hv7) (Or.inl (by omega)), isCNF_subst (x := hv8) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv6) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv7) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv8) (by omega) (by omega) (Or.inl (by omega)),
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)), memL_subst (z := hv8) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)), formOk_subst (z := hv8) (Or.inl (by omega)),
    addOneLt_subst (z := hv0) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv1) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv2) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv3) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv4) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv5) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv6) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv7) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv8) (by omega) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)), valid_subst O (z := hv8) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega, show hv8 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega, show hv8 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega, show hv8 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega, show hv8 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega, show hv8 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv8 ≠ hv5 by omega, show hv7 ≠ hv6 by omega, show hv8 ≠ hv6 by omega, show hv8 ≠ hv7 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub ha, tb_sub hb, tb_sub hd]
  exact andI (eqRefl _) (andI hcnf (andI hnorm (andI hmem (andI hok (andI hlt hprem)))))

theorem valid_and (O : BuchholzOracle) {Δ : List Form} {p a b d1 d2 Γ α α1 α2 r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd1 : TermBelow 800 d1) (hd2 : TermBelow 800 d2)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα1 : TermBelow 800 α1) (hα2 : TermBelow 800 α2) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (andF a b) Γ))
    (hok : Prov Δ (FormOk nilL (andF a b))) (hlt1 : Prov Δ (LtO α1 α)) (hlt2 : Prov Δ (LtO α2 α))
    (hp1 : Prov Δ (Valid O p d1 (consL a Γ) α1 r s)) (hp2 : Prov Δ (Valid O p d2 (consL b Γ) α2 r s)) :
    Prov Δ (Valid O p (pAnd a b d1 d2) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 3 (termBelow_pair4T ha hb hd1 hd2)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [p, Γ, α, r, s, a, b, d1, d2, α1, α2] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, ha, hb, hd1, hd2, hα1, hα2])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (cmpO_boundIn _ _ _)
      (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (valid_boundIn O _ _ _ _ _ _))))))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)), isCNF_subst (x := hv6) (Or.inl (by omega)), isCNF_subst (x := hv7) (Or.inl (by omega)), isCNF_subst (x := hv8) (Or.inl (by omega)), isCNF_subst (x := hv9) (Or.inl (by omega)), isCNF_subst (x := hv10) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv6) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv7) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv8) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv9) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv10) (by omega) (by omega) (Or.inl (by omega)),
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)), memL_subst (z := hv8) (Or.inl (by omega)), memL_subst (z := hv9) (Or.inl (by omega)), memL_subst (z := hv10) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)), formOk_subst (z := hv8) (Or.inl (by omega)), formOk_subst (z := hv9) (Or.inl (by omega)), formOk_subst (z := hv10) (Or.inl (by omega)),
    cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)), cmpO_subst (x := hv2) (Or.inl (by omega)), cmpO_subst (x := hv3) (Or.inl (by omega)), cmpO_subst (x := hv4) (Or.inl (by omega)), cmpO_subst (x := hv5) (Or.inl (by omega)), cmpO_subst (x := hv6) (Or.inl (by omega)), cmpO_subst (x := hv7) (Or.inl (by omega)), cmpO_subst (x := hv8) (Or.inl (by omega)), cmpO_subst (x := hv9) (Or.inl (by omega)), cmpO_subst (x := hv10) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)), valid_subst O (z := hv8) (Or.inl (by omega)), valid_subst O (z := hv9) (Or.inl (by omega)), valid_subst O (z := hv10) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega, show hv8 ≠ hv0 by omega, show hv9 ≠ hv0 by omega, show hv10 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega, show hv8 ≠ hv1 by omega, show hv9 ≠ hv1 by omega, show hv10 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega, show hv8 ≠ hv2 by omega, show hv9 ≠ hv2 by omega, show hv10 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega, show hv8 ≠ hv3 by omega, show hv9 ≠ hv3 by omega, show hv10 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega, show hv8 ≠ hv4 by omega, show hv9 ≠ hv4 by omega, show hv10 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv8 ≠ hv5 by omega, show hv9 ≠ hv5 by omega, show hv10 ≠ hv5 by omega,
    show hv7 ≠ hv6 by omega, show hv8 ≠ hv6 by omega, show hv9 ≠ hv6 by omega, show hv10 ≠ hv6 by omega,
    show hv8 ≠ hv7 by omega, show hv9 ≠ hv7 by omega, show hv10 ≠ hv7 by omega,
    show hv9 ≠ hv8 by omega, show hv10 ≠ hv8 by omega, show hv10 ≠ hv9 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub ha, tb_sub hb, tb_sub hd1, tb_sub hd2, tb_sub hα1]
  exact andI (eqRefl _) (andI hcnf (andI hnorm (andI hmem (andI hok (andI hlt1 (andI hlt2 (andI hp1 hp2)))))))

theorem valid_ex (O : BuchholzOracle) {Δ : List Form} {p x a n d Γ α α0 an r s : Term}
    (hp : TermBelow 800 p) (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hn : TermBelow 800 n) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα0 : TermBelow 800 α0) (han : TermBelow 800 an) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (exF x a) Γ))
    (hok : Prov Δ (FormOk nilL (exF x a))) (hwb : Prov Δ (WithinBoundP p s n)) (hinst : Prov Δ (InstF x n a an))
    (hlt : Prov Δ (AddOneLt α0 α)) (hprem : Prov Δ (Valid O p d (consL an Γ) α0 r s)) :
    Prov Δ (Valid O p (pEx x a n d) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 4 (termBelow_pair4T hx ha hn hd)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIL ?_))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [p, Γ, α, r, s, x, a, n, d, α0, an] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, hx, ha, hn, hd, hα0, han])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (withinBoundP_boundIn _ _ _)
      (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _))))))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)), isCNF_subst (x := hv6) (Or.inl (by omega)), isCNF_subst (x := hv7) (Or.inl (by omega)), isCNF_subst (x := hv8) (Or.inl (by omega)), isCNF_subst (x := hv9) (Or.inl (by omega)), isCNF_subst (x := hv10) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv6) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv7) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv8) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv9) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv10) (by omega) (by omega) (Or.inl (by omega)),
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)), memL_subst (z := hv8) (Or.inl (by omega)), memL_subst (z := hv9) (Or.inl (by omega)), memL_subst (z := hv10) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)), formOk_subst (z := hv8) (Or.inl (by omega)), formOk_subst (z := hv9) (Or.inl (by omega)), formOk_subst (z := hv10) (Or.inl (by omega)),
    withinBoundP_subst (z := hv0) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv1) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv2) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv3) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv4) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv5) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv6) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv7) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv8) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv9) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv10) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    instF_subst (z := hv0) (Or.inl (by omega)), instF_subst (z := hv1) (Or.inl (by omega)), instF_subst (z := hv2) (Or.inl (by omega)), instF_subst (z := hv3) (Or.inl (by omega)), instF_subst (z := hv4) (Or.inl (by omega)), instF_subst (z := hv5) (Or.inl (by omega)), instF_subst (z := hv6) (Or.inl (by omega)), instF_subst (z := hv7) (Or.inl (by omega)), instF_subst (z := hv8) (Or.inl (by omega)), instF_subst (z := hv9) (Or.inl (by omega)), instF_subst (z := hv10) (Or.inl (by omega)),
    addOneLt_subst (z := hv0) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv1) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv2) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv3) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv4) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv5) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv6) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv7) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv8) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv9) (by omega) (Or.inl (by omega)), addOneLt_subst (z := hv10) (by omega) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)), valid_subst O (z := hv8) (Or.inl (by omega)), valid_subst O (z := hv9) (Or.inl (by omega)), valid_subst O (z := hv10) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega, show hv8 ≠ hv0 by omega, show hv9 ≠ hv0 by omega, show hv10 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega, show hv8 ≠ hv1 by omega, show hv9 ≠ hv1 by omega, show hv10 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega, show hv8 ≠ hv2 by omega, show hv9 ≠ hv2 by omega, show hv10 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega, show hv8 ≠ hv3 by omega, show hv9 ≠ hv3 by omega, show hv10 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega, show hv8 ≠ hv4 by omega, show hv9 ≠ hv4 by omega, show hv10 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv8 ≠ hv5 by omega, show hv9 ≠ hv5 by omega, show hv10 ≠ hv5 by omega,
    show hv7 ≠ hv6 by omega, show hv8 ≠ hv6 by omega, show hv9 ≠ hv6 by omega, show hv10 ≠ hv6 by omega,
    show hv8 ≠ hv7 by omega, show hv9 ≠ hv7 by omega, show hv10 ≠ hv7 by omega,
    show hv9 ≠ hv8 by omega, show hv10 ≠ hv8 by omega, show hv10 ≠ hv9 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub hx, tb_sub ha, tb_sub hn, tb_sub hd, tb_sub hα0]
  exact andI (eqRefl _) (andI hcnf (andI hnorm (andI hmem (andI hok (andI hwb (andI hinst (andI hlt hprem)))))))

theorem valid_cut (O : BuchholzOracle) {Δ : List Form} {p c nc d1 d2 Γ α α1 α2 r s : Term}
    (hp : TermBelow 800 p) (hc : TermBelow 800 c) (hnc : TermBelow 800 nc) (hd1 : TermBelow 800 d1) (hd2 : TermBelow 800 d2)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα1 : TermBelow 800 α1) (hα2 : TermBelow 800 α2) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hok : Prov Δ (FormOk nilL c))
    (hneg : Prov Δ (NegF c nc)) (hrk : Prov Δ (RankLt c r)) (hlt1 : Prov Δ (LtO α1 α)) (hlt2 : Prov Δ (LtO α2 α))
    (hp1 : Prov Δ (Valid O p d1 (consL c Γ) α1 r s)) (hp2 : Prov Δ (Valid O p d2 (consL nc Γ) α2 r s)) :
    Prov Δ (Valid O p (pCut c d1 d2) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 5 (termBelow_pair3T hc hd1 hd2)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIL ?_)))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [p, Γ, α, r, s, c, nc, d1, d2, α1, α2] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, hc, hnc, hd1, hd2, hα1, hα2])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankLt_boundIn _ _)
      (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (valid_boundIn O _ _ _ _ _ _)))))))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)), isCNF_subst (x := hv6) (Or.inl (by omega)), isCNF_subst (x := hv7) (Or.inl (by omega)), isCNF_subst (x := hv8) (Or.inl (by omega)), isCNF_subst (x := hv9) (Or.inl (by omega)), isCNF_subst (x := hv10) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv6) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv7) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv8) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv9) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv10) (by omega) (by omega) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)), formOk_subst (z := hv8) (Or.inl (by omega)), formOk_subst (z := hv9) (Or.inl (by omega)), formOk_subst (z := hv10) (Or.inl (by omega)),
    negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)), negF_subst (z := hv2) (Or.inl (by omega)), negF_subst (z := hv3) (Or.inl (by omega)), negF_subst (z := hv4) (Or.inl (by omega)), negF_subst (z := hv5) (Or.inl (by omega)), negF_subst (z := hv6) (Or.inl (by omega)), negF_subst (z := hv7) (Or.inl (by omega)), negF_subst (z := hv8) (Or.inl (by omega)), negF_subst (z := hv9) (Or.inl (by omega)), negF_subst (z := hv10) (Or.inl (by omega)),
    rankLt_subst (z := hv0) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv1) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv2) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv3) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv4) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv5) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv6) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv7) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv8) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv9) (by omega) (Or.inl (by omega)), rankLt_subst (z := hv10) (by omega) (Or.inl (by omega)),
    cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)), cmpO_subst (x := hv2) (Or.inl (by omega)), cmpO_subst (x := hv3) (Or.inl (by omega)), cmpO_subst (x := hv4) (Or.inl (by omega)), cmpO_subst (x := hv5) (Or.inl (by omega)), cmpO_subst (x := hv6) (Or.inl (by omega)), cmpO_subst (x := hv7) (Or.inl (by omega)), cmpO_subst (x := hv8) (Or.inl (by omega)), cmpO_subst (x := hv9) (Or.inl (by omega)), cmpO_subst (x := hv10) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)), valid_subst O (z := hv8) (Or.inl (by omega)), valid_subst O (z := hv9) (Or.inl (by omega)), valid_subst O (z := hv10) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega, show hv8 ≠ hv0 by omega, show hv9 ≠ hv0 by omega, show hv10 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega, show hv8 ≠ hv1 by omega, show hv9 ≠ hv1 by omega, show hv10 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega, show hv8 ≠ hv2 by omega, show hv9 ≠ hv2 by omega, show hv10 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega, show hv8 ≠ hv3 by omega, show hv9 ≠ hv3 by omega, show hv10 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega, show hv8 ≠ hv4 by omega, show hv9 ≠ hv4 by omega, show hv10 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv8 ≠ hv5 by omega, show hv9 ≠ hv5 by omega, show hv10 ≠ hv5 by omega,
    show hv7 ≠ hv6 by omega, show hv8 ≠ hv6 by omega, show hv9 ≠ hv6 by omega, show hv10 ≠ hv6 by omega,
    show hv8 ≠ hv7 by omega, show hv9 ≠ hv7 by omega, show hv10 ≠ hv7 by omega,
    show hv9 ≠ hv8 by omega, show hv10 ≠ hv8 by omega, show hv10 ≠ hv9 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub hc, tb_sub hnc, tb_sub hd1, tb_sub hd2, tb_sub hα1]
  exact andI (eqRefl _) (andI hcnf (andI hnorm (andI hok (andI hneg (andI hrk (andI hlt1 (andI hlt2 (andI hp1 hp2))))))))

theorem valid_allLeaf (O : BuchholzOracle) {Δ : List Form} {p x a tag Γ α r s : Term}
    (hp : TermBelow 800 p) (hx : TermBelow 800 x) (ha : TermBelow 800 a) (htag : TermBelow 800 tag)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (allF x a) Γ))
    (hok : Prov Δ (FormOk nilL (allF x a))) (hleaf : Prov Δ (O.AllLeaf p tag x a Γ α r s)) :
    Prov Δ (Valid O p (pAllLeaf x a tag) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 6 (termBelow_pair3T hx ha htag)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [p, Γ, α, r, s, x, a, tag] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, hx, ha, htag])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (O.allLeaf_boundIn _ _ _ _ _ _ _ _)))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)), isCNF_subst (x := hv6) (Or.inl (by omega)), isCNF_subst (x := hv7) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv6) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv7) (by omega) (by omega) (Or.inl (by omega)),
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)),
    O.allLeaf_subst (z := hv0) (Or.inl (by omega)), O.allLeaf_subst (z := hv1) (Or.inl (by omega)), O.allLeaf_subst (z := hv2) (Or.inl (by omega)), O.allLeaf_subst (z := hv3) (Or.inl (by omega)), O.allLeaf_subst (z := hv4) (Or.inl (by omega)), O.allLeaf_subst (z := hv5) (Or.inl (by omega)), O.allLeaf_subst (z := hv6) (Or.inl (by omega)), O.allLeaf_subst (z := hv7) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv7 ≠ hv6 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub hx, tb_sub ha, tb_sub htag]
  exact andI (eqRefl _) (andI hcnf (andI hnorm (andI hmem (andI hok hleaf))))

theorem valid_lazy (O : BuchholzOracle) {Δ : List Form} {p tag Γ α r s : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hleaf : Prov Δ (O.LazyLeaf p tag Γ α r s)) :
    Prov Δ (Valid O p (pLazy tag) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 7 htag) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5] [p, Γ, α, r, s, tag] _ rfl (by decide) (by decide) (by simp [hp, hG, hα, hr, hs, htag])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (O.lazyLeaf_boundIn _ _ _ _ _ _)))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)),
    O.lazyLeaf_subst (z := hv0) (Or.inl (by omega)), O.lazyLeaf_subst (z := hv1) (Or.inl (by omega)), O.lazyLeaf_subst (z := hv2) (Or.inl (by omega)), O.lazyLeaf_subst (z := hv3) (Or.inl (by omega)), O.lazyLeaf_subst (z := hv4) (Or.inl (by omega)), O.lazyLeaf_subst (z := hv5) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs, tb_sub htag]
  exact andI (eqRefl _) (andI hcnf (andI hnorm hleaf))

theorem valid_invAndL (O : BuchholzOracle) {Δ : List Form} {p a b d Γ α r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hmem : Prov Δ (MemL a Γ)) (hok : Prov Δ (FormOk nilL (andF a b)))
    (hprem : Prov Δ (Valid O p d (consL (andF a b) Γ) α r s)) :
    Prov Δ (Valid O p (pInvAndL a b d) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 8 (termBelow_pair3T ha hb hd)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [p, Γ, α, r, s, a, b, d] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, ha, hb, hd])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv7 ≠ hv6 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub ha, tb_sub hb, tb_sub hd]
  exact andI (eqRefl _) (andI hmem (andI hok hprem))

theorem valid_invAndR (O : BuchholzOracle) {Δ : List Form} {p a b d Γ α r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hmem : Prov Δ (MemL b Γ)) (hok : Prov Δ (FormOk nilL (andF a b)))
    (hprem : Prov Δ (Valid O p d (consL (andF a b) Γ) α r s)) :
    Prov Δ (Valid O p (pInvAndR a b d) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 9 (termBelow_pair3T ha hb hd)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [p, Γ, α, r, s, a, b, d] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, ha, hb, hd])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv7 ≠ hv6 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub ha, tb_sub hb, tb_sub hd]
  exact andI (eqRefl _) (andI hmem (andI hok hprem))

theorem valid_appAll (O : BuchholzOracle) {Δ : List Form} {p x a n d an Γ α r s : Term}
    (hp : TermBelow 800 p) (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hn : TermBelow 800 n) (hd : TermBelow 800 d)
    (han : TermBelow 800 an) (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hwb : Prov Δ (WithinBoundP p s n)) (hinst : Prov Δ (InstF x n a an)) (hmem : Prov Δ (MemL an Γ))
    (hok : Prov Δ (FormOk nilL (allF x a))) (hprem : Prov Δ (Valid O p d (consL (allF x a) Γ) α r s)) :
    Prov Δ (Valid O p (pAppAll x a n d) Γ α r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 10 (termBelow_pair4T hx ha hn hd)) hG hα hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9] [p, Γ, α, r, s, x, a, n, d, an] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hα, hr, hs, hx, ha, hn, hd, han])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (withinBoundP_boundIn _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    withinBoundP_subst (z := hv0) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv1) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv2) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv3) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv4) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv5) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv6) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv7) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv8) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := hv9) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    instF_subst (z := hv0) (Or.inl (by omega)), instF_subst (z := hv1) (Or.inl (by omega)), instF_subst (z := hv2) (Or.inl (by omega)), instF_subst (z := hv3) (Or.inl (by omega)), instF_subst (z := hv4) (Or.inl (by omega)), instF_subst (z := hv5) (Or.inl (by omega)), instF_subst (z := hv6) (Or.inl (by omega)), instF_subst (z := hv7) (Or.inl (by omega)), instF_subst (z := hv8) (Or.inl (by omega)), instF_subst (z := hv9) (Or.inl (by omega)),
    memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)), memL_subst (z := hv2) (Or.inl (by omega)), memL_subst (z := hv3) (Or.inl (by omega)), memL_subst (z := hv4) (Or.inl (by omega)), memL_subst (z := hv5) (Or.inl (by omega)), memL_subst (z := hv6) (Or.inl (by omega)), memL_subst (z := hv7) (Or.inl (by omega)), memL_subst (z := hv8) (Or.inl (by omega)), memL_subst (z := hv9) (Or.inl (by omega)),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)), formOk_subst (z := hv8) (Or.inl (by omega)), formOk_subst (z := hv9) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)), valid_subst O (z := hv8) (Or.inl (by omega)), valid_subst O (z := hv9) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega, show hv8 ≠ hv0 by omega, show hv9 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega, show hv8 ≠ hv1 by omega, show hv9 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega, show hv8 ≠ hv2 by omega, show hv9 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega, show hv8 ≠ hv3 by omega, show hv9 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega, show hv8 ≠ hv4 by omega, show hv9 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv8 ≠ hv5 by omega, show hv9 ≠ hv5 by omega,
    show hv7 ≠ hv6 by omega, show hv8 ≠ hv6 by omega, show hv9 ≠ hv6 by omega,
    show hv8 ≠ hv7 by omega, show hv9 ≠ hv7 by omega, show hv9 ≠ hv8 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα, tb_sub hr, tb_sub hs,
    tb_sub hx, tb_sub ha, tb_sub hn, tb_sub hd]
  exact andI (eqRefl _) (andI hwb (andI hinst (andI hmem (andI hok hprem))))

theorem valid_red (O : BuchholzOracle) {Δ : List Form} {p μ c nc d1 d2 Γ α1 β r s : Term}
    (hp : TermBelow 800 p) (hμ : TermBelow 800 μ) (hc : TermBelow 800 c) (hnc : TermBelow 800 nc)
    (hd1 : TermBelow 800 d1) (hd2 : TermBelow 800 d2) (hG : TermBelow 800 Γ) (hα1 : TermBelow 800 α1)
    (hβ : TermBelow 800 β) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnfμ : Prov Δ (IsCNF μ)) (hnormμ : Prov Δ (NormLeP p μ s)) (hpos : Prov Δ (IsPosF c))
    (hok : Prov Δ (FormOk nilL c)) (hneg : Prov Δ (NegF c nc)) (hrk : Prov Δ (RankLe c r))
    (hle1 : Prov Δ (LeO α1 (omegaPowO μ))) (hle2 : Prov Δ (LeO β (omegaPowO μ)))
    (hp1 : Prov Δ (Valid O p d1 (consL c Γ) α1 r s)) (hp2 : Prov Δ (Valid O p d2 (consL nc Γ) β r s)) :
    Prov Δ (Valid O p (pRed μ c d1 d2) Γ (consO μ β) r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 11 (termBelow_pair4T hμ hc hd1 hd2)) hG (termBelow_consO hμ hβ) hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [p, Γ, β, r, s, μ, c, nc, d1, d2, α1] _ rfl (by decide) (by decide)
    (by simp [hp, hG, hβ, hr, hs, hμ, hc, hnc, hd1, hd2, hα1])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _)
      (allBoundIn_and (isPosF_boundIn _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (negF_boundIn _ _)
      (allBoundIn_and (rankLe_boundIn _ _) (allBoundIn_and (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (valid_boundIn O _ _ _ _ _ _))))))))))) ?_
  simp (disch := omega) only [substTerms, form_subst_and, form_subst_or, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst (x := hv0) (Or.inl (by omega)), isCNF_subst (x := hv1) (Or.inl (by omega)), isCNF_subst (x := hv2) (Or.inl (by omega)), isCNF_subst (x := hv3) (Or.inl (by omega)), isCNF_subst (x := hv4) (Or.inl (by omega)), isCNF_subst (x := hv5) (Or.inl (by omega)), isCNF_subst (x := hv6) (Or.inl (by omega)), isCNF_subst (x := hv7) (Or.inl (by omega)), isCNF_subst (x := hv8) (Or.inl (by omega)), isCNF_subst (x := hv9) (Or.inl (by omega)), isCNF_subst (x := hv10) (Or.inl (by omega)),
    normLeP_subst (z := hv0) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv1) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv2) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv3) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv4) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv5) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv6) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv7) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv8) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv9) (by omega) (by omega) (Or.inl (by omega)), normLeP_subst (z := hv10) (by omega) (by omega) (Or.inl (by omega)),
    isPosF_subst (z := hv0) (by omega) (by omega), isPosF_subst (z := hv1) (by omega) (by omega), isPosF_subst (z := hv2) (by omega) (by omega), isPosF_subst (z := hv3) (by omega) (by omega), isPosF_subst (z := hv4) (by omega) (by omega), isPosF_subst (z := hv5) (by omega) (by omega), isPosF_subst (z := hv6) (by omega) (by omega), isPosF_subst (z := hv7) (by omega) (by omega), isPosF_subst (z := hv8) (by omega) (by omega), isPosF_subst (z := hv9) (by omega) (by omega), isPosF_subst (z := hv10) (by omega) (by omega),
    formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)), formOk_subst (z := hv3) (Or.inl (by omega)), formOk_subst (z := hv4) (Or.inl (by omega)), formOk_subst (z := hv5) (Or.inl (by omega)), formOk_subst (z := hv6) (Or.inl (by omega)), formOk_subst (z := hv7) (Or.inl (by omega)), formOk_subst (z := hv8) (Or.inl (by omega)), formOk_subst (z := hv9) (Or.inl (by omega)), formOk_subst (z := hv10) (Or.inl (by omega)),
    negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)), negF_subst (z := hv2) (Or.inl (by omega)), negF_subst (z := hv3) (Or.inl (by omega)), negF_subst (z := hv4) (Or.inl (by omega)), negF_subst (z := hv5) (Or.inl (by omega)), negF_subst (z := hv6) (Or.inl (by omega)), negF_subst (z := hv7) (Or.inl (by omega)), negF_subst (z := hv8) (Or.inl (by omega)), negF_subst (z := hv9) (Or.inl (by omega)), negF_subst (z := hv10) (Or.inl (by omega)),
    rankLe_subst (z := hv0) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv1) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv2) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv3) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv4) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv5) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv6) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv7) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv8) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv9) (by omega) (Or.inl (by omega)), rankLe_subst (z := hv10) (by omega) (Or.inl (by omega)),
    cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)), cmpO_subst (x := hv2) (Or.inl (by omega)), cmpO_subst (x := hv3) (Or.inl (by omega)), cmpO_subst (x := hv4) (Or.inl (by omega)), cmpO_subst (x := hv5) (Or.inl (by omega)), cmpO_subst (x := hv6) (Or.inl (by omega)), cmpO_subst (x := hv7) (Or.inl (by omega)), cmpO_subst (x := hv8) (Or.inl (by omega)), cmpO_subst (x := hv9) (Or.inl (by omega)), cmpO_subst (x := hv10) (Or.inl (by omega)),
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)), valid_subst O (z := hv6) (Or.inl (by omega)), valid_subst O (z := hv7) (Or.inl (by omega)), valid_subst O (z := hv8) (Or.inl (by omega)), valid_subst O (z := hv9) (Or.inl (by omega)), valid_subst O (z := hv10) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega, show hv7 ≠ hv0 by omega, show hv8 ≠ hv0 by omega, show hv9 ≠ hv0 by omega, show hv10 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega, show hv7 ≠ hv1 by omega, show hv8 ≠ hv1 by omega, show hv9 ≠ hv1 by omega, show hv10 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega, show hv7 ≠ hv2 by omega, show hv8 ≠ hv2 by omega, show hv9 ≠ hv2 by omega, show hv10 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv7 ≠ hv3 by omega, show hv8 ≠ hv3 by omega, show hv9 ≠ hv3 by omega, show hv10 ≠ hv3 by omega,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv7 ≠ hv4 by omega, show hv8 ≠ hv4 by omega, show hv9 ≠ hv4 by omega, show hv10 ≠ hv4 by omega,
    show hv6 ≠ hv5 by omega, show hv7 ≠ hv5 by omega, show hv8 ≠ hv5 by omega, show hv9 ≠ hv5 by omega, show hv10 ≠ hv5 by omega,
    show hv7 ≠ hv6 by omega, show hv8 ≠ hv6 by omega, show hv9 ≠ hv6 by omega, show hv10 ≠ hv6 by omega,
    show hv8 ≠ hv7 by omega, show hv9 ≠ hv7 by omega, show hv10 ≠ hv7 by omega,
    show hv9 ≠ hv8 by omega, show hv10 ≠ hv8 by omega, show hv10 ≠ hv9 by omega,
    tb_sub hp, tb_sub hG, tb_sub hβ, tb_sub hr, tb_sub hs,
    tb_sub hμ, tb_sub hc, tb_sub hnc, tb_sub hd1, tb_sub hd2]
  exact andI (eqRefl _) (andI hcnfμ (andI hnormμ (andI hpos (andI hok (andI hneg (andI hrk (andI hle1 (andI hle2 (andI hp1 hp2)))))))))

theorem valid_elim (O : BuchholzOracle) {Δ : List Form} {p d Γ α0 r s : Term}
    (hp : TermBelow 800 p) (hd : TermBelow 800 d) (hG : TermBelow 800 Γ) (hα0 : TermBelow 800 α0) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hprem : Prov Δ (Valid O p d Γ α0 (.succ r) s)) :
    Prov Δ (Valid O p (pElim d) Γ (omegaPowO α0) r s) := by
  refine horn_intro (validBody_valid O) (termBelow_validTuple hp (termBelow_tagT 12 hd) hG (termBelow_omegaPowO hα0) hr hs) ?_
  rw [valid_eval_subst]; refine orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR ?_)))))))))))
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5] [p, Γ, α0, r, s, d] _ rfl (by decide) (by decide) (by simp [hp, hG, hα0, hr, hs, hd])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (valid_boundIn O _ _ _ _ _ _)) ?_
  simp (disch := omega) only [substTerms, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consO_subst,
    valid_subst O (z := hv0) (Or.inl (by omega)), valid_subst O (z := hv1) (Or.inl (by omega)), valid_subst O (z := hv2) (Or.inl (by omega)), valid_subst O (z := hv3) (Or.inl (by omega)), valid_subst O (z := hv4) (Or.inl (by omega)), valid_subst O (z := hv5) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
    tb_sub hp, tb_sub hG, tb_sub hα0, tb_sub hr, tb_sub hs, tb_sub hd]
  exact andI (eqRefl _) hprem

end PAKit.Buchholz
