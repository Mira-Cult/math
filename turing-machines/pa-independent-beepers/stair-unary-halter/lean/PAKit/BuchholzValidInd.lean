import PAKit.BuchholzValidBase

/-!
# Buchholz Proof-Code Calculus: Structural Lemmas & Eliminators (`BuchholzValid`)

Builds on `PAKit.BuchholzValidBase` to establish:
- 6-ary instantiation (`inst012345`) and congruence helpers (`ltO_congr`, `leO_congr`,
  `normLeP_congr`, `withinBoundP_congr`, `stepBoundP_congr`, `rankLt_congr`, `rankLe_congr`),
- 6-ary Horn induction schema `valid_ind_closed` over the 13 clauses of `Valid O`,
- `valid_isCNF_normLeP`, `valid_isCNF`, `valid_normLeP`,
- `valid_weak` (`SubL Γ0 Γ → Valid O p h Γ0 α r s → Valid O p h Γ α r s`),
- `valid_mono_s` (`s1 ≤ s2 → Valid O p h Γ α r s1 → Valid O p h Γ α r s2`),
- Unpacked 13-branch case split `valid_cases` and 6-branch `isAll_cases`,
- Iterated cut-elimination `valid_elim_iter` and `valid_elim_from_omega2`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 0. Multi-Variable Instantiation and Congruence Helpers -/

/-- Expose the head hypothesis of `Prov (p :: Δ) q` with its exact inferred type. -/
theorem withHead {Δ : List Form} {p q : Form} (k : Prov (p :: Δ) p → Prov (p :: Δ) q) :
    Prov (p :: Δ) q := k assumeHead

theorem tb_sub_800 {t s : Term} (ht : TermBelow 800 t) {y : Nat} (hy : 800 ≤ y) : t.subst y s = t :=
  term_subst_of_not_free t y s (termBelow_not_mem ht hy)

theorem tb_sub_700 {t s : Term} (ht : TermBelow 700 t) {y : Nat} (hy : 700 ≤ y) : t.subst y s = t :=
  term_subst_of_not_free t y s (termBelow_not_mem ht hy)

theorem vsub_lo (O : BuchholzOracle) {z : Nat} (hz : z < 900) (p h G a r s u : Term) :
    (Valid O p h G a r s).subst z u = Valid O (p.subst z u) (h.subst z u) (G.subst z u) (a.subst z u) (r.subst z u) (s.subst z u) :=
  valid_subst O (Or.inl hz) p h G a r s u
theorem vsub_hi (O : BuchholzOracle) {z : Nat} (hz : 906 ≤ z) (p h G a r s u : Term) :
    (Valid O p h G a r s).subst z u = Valid O (p.subst z u) (h.subst z u) (G.subst z u) (a.subst z u) (r.subst z u) (s.subst z u) :=
  valid_subst O (Or.inr hz) p h G a r s u
theorem csub_lo {z : Nat} (hz : z < 900) (a u : Term) : (IsCNF a).subst z u = IsCNF (a.subst z u) :=
  isCNF_subst (Or.inl hz) a u
theorem csub_hi {z : Nat} (hz : 906 ≤ z) (a u : Term) : (IsCNF a).subst z u = IsCNF (a.subst z u) :=
  isCNF_subst (Or.inr hz) a u
theorem nsub_lo {z : Nat} (hz : z < 820) (p a s u : Term) :
    (NormLeP p a s).subst z u = NormLeP (p.subst z u) (a.subst z u) (s.subst z u) :=
  normLeP_subst (by omega) (by omega) (Or.inl (by omega)) p a s u
theorem nsub_hi {z : Nat} (hz : 906 ≤ z) (p a s u : Term) :
    (NormLeP p a s).subst z u = NormLeP (p.subst z u) (a.subst z u) (s.subst z u) :=
  normLeP_subst (by omega) (by omega) (Or.inr hz) p a s u
theorem ssub_lo {z : Nat} (hz : z < 820) (a b u : Term) :
    (SubL a b).subst z u = SubL (a.subst z u) (b.subst z u) :=
  subL_subst (by omega) (Or.inl (by omega)) a b u
theorem ssub_hi {z : Nat} (hz : 906 ≤ z) (a b u : Term) :
    (SubL a b).subst z u = SubL (a.subst z u) (b.subst z u) :=
  subL_subst (by omega) (Or.inr hz) a b u
theorem tsub_lo {z : Nat} (hz : z < 900) (k a u : Term) :
    (TauO k a).subst z u = TauO (k.subst z u) (a.subst z u) :=
  tauO_subst (Or.inl hz) k a u
theorem tsub_hi {z : Nat} (hz : 906 ≤ z) (k a u : Term) :
    (TauO k a).subst z u = TauO (k.subst z u) (a.subst z u) :=
  tauO_subst (Or.inr hz) k a u
theorem cmpsub_lo {z : Nat} (hz : z < 900) (a b r u : Term) :
    (CmpO a b r).subst z u = CmpO (a.subst z u) (b.subst z u) (r.subst z u) :=
  cmpO_subst (Or.inl hz) a b r u
theorem cmpsub_hi {z : Nat} (hz : 906 ≤ z) (a b r u : Term) :
    (CmpO a b r).subst z u = CmpO (a.subst z u) (b.subst z u) (r.subst z u) :=
  cmpO_subst (Or.inr hz) a b r u

theorem inst012345 {Γ : List Form} {p : Form}
    (hd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 p)))))))
    (hb : AllBoundIn 800 906 p) {t0 t1 t2 t3 t4 t5 : Term}
    (h0 : TermBelow 800 t0) (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2)
    (h3 : TermBelow 800 t3) (h4 : TermBelow 800 t4) (h5 : TermBelow 800 t5) :
    Prov Γ ((((((((((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 906 t0).subst 907 t1).subst 908 t2).subst 909 t3).subst 910 t4).subst 911 t5) := by
  have hB' : ∀ {lo : Nat} {f : Form} {v : Nat} {t : Term}, AllBoundIn lo 906 f → AllBoundIn lo 906 (f.subst v t) := fun h z hz => by rw [boundVars_subst] at hz; exact h z hz
  have hSafeHi : ∀ {f : Form} {v w : Nat}, AllBoundIn 0 906 f → 906 ≤ w → SafeSubst v (.var w) f :=
    fun hf hw => safe_of_not_bound fun z hz hm => by simp [Term.vars] at hm; subst hm; have := hf z hz; omega
  have hb0 : AllBoundIn 0 906 p := allBoundIn_mono (by omega) (by omega) hb
  have hSt : ∀ {v : Nat} {u : Term} {q : Form}, AllBoundIn 800 906 q → TermBelow 800 u → Derives q → Derives (q.subst v u) :=
    fun {v u q} hq hu h => Derives.mp (Derives.allElim v u q (safe_of_boundIn_below hq hu)) (Derives.gen v h)
  have a0 : Derives (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (p.subst 0 (.var 906))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 0 (.var 906) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) hb0))))) (by omega))) hd
  have a1 : Derives (.all 2 (.all 3 (.all 4 (.all 5 ((p.subst 0 (.var 906)).subst 1 (.var 907)))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 1 (.var 907) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' hb0))))) (by omega))) a0
  have a2 : Derives (.all 3 (.all 4 (.all 5 (((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 2 (.var 908) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' hb0))))) (by omega))) a1
  have a3 : Derives (.all 4 (.all 5 ((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 3 (.var 909) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' hb0))))) (by omega))) a2
  have a4 : Derives (.all 5 (((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 4 (.var 910) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' (hB' hb0))))) (by omega))) a3
  have a5 := Derives.mp (Derives.allElim 5 (.var 911) _ (hSafeHi (hB' (hB' (hB' (hB' (hB' hb0))))) (by omega))) a4
  exact ofDerives (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))) h5
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))) h4
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))) h3
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))) h2
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))) h1
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' hb)))))) h0 a5))))))

theorem ltO_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (he1 : Prov Γ (.eq a1 a2)) (he2 : Prov Γ (.eq b1 b2)) (h : Prov Γ (LtO a1 b1)) :
    Prov Γ (LtO a2 b2) :=
  cmpO_congr ha1 hb1 (termBelow_zero 800) ha2 hb2 (termBelow_zero 800) he1 he2 (eqRefl _) h

theorem leO_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (he1 : Prov Γ (.eq a1 a2)) (he2 : Prov Γ (.eq b1 b2)) (h : Prov Γ (LeO a1 b1)) :
    Prov Γ (LeO a2 b2) :=
  orE h (orIL (ltO_congr ha1 hb1 ha2 hb2 (weakHead he1) (weakHead he2) assumeHead))
    (orIR (eqTrans (eqSymm (weakHead he1)) (eqTrans assumeHead (weakHead he2))))

theorem normLeP_congr {Γ : List Form} {p1 a1 s1 p2 a2 s2 : Term}
    (hp1 : TermBelow 800 p1) (ha1 : TermBelow 800 a1) (hs1 : TermBelow 800 s1)
    (hp2 : TermBelow 800 p2) (ha2 : TermBelow 800 a2) (hs2 : TermBelow 800 s2)
    (ep : Prov Γ (.eq p1 p2)) (ea : Prov Γ (.eq a1 a2)) (es : Prov Γ (.eq s1 s2))
    (h : Prov Γ (NormLeP p1 a1 s1)) : Prov Γ (NormLeP p2 a2 s2) := by
  have h1 : Prov Γ (NormLeP p2 a1 s1) := by
    have q := eqSubstCtx 906 p1 p2 (NormLeP (.var 906) a1 s1)
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) hp1) (safe_of_boundIn_below (normLeP_boundIn _ _ _) hp2) ep
      (by simp (disch := omega) only [normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 ha1, tb_sub_800 hs1]; exact h)
    simpa (disch := omega) only [normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 ha1, tb_sub_800 hs1] using q
  have h2 : Prov Γ (NormLeP p2 a2 s1) := by
    have q := eqSubstCtx 906 a1 a2 (NormLeP p2 (.var 906) s1)
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) ha1) (safe_of_boundIn_below (normLeP_boundIn _ _ _) ha2) ea
      (by simp (disch := omega) only [normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hs1]; exact h1)
    simpa (disch := omega) only [normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hs1] using q
  have q := eqSubstCtx 906 s1 s2 (NormLeP p2 a2 (.var 906))
    (safe_of_boundIn_below (normLeP_boundIn _ _ _) hs1) (safe_of_boundIn_below (normLeP_boundIn _ _ _) hs2) es
    (by simp (disch := omega) only [normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 ha2]; exact h2)
  simpa (disch := omega) only [normLeP_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 ha2] using q

theorem withinBoundP_congr {Γ : List Form} {p1 s1 n1 p2 s2 n2 : Term}
    (hp1 : TermBelow 800 p1) (hs1 : TermBelow 800 s1) (hn1 : TermBelow 800 n1)
    (hp2 : TermBelow 800 p2) (hs2 : TermBelow 800 s2) (hn2 : TermBelow 800 n2)
    (ep : Prov Γ (.eq p1 p2)) (es : Prov Γ (.eq s1 s2)) (en : Prov Γ (.eq n1 n2))
    (h : Prov Γ (WithinBoundP p1 s1 n1)) : Prov Γ (WithinBoundP p2 s2 n2) := by
  have h1 : Prov Γ (WithinBoundP p2 s1 n1) := by
    have q := eqSubstCtx 906 p1 p2 (WithinBoundP (.var 906) s1 n1)
      (safe_of_boundIn_below (withinBoundP_boundIn _ _ _) hp1) (safe_of_boundIn_below (withinBoundP_boundIn _ _ _) hp2) ep
      (by simp (disch := omega) only [withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hs1, tb_sub_800 hn1]; exact h)
    simpa (disch := omega) only [withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hs1, tb_sub_800 hn1] using q
  have h2 : Prov Γ (WithinBoundP p2 s2 n1) := by
    have q := eqSubstCtx 906 s1 s2 (WithinBoundP p2 (.var 906) n1)
      (safe_of_boundIn_below (withinBoundP_boundIn _ _ _) hs1) (safe_of_boundIn_below (withinBoundP_boundIn _ _ _) hs2) es
      (by simp (disch := omega) only [withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hn1]; exact h1)
    simpa (disch := omega) only [withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hn1] using q
  have q := eqSubstCtx 906 n1 n2 (WithinBoundP p2 s2 (.var 906))
    (safe_of_boundIn_below (withinBoundP_boundIn _ _ _) hn1) (safe_of_boundIn_below (withinBoundP_boundIn _ _ _) hn2) en
    (by simp (disch := omega) only [withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hs2]; exact h2)
  simpa (disch := omega) only [withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hs2] using q

theorem stepBoundP_congr {Γ : List Form} {p1 s1 t1 p2 s2 t2 : Term}
    (hp1 : TermBelow 800 p1) (hs1 : TermBelow 800 s1) (ht1 : TermBelow 800 t1)
    (hp2 : TermBelow 800 p2) (hs2 : TermBelow 800 s2) (ht2 : TermBelow 800 t2)
    (ep : Prov Γ (.eq p1 p2)) (es : Prov Γ (.eq s1 s2)) (et : Prov Γ (.eq t1 t2))
    (h : Prov Γ (StepBoundP p1 s1 t1)) : Prov Γ (StepBoundP p2 s2 t2) := by
  have h1 : Prov Γ (StepBoundP p2 s1 t1) := by
    have q := eqSubstCtx 906 p1 p2 (StepBoundP (.var 906) s1 t1)
      (safe_of_boundIn_below (stepBoundP_boundIn _ _ _) hp1) (safe_of_boundIn_below (stepBoundP_boundIn _ _ _) hp2) ep
      (by simp (disch := omega) only [stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hs1, tb_sub_800 ht1]; exact h)
    simpa (disch := omega) only [stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hs1, tb_sub_800 ht1] using q
  have h2 : Prov Γ (StepBoundP p2 s2 t1) := by
    have q := eqSubstCtx 906 s1 s2 (StepBoundP p2 (.var 906) t1)
      (safe_of_boundIn_below (stepBoundP_boundIn _ _ _) hs1) (safe_of_boundIn_below (stepBoundP_boundIn _ _ _) hs2) es
      (by simp (disch := omega) only [stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 ht1]; exact h1)
    simpa (disch := omega) only [stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 ht1] using q
  have q := eqSubstCtx 906 t1 t2 (StepBoundP p2 s2 (.var 906))
    (safe_of_boundIn_below (stepBoundP_boundIn _ _ _) ht1) (safe_of_boundIn_below (stepBoundP_boundIn _ _ _) ht2) et
    (by simp (disch := omega) only [stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hs2]; exact h2)
  simpa (disch := omega) only [stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hp2, tb_sub_800 hs2] using q

theorem rankLt_congr {Γ : List Form} {c1 r1 c2 r2 : Term}
    (hc1 : TermBelow 800 c1) (hr1 : TermBelow 800 r1) (hc2 : TermBelow 800 c2) (hr2 : TermBelow 800 r2)
    (ec : Prov Γ (.eq c1 c2)) (er : Prov Γ (.eq r1 r2)) (h : Prov Γ (RankLt c1 r1)) : Prov Γ (RankLt c2 r2) := by
  have h1 : Prov Γ (RankLt c2 r1) := by
    have q := eqSubstCtx 906 c1 c2 (RankLt (.var 906) r1)
      (safe_of_boundIn_below (rankLt_boundIn _ _) hc1) (safe_of_boundIn_below (rankLt_boundIn _ _) hc2) ec
      (by simp (disch := omega) only [rankLt_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hr1]; exact h)
    simpa (disch := omega) only [rankLt_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hr1] using q
  have q := eqSubstCtx 906 r1 r2 (RankLt c2 (.var 906))
    (safe_of_boundIn_below (rankLt_boundIn _ _) hr1) (safe_of_boundIn_below (rankLt_boundIn _ _) hr2) er
    (by simp (disch := omega) only [rankLt_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hc2]; exact h1)
  simpa (disch := omega) only [rankLt_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hc2] using q

theorem rankLe_congr {Γ : List Form} {c1 r1 c2 r2 : Term}
    (hc1 : TermBelow 800 c1) (hr1 : TermBelow 800 r1) (hc2 : TermBelow 800 c2) (hr2 : TermBelow 800 r2)
    (ec : Prov Γ (.eq c1 c2)) (er : Prov Γ (.eq r1 r2)) (h : Prov Γ (RankLe c1 r1)) : Prov Γ (RankLe c2 r2) := by
  have h1 : Prov Γ (RankLe c2 r1) := by
    have q := eqSubstCtx 906 c1 c2 (RankLe (.var 906) r1)
      (safe_of_boundIn_below (rankLe_boundIn _ _) hc1) (safe_of_boundIn_below (rankLe_boundIn _ _) hc2) ec
      (by simp (disch := omega) only [rankLe_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hr1]; exact h)
    simpa (disch := omega) only [rankLe_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hr1] using q
  have q := eqSubstCtx 906 r1 r2 (RankLe c2 (.var 906))
    (safe_of_boundIn_below (rankLe_boundIn _ _) hr1) (safe_of_boundIn_below (rankLe_boundIn _ _) hr2) er
    (by simp (disch := omega) only [rankLe_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hc2]; exact h1)
  simpa (disch := omega) only [rankLe_subst (z := 906) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte, tb_sub_800 hc2] using q

theorem allFreeBelow_horn_eval_subst {body : HornBody} (hv : body.Valid []) {N : Nat} {t : Term} (ht : TermBelow N t) :
    AllFreeBelow N ((body.eval (hornDerivable body)).subst hornV t) := by
  intro z hz
  rcases form_freeVars_subst_sub _ hornV t hz with ⟨hm, hne⟩ | htv
  · rcases HornBody.valid_eval_freeVars (P := fun _ => False) (fun u w hw => Or.inl (hornDerivable_freeVars hv u w hw)) hv z hm with rfl | hnil | hf
    · exact absurd rfl hne
    · exact nomatch hnil
    · exact False.elim hf
  · exact ht z htv

/-! ## 1. 6-Ary Horn Induction Infrastructure (`P6`, `Q6At`, `valid_ind_closed`) -/

def P6 (Q : Form) : Form :=
  .all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705
    (.imp (.eq (.var 0) (validTuple (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705)))
      ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705))))))))

abbrev Q6At (Q : Form) (p h Γ α r s : Term) : Form :=
  ((((((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h).subst 702 Γ).subst 703 α).subst 704 r).subst 705 s)

theorem p6_boundIn {Q : Form} (hBQ : AllBoundIn 706 906 Q) : AllBoundIn 700 906 (P6 Q) :=
  allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_eq _ _ _ _)
        (fun z hz => by
          rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz
          exact allBoundIn_mono (by omega) (by omega) hBQ z hz)))))))

theorem p6_not_795 {Q : Form} (hQ795 : 795 ∉ boundVars Q) : 795 ∉ boundVars (P6 Q) := by
  simp only [P6, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil, boundVars_subst, not_or]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, not_false, hQ795⟩

private theorem p6_inner_freeVars {Q : Form} (hQ6 : AllFreeBelow 6 Q) (w : Nat)
    (hw : w ∈ ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).freeVars) :
    w = 700 ∨ w = 701 ∨ w = 702 ∨ w = 703 ∨ w = 704 ∨ w = 705 := by
  rcases form_freeVars_subst_sub _ 5 (.var 705) hw with h5 | h5
  · rcases form_freeVars_subst_sub _ 4 (.var 704) h5.1 with h4 | h4
    · rcases form_freeVars_subst_sub _ 3 (.var 703) h4.1 with h3 | h3
      · rcases form_freeVars_subst_sub _ 2 (.var 702) h3.1 with h2 | h2
        · rcases form_freeVars_subst_sub _ 1 (.var 701) h2.1 with h1 | h1
          · rcases form_freeVars_subst_sub Q 0 (.var 700) h1.1 with h0 | h0
            · have := hQ6 w h0.1; omega
            · simp [Term.vars] at h0; exact Or.inl h0
          · simp [Term.vars] at h1; exact Or.inr (Or.inl h1)
        · simp [Term.vars] at h2; exact Or.inr (Or.inr (Or.inl h2))
      · simp [Term.vars] at h3; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · simp [Term.vars] at h4; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · simp [Term.vars] at h5; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

theorem p6_freeBelow1 {Q : Form} (hQ6 : AllFreeBelow 6 Q) : AllFreeBelow 1 (P6 Q) := by
  intro w hw
  simp only [P6, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, validTuple_vars, Term.vars, List.mem_singleton] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨hBody, h705⟩, h704⟩, h703⟩, h702⟩, h701⟩, h700⟩
  rcases hBody with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hq
  · omega
  · exact absurd rfl h700
  · exact absurd rfl h701
  · exact absurd rfl h702
  · exact absurd rfl h703
  · exact absurd rfl h704
  · exact absurd rfl h705
  · rcases p6_inner_freeVars hQ6 w hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h700
    · exact absurd rfl h701
    · exact absurd rfl h702
    · exact absurd rfl h703
    · exact absurd rfl h704
    · exact absurd rfl h705

theorem p6_subst0 {Q : Form} (hQ6 : AllFreeBelow 6 Q) (t : Term) :
    (P6 Q).subst 0 t =
      .all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705
        (.imp (.eq t (validTuple (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705)))
          ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)))))))) := by
  have hQ0 : 0 ∉ ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).freeVars := fun hm => by
    rcases p6_inner_freeVars hQ6 0 hm with h | h | h | h | h | h <;> omega
  simp only [P6, Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
    show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 0 by omega,
    Horn.form_subst_of_not_free _ 0 t hQ0]

theorem p6_mk {Δ : List Form} {Q : Form} {p h Γ α r s : Term}
    (hBQ : AllBoundIn 706 906 Q) (hQ6 : AllFreeBelow 6 Q) (hΔ : CtxFreeBelow 700 Δ)
    (hp : TermBelow 700 p) (hh : TermBelow 700 h) (hG : TermBelow 700 Γ)
    (ha : TermBelow 700 α) (hr : TermBelow 700 r) (hs : TermBelow 700 s)
    (heq : Prov Δ (.eq (.var 1) (validTuple p h Γ α r s))) (hq : Prov Δ (Q6At Q p h Γ α r s)) :
    Prov Δ ((P6 Q).subst 0 (.var 1)) := by
  rw [p6_subst0 hQ6]
  refine allI 700 (ctxFreeBelow_fresh hΔ (by omega)) (allI 701 (ctxFreeBelow_fresh hΔ (by omega))
    (allI 702 (ctxFreeBelow_fresh hΔ (by omega)) (allI 703 (ctxFreeBelow_fresh hΔ (by omega))
      (allI 704 (ctxFreeBelow_fresh hΔ (by omega)) (allI 705 (ctxFreeBelow_fresh hΔ (by omega)) (impI ?_))))))
  have hteq : Prov _ (.eq (validTuple p h Γ α r s) (validTuple (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705))) :=
    eqTrans (eqSymm (weakHead heq)) assumeHead
  have hB0 : AllBoundIn 706 906 ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have hB1 : AllBoundIn 706 906 (((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p) := fun z hz => by rw [boundVars_subst] at hz; exact hB0 z hz
  have hB2 : AllBoundIn 706 906 ((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h) := fun z hz => by rw [boundVars_subst] at hz; exact hB1 z hz
  have hB3 : AllBoundIn 706 906 (((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h).subst 702 Γ) := fun z hz => by rw [boundVars_subst] at hz; exact hB2 z hz
  have hB4 : AllBoundIn 706 906 ((((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h).subst 702 Γ).subst 703 α) := fun z hz => by rw [boundVars_subst] at hz; exact hB3 z hz
  have hB5 : AllBoundIn 706 906 (((((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h).subst 702 Γ).subst 703 α).subst 704 r) := fun z hz => by rw [boundVars_subst] at hz; exact hB4 z hz
  have s5 := eqSubstCtx 705 s (.var 705) _ (safe_of_boundIn_below hB5 (termBelow_mono (by omega) hs)) (safe_of_boundIn_below hB5 (termBelow_var (by omega))) (validTuple_inj6 hteq) (weakHead hq)
  rw [form_subst_self] at s5
  have s4 := eqSubstCtx 704 r (.var 704) _ (safe_of_boundIn_below hB4 (termBelow_mono (by omega) hr)) (safe_of_boundIn_below hB4 (termBelow_var (by omega))) (validTuple_inj5 hteq) s5
  rw [form_subst_self] at s4
  have s3 := eqSubstCtx 703 α (.var 703) _ (safe_of_boundIn_below hB3 (termBelow_mono (by omega) ha)) (safe_of_boundIn_below hB3 (termBelow_var (by omega))) (validTuple_inj4 hteq) s4
  rw [form_subst_self] at s3
  have s2 := eqSubstCtx 702 Γ (.var 702) _ (safe_of_boundIn_below hB2 (termBelow_mono (by omega) hG)) (safe_of_boundIn_below hB2 (termBelow_var (by omega))) (validTuple_inj3 hteq) s3
  rw [form_subst_self] at s2
  have s1 := eqSubstCtx 701 h (.var 701) _ (safe_of_boundIn_below hB1 (termBelow_mono (by omega) hh)) (safe_of_boundIn_below hB1 (termBelow_var (by omega))) (validTuple_inj2 hteq) s2
  rw [form_subst_self] at s1
  have s0 := eqSubstCtx 700 p (.var 700) _ (safe_of_boundIn_below hB0 (termBelow_mono (by omega) hp)) (safe_of_boundIn_below hB0 (termBelow_var (by omega))) (validTuple_inj1 hteq) s1
  rw [form_subst_self] at s0
  exact s0

theorem p6_use {Δ : List Form} {Q : Form} {p h Γ α r s : Term}
    (hBQ : AllBoundIn 706 906 Q) (hQ6 : AllFreeBelow 6 Q)
    (hp : TermBelow 700 p) (hh : TermBelow 700 h) (hG : TermBelow 700 Γ)
    (ha : TermBelow 700 α) (hr : TermBelow 700 r) (hs : TermBelow 700 s)
    (hP : Prov Δ ((P6 Q).subst 0 (validTuple p h Γ α r s))) : Prov Δ (Q6At Q p h Γ α r s) := by
  rw [p6_subst0 hQ6] at hP
  have hB0 : AllBoundIn 706 906 ((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hBQ z hz
  have hB1 : AllBoundIn 706 906 (((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p) := fun z hz => by rw [boundVars_subst] at hz; exact hB0 z hz
  have hB2 : AllBoundIn 706 906 ((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h) := fun z hz => by rw [boundVars_subst] at hz; exact hB1 z hz
  have hB3 : AllBoundIn 706 906 (((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h).subst 702 Γ) := fun z hz => by rw [boundVars_subst] at hz; exact hB2 z hz
  have hB4 : AllBoundIn 706 906 ((((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h).subst 702 Γ).subst 703 α) := fun z hz => by rw [boundVars_subst] at hz; exact hB3 z hz
  have hB5 : AllBoundIn 706 906 (((((((((((Q.subst 0 (.var 700)).subst 1 (.var 701)).subst 2 (.var 702)).subst 3 (.var 703)).subst 4 (.var 704)).subst 5 (.var 705)).subst 700 p).subst 701 h).subst 702 Γ).subst 703 α).subst 704 r) := fun z hz => by rw [boundVars_subst] at hz; exact hB4 z hz
  have e0 := allE 700 p _ (safe_of_boundIn_below (allBoundIn_all (lo := 701) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hB0))))))) (termBelow_mono (by omega) hp)) hP
  simp (disch := omega) only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
    show (704 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 700 by omega,
    tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr, tb_sub_700 hs] at e0
  have e1 := allE 701 h _ (safe_of_boundIn_below (allBoundIn_all (lo := 702) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hB1)))))) (termBelow_mono (by omega) hh)) e0
  simp (disch := omega) only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (704 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 701 by omega,
    tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr, tb_sub_700 hs] at e1
  have e2 := allE 702 Γ _ (safe_of_boundIn_below (allBoundIn_all (lo := 703) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hB2))))) (termBelow_mono (by omega) hG)) e1
  simp (disch := omega) only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (703 : Nat) ≠ 702 by omega, show (704 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 702 by omega,
    tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr, tb_sub_700 hs] at e2
  have e3 := allE 703 α _ (safe_of_boundIn_below (allBoundIn_all (lo := 704) (hi := 906) (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hB3)))) (termBelow_mono (by omega) ha)) e2
  simp (disch := omega) only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (704 : Nat) ≠ 703 by omega, show (705 : Nat) ≠ 703 by omega,
    tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr, tb_sub_700 hs] at e3
  have e4 := allE 704 r _ (safe_of_boundIn_below (allBoundIn_all (lo := 705) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) hB4))) (termBelow_mono (by omega) hr)) e3
  simp (disch := omega) only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show (705 : Nat) ≠ 704 by omega,
    tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr, tb_sub_700 hs] at e4
  have e5 := allE 705 s _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_eq _ _ _ _) hB5) (termBelow_mono (by omega) hs)) e4
  simp (disch := omega) only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr, tb_sub_700 hs] at e5
  exact impE e5 (eqRefl _)

theorem pAt6_use {Δ : List Form} {Q : Form} {p h Γ α r s : Term}
    (hBQ : AllBoundIn 706 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ6 : AllFreeBelow 6 Q)
    (hp : TermBelow 700 p) (hh : TermBelow 700 h) (hG : TermBelow 700 Γ)
    (ha : TermBelow 700 α) (hr : TermBelow 700 r) (hs : TermBelow 700 s)
    (hΔ : CtxFreeBelow 700 Δ)
    (hP : Prov Δ (PAt 795 ((P6 Q).subst 0 (.var 795)) (validTuple p h Γ α r s))) :
    Prov Δ (Q6At Q p h Γ α r s) :=
  p6_use hBQ hQ6 hp hh hG ha hr hs
    (pAtE_795 (P6 Q) (validTuple p h Γ α r s) (p6_boundIn hBQ) (p6_not_795 hQ795) (p6_freeBelow1 hQ6)
      (termBelow_validTuple hp hh hG ha hr hs) hΔ hP)

private theorem q6At_self {Q : Form} (hBQ : AllBoundIn 706 906 Q) (hQ6 : AllFreeBelow 6 Q) :
    Q6At Q (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) = Q := by
  have hb : ∀ k, k < 706 → k ∉ boundVars Q := fun k hk hm => by have := hBQ k hm; omega
  have hbS : ∀ {P : Form} {v : Nat} {t : Term} {k : Nat}, k ∉ boundVars P → k ∉ boundVars (P.subst v t) := fun h hm => by
    rw [boundVars_subst] at hm; exact h hm
  have hf : ∀ k, 6 ≤ k → k ∉ Q.freeVars := fun k hk => allFreeBelow_not_mem hQ6 hk
  have cancel : ∀ (P : Form) (x k : Nat), k ∉ P.freeVars → k ∉ boundVars P → (P.subst x (.var k)).subst k (.var x) = P := fun P x k hkf hkb => by
    rw [form_subst_comp_not_mem P x k (.var x) hkf hkb, form_subst_self]
  dsimp only [Q6At]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hbS (hbS (hbS (hb 5 (by omega))))))) (hbS (hbS (hbS (hbS (hbS (hb 700 (by omega)))))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hbS (hbS (hb 4 (by omega)))))) (hbS (hbS (hbS (hbS (hb 700 (by omega))))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hbS (hb 3 (by omega))))) (hbS (hbS (hbS (hb 700 (by omega)))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hb 2 (by omega)))) (hbS (hbS (hb 700 (by omega))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hb 1 (by omega))) (hbS (hb 700 (by omega)))]
  rw [cancel Q 0 700 (hf 700 (by omega)) (hb 700 (by omega))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hbS (hbS (hb 5 (by omega)))))) (hbS (hbS (hbS (hbS (hb 701 (by omega))))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hbS (hb 4 (by omega))))) (hbS (hbS (hbS (hb 701 (by omega)))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hb 3 (by omega)))) (hbS (hbS (hb 701 (by omega))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hb 2 (by omega))) (hbS (hb 701 (by omega)))]
  rw [cancel Q 1 701 (hf 701 (by omega)) (hb 701 (by omega))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hbS (hb 5 (by omega))))) (hbS (hbS (hbS (hb 702 (by omega)))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hb 4 (by omega)))) (hbS (hbS (hb 702 (by omega))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hb 3 (by omega))) (hbS (hb 702 (by omega)))]
  rw [cancel Q 2 702 (hf 702 (by omega)) (hb 702 (by omega))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hbS (hb 5 (by omega)))) (hbS (hbS (hb 703 (by omega))))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hb 4 (by omega))) (hbS (hb 703 (by omega)))]
  rw [cancel Q 3 703 (hf 703 (by omega)) (hb 703 (by omega))]
  rw [form_subst_comm_var _ (by omega) (by omega) (by omega) (hbS (hb 5 (by omega))) (hbS (hb 704 (by omega)))]
  rw [cancel Q 4 704 (hf 704 (by omega)) (hb 704 (by omega))]
  exact cancel Q 5 705 (hf 705 (by omega)) (hb 705 (by omega))

theorem horn_ind6_valid (O : BuchholzOracle) (Q : Form)
    (hBQ : AllBoundIn 706 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ6 : AllFreeBelow 6 Q)
    (hStep : Prov [(((validBody O).eval (fun u => .and (hornDerivable (validBody O) u) (PAt 795 ((P6 Q).subst 0 (.var 795)) u))).subst hornV (.var 1))]
      ((P6 Q).subst 0 (.var 1))) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.imp (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) Q))))))) := by
  have hInd := horn_ind_closed (validBody_valid O) (P6 Q) (p6_boundIn hBQ) (p6_not_795 hQ795) (p6_freeBelow1 hQ6) hStep
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
    (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI ?_))))))
  have hInst := allE (Γ := [Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)]) 0
    (validTuple (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
    (.imp (hornDerivable (validBody O) (.var 0)) (P6 Q))
    (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn (validBody_valid O) _)) (p6_boundIn hBQ))
      (termBelow_validTuple (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (tbV7 4) (tbV7 5))) (ofDerives hInd)
  simp only [Form.subst, horn_subst (validBody_valid O) (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hInst
  have hQ05 := p6_use hBQ hQ6 (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (tbV7 4) (tbV7 5) (impE hInst assumeHead)
  rwa [q6At_self hBQ hQ6] at hQ05

private theorem pAt6_subst {Q : Form} (hQ6 : AllFreeBelow 6 Q) {z : Nat} (hz : z ≠ 795) (t s : Term) :
    (PAt 795 ((P6 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P6 Q).subst 0 (.var 795)) (t.subst z s) := by
  have hnf : z ∉ ((P6 Q).subst 0 (.var 795)).freeVars := fun hm => by
    rcases form_freeVars_subst_sub (P6 Q) 0 (.var 795) hm with h1 | h2
    · have := p6_freeBelow1 hQ6 z h1.1; exact h1.2 (by omega)
    · simp [Term.vars] at h2; exact hz h2
  simp only [PAt, form_subst_ex_ne (show 795 ≠ z from Ne.symm hz), form_subst_and, Form.subst,
    Term.subst, show 795 ≠ z from Ne.symm hz, ↓reduceIte, Horn.form_subst_of_not_free _ z s hnf]

theorem hBM700 {f : Form} (h : AllBoundIn 800 906 f) : AllBoundIn 700 906 f :=
  allBoundIn_mono (by omega) (by omega) h

theorem hSubV_lo (O : BuchholzOracle) {z : Nat} {u : Term} (h2 : z < 900) (a1 a2 a3 a4 a5 a6 : Term) :
    (Valid O a1 a2 a3 a4 a5 a6).subst z u = Valid O (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) :=
  valid_subst O (Or.inl h2) _ _ _ _ _ _ _

theorem hSubCnf_lo {z : Nat} {u : Term} (h2 : z < 900) (a : Term) :
    (IsCNF a).subst z u = IsCNF (a.subst z u) := isCNF_subst (Or.inl h2) _ _

theorem hSubNorm_lo {z : Nat} {u : Term} (h2 : z < 820) (a1 a2 a3 : Term) :
    (NormLeP a1 a2 a3).subst z u = NormLeP (a1.subst z u) (a2.subst z u) (a3.subst z u) :=
  normLeP_subst (by omega) (by omega) (Or.inl (by omega)) _ _ _ _

theorem hSubMem_lo {z : Nat} {u : Term} (h2 : z < 900) (a xs : Term) :
    (MemL a xs).subst z u = MemL (a.subst z u) (xs.subst z u) := memL_subst (Or.inl h2) _ _ _

theorem hSubOk_lo {z : Nat} {u : Term} (h2 : z < 900) (e f : Term) :
    (FormOk e f).subst z u = FormOk (e.subst z u) (f.subst z u) := formOk_subst (Or.inl h2) _ _ _

theorem hSubAdd1_lo {z : Nat} {u : Term} (h2 : z < 820) (a1 a2 : Term) :
    (AddOneLt a1 a2).subst z u = AddOneLt (a1.subst z u) (a2.subst z u) :=
  addOneLt_subst (by omega) (Or.inl (by omega)) _ _ _

theorem hSubCmp_lo {z : Nat} {u : Term} (h2 : z < 900) (a1 a2 a3 : Term) :
    (CmpO a1 a2 a3).subst z u = CmpO (a1.subst z u) (a2.subst z u) (a3.subst z u) :=
  cmpO_subst (Or.inl h2) _ _ _ _

theorem hSubWb_lo {z : Nat} {u : Term} (h2 : z < 820) (a1 a2 a3 : Term) :
    (WithinBoundP a1 a2 a3).subst z u = WithinBoundP (a1.subst z u) (a2.subst z u) (a3.subst z u) :=
  withinBoundP_subst (by omega) (by omega) (by omega) (Or.inl (by omega)) _ _ _ _

theorem hSubInst_lo {z : Nat} {u : Term} (h2 : z < 900) (a1 a2 a3 a4 : Term) :
    (InstF a1 a2 a3 a4).subst z u = InstF (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) :=
  instF_subst (Or.inl h2) _ _ _ _ _

theorem hSubNeg_lo {z : Nat} {u : Term} (h2 : z < 900) (a1 a2 : Term) :
    (NegF a1 a2).subst z u = NegF (a1.subst z u) (a2.subst z u) := negF_subst (Or.inl h2) _ _ _

theorem hSubRlt_lo {z : Nat} {u : Term} (h2 : z < 820) (a1 a2 : Term) :
    (RankLt a1 a2).subst z u = RankLt (a1.subst z u) (a2.subst z u) :=
  rankLt_subst (by omega) (Or.inl (by omega)) _ _ _

theorem hSubRle_lo {z : Nat} {u : Term} (h2 : z < 820) (a1 a2 : Term) :
    (RankLe a1 a2).subst z u = RankLe (a1.subst z u) (a2.subst z u) :=
  rankLe_subst (by omega) (Or.inl (by omega)) _ _ _

theorem hSubPos_lo {z : Nat} {u : Term} (h2 : z < 820) (c : Term) :
    (IsPosF c).subst z u = IsPosF (c.subst z u) := isPosF_subst (by omega) (by omega) _ _

theorem hSubAL_lo (O : BuchholzOracle) {z : Nat} {u : Term} (h2 : z < 820) (a1 a2 a3 a4 a5 a6 a7 a8 : Term) :
    (O.AllLeaf a1 a2 a3 a4 a5 a6 a7 a8).subst z u =
      O.AllLeaf (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) :=
  O.allLeaf_subst (Or.inl h2) _ _ _ _ _ _ _ _ _

theorem hSubLL_lo (O : BuchholzOracle) {z : Nat} {u : Term} (h2 : z < 820) (a1 a2 a3 a4 a5 a6 : Term) :
    (O.LazyLeaf a1 a2 a3 a4 a5 a6).subst z u =
      O.LazyLeaf (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) :=
  O.lazyLeaf_subst (Or.inl h2) _ _ _ _ _ _ _

private abbrev indH (O : BuchholzOracle) (Q : Form) (t : Term) : Form :=
  .and (hornDerivable (validBody O) t) (PAt 795 ((P6 Q).subst 0 (.var 795)) t)

private theorem hBReq_ind (O : BuchholzOracle) {Q : Form} (hBQ : AllBoundIn 706 906 Q) (t : Term) :
    AllBoundIn 700 906 (indH O Q t) :=
  allBoundIn_and (allBoundIn_mono (by omega) (by omega) (hornDerivable_boundIn (validBody_valid O) _))
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (fun z hz => by rw [boundVars_subst] at hz; exact p6_boundIn hBQ z hz)))

private theorem hSubIndH_lo (O : BuchholzOracle) {Q : Form} (hQ6 : AllFreeBelow 6 Q) {z : Nat} {s : Term} (h1 : 800 ≤ z) (h2 : z < 900) (t : Term) :
    (indH O Q t).subst z s = indH O Q (t.subst z s) := by
  simp only [indH, form_subst_and, horn_subst (validBody_valid O) (x := z) (Or.inl (by omega)),
    pAt6_subst hQ6 (show z ≠ 795 by omega)]

private theorem vi_and (O : BuchholzOracle) (Q : Form)
    (hBQ : AllBoundIn 706 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ6 : AllFreeBelow 6 Q)
    (hGoal2 : AllFreeBelow 2 ((P6 Q).subst 0 (.var 1)))
    (hEv : AllFreeBelow 2 (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pAnd (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (andF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
            (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))))))))))))
    (hAnd : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (MemL (andF (.var 15) (.var 16)) (.var 11)) → Prov Δ' (FormOk nilL (andF (.var 15) (.var 16))) →
      Prov Δ' (LtO (.var 19) (.var 12)) → Prov Δ' (LtO (.var 20) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pAnd (.var 15) (.var 16) (.var 17) (.var 18)) (.var 11) (.var 12) (.var 13) (.var 14))) :
    Prov [exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pAnd (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (andF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
            (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))))))))))] ((P6 Q).subst 0 (.var 1)) := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] rfl (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _))
      (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBReq_ind O hBQ _) (hBReq_ind O hBQ _)))))))))
    (ctxFreeBelow_nil 2) hGoal2 hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubCmp_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
  have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
  refine withHead fun hHead => ?_
  have hPs := andER (andER (andER (andER (andER (andER (andER hHead))))))
  refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 3 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
  exact hAnd hC21 (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
    (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
    (andEL (andER (andER (andER (andER (andER (andER hHead)))))))
    (andEL (andEL hPs)) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER (andEL hPs)))
    (andEL (andER hPs)) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER (andER hPs)))

private theorem vi_ex (O : BuchholzOracle) (Q : Form)
    (hBQ : AllBoundIn 706 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ6 : AllFreeBelow 6 Q)
    (hGoal2 : AllFreeBelow 2 ((P6 Q).subst 0 (.var 1)))
    (hEv : AllFreeBelow 2 (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pEx (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (exF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (exF (.var hv5) (.var hv6)))
      (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv10))
      (.and (AddOneLt (.var hv9) (.var hv2))
            (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv10) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))))))))))))
    (hEx : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (MemL (exF (.var 15) (.var 16)) (.var 11)) → Prov Δ' (FormOk nilL (exF (.var 15) (.var 16))) →
      Prov Δ' (WithinBoundP (.var 10) (.var 14) (.var 17)) → Prov Δ' (InstF (.var 15) (.var 17) (.var 16) (.var 20)) →
      Prov Δ' (AddOneLt (.var 19) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 20) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 20) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pEx (.var 15) (.var 16) (.var 17) (.var 18)) (.var 11) (.var 12) (.var 13) (.var 14))) :
    Prov [exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pEx (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (exF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (exF (.var hv5) (.var hv6)))
      (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv10))
      (.and (AddOneLt (.var hv9) (.var hv2))
            (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv10) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))))))))))] ((P6 Q).subst 0 (.var 1)) := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] rfl (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _))
      (allBoundIn_and (hBM700 (withinBoundP_boundIn _ _ _)) (allBoundIn_and (hBM700 (instF_boundIn _ _ _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBReq_ind O hBQ _)))))))))
    (ctxFreeBelow_nil 2) hGoal2 hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubWb_lo, hSubInst_lo, hSubAdd1_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
  have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
  refine withHead fun hHead => ?_
  have hP := andER (andER (andER (andER (andER (andER (andER (andER hHead)))))))
  refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 4 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
  exact hEx hC21 (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
    (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
    (andEL (andER (andER (andER (andER (andER (andER hHead))))))) (andEL (andER (andER (andER (andER (andER (andER (andER hHead))))))))
    (andEL hP) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 20) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER hP))

private theorem vi_cut (O : BuchholzOracle) (Q : Form)
    (hBQ : AllBoundIn 706 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ6 : AllFreeBelow 6 Q)
    (hGoal2 : AllFreeBelow 2 ((P6 Q).subst 0 (.var 1)))
    (hEv : AllFreeBelow 2 (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pCut (.var hv5) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (FormOk nilL (.var hv5)) (.and (NegF (.var hv5) (.var hv6)) (.and (RankLt (.var hv5) (.var hv3))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
            (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))))))))))))))
    (hCut : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (FormOk nilL (.var 15)) → Prov Δ' (NegF (.var 15) (.var 16)) → Prov Δ' (RankLt (.var 15) (.var 13)) →
      Prov Δ' (LtO (.var 19) (.var 12)) → Prov Δ' (LtO (.var 20) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pCut (.var 15) (.var 17) (.var 18)) (.var 11) (.var 12) (.var 13) (.var 14))) :
    Prov [exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pCut (.var hv5) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (FormOk nilL (.var hv5)) (.and (NegF (.var hv5) (.var hv6)) (.and (RankLt (.var hv5) (.var hv3))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
            (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))))))))))))] ((P6 Q).subst 0 (.var 1)) := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] rfl (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (negF_boundIn _ _)) (allBoundIn_and (hBM700 (rankLt_boundIn _ _))
      (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBReq_ind O hBQ _) (hBReq_ind O hBQ _))))))))))
    (ctxFreeBelow_nil 2) hGoal2 hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubOk_lo, hSubNeg_lo, hSubRlt_lo, hSubCmp_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
  have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
  refine withHead fun hHead => ?_
  have hPs := andER (andER (andER (andER (andER (andER (andER (andER hHead)))))))
  refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 5 (termBelow_pair3T (tbV7 15) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
  exact hCut hC21 (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
    (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
    (andEL (andER (andER (andER (andER (andER (andER hHead))))))) (andEL (andER (andER (andER (andER (andER (andER (andER hHead))))))))
    (andEL (andEL hPs)) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER (andEL hPs)))
    (andEL (andER hPs)) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER (andER hPs)))

private theorem vi_red (O : BuchholzOracle) (Q : Form)
    (hBQ : AllBoundIn 706 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ6 : AllFreeBelow 6 Q)
    (hGoal2 : AllFreeBelow 2 ((P6 Q).subst 0 (.var 1)))
    (hEv : AllFreeBelow 2 (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pRed (.var hv5) (.var hv6) (.var hv8) (.var hv9)) (.var hv1) (consO (.var hv5) (.var hv2)) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv5)) (.and (NormLeP (.var hv0) (.var hv5) (.var hv4))
      (.and (IsPosF (.var hv6)) (.and (FormOk nilL (.var hv6)) (.and (NegF (.var hv6) (.var hv7))
      (.and (RankLe (.var hv6) (.var hv3)) (.and (LeO (.var hv10) (omegaPowO (.var hv5))) (.and (LeO (.var hv2) (omegaPowO (.var hv5)))
      (.and (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))
            (indH O Q (validTuple (.var hv0) (.var hv9) (consL (.var hv7) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))))))))))
    (hRed : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 15)) → Prov Δ' (NormLeP (.var 10) (.var 15) (.var 14)) →
      Prov Δ' (IsPosF (.var 16)) → Prov Δ' (FormOk nilL (.var 16)) → Prov Δ' (NegF (.var 16) (.var 17)) →
      Prov Δ' (RankLe (.var 16) (.var 13)) →
      Prov Δ' (LeO (.var 20) (omegaPowO (.var 15))) → Prov Δ' (LeO (.var 12) (omegaPowO (.var 15))) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Valid O (.var 10) (.var 19) (consL (.var 17) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 19) (consL (.var 17) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pRed (.var 15) (.var 16) (.var 18) (.var 19)) (.var 11) (consO (.var 15) (.var 12)) (.var 13) (.var 14))) :
    Prov [exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (.var 1) (validTuple (.var hv0) (pRed (.var hv5) (.var hv6) (.var hv8) (.var hv9)) (.var hv1) (consO (.var hv5) (.var hv2)) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv5)) (.and (NormLeP (.var hv0) (.var hv5) (.var hv4))
      (.and (IsPosF (.var hv6)) (.and (FormOk nilL (.var hv6)) (.and (NegF (.var hv6) (.var hv7))
      (.and (RankLe (.var hv6) (.var hv3)) (.and (LeO (.var hv10) (omegaPowO (.var hv5))) (.and (LeO (.var hv2) (omegaPowO (.var hv5)))
      (.and (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))
            (indH O Q (validTuple (.var hv0) (.var hv9) (consL (.var hv7) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))))))))] ((P6 Q).subst 0 (.var 1)) := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] rfl (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (isPosF_boundIn _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (negF_boundIn _ _))
      (allBoundIn_and (hBM700 (rankLe_boundIn _ _)) (allBoundIn_and (allBoundIn_or (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (allBoundIn_or (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)) (allBoundIn_and (hBReq_ind O hBQ _) (hBReq_ind O hBQ _)))))))))))
    (ctxFreeBelow_nil 2) hGoal2 hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, form_subst_or, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubPos_lo, hSubOk_lo, hSubNeg_lo, hSubRle_lo, hSubCmp_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
  have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
  refine withHead fun hHead => ?_
  have hPs := andER (andER (andER (andER (andER (andER (andER (andER (andER hHead))))))))
  refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 11 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 18) (tbV7 19)))
    (tbV7 11) (termBelow_consO (tbV7 15) (tbV7 12)) (tbV7 13) (tbV7 14) (andEL hHead) ?_
  exact hRed hC21 (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
    (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
    (andEL (andER (andER (andER (andER (andER (andER hHead))))))) (andEL (andER (andER (andER (andER (andER (andER (andER hHead))))))))
    (andEL (andER (andER (andER (andER (andER (andER (andER (andER hHead)))))))))
    (andEL (andEL hPs)) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER (andEL hPs)))
    (andEL (andER hPs)) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 19) (termBelow_consL (tbV7 17) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER (andER hPs)))

/-- Master 13-branch induction schema for `Valid O`, unpacking all existential witnesses
    and `Q6At` induction hypotheses uniformly into variables `10..20`. -/
theorem valid_ind_closed (O : BuchholzOracle) (Q : Form)
    (hBQ : AllBoundIn 706 906 Q) (hQ795 : 795 ∉ boundVars Q) (hQ6 : AllFreeBelow 6 Q)
    (hTrue : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) → Prov Δ' (MemL trueF (.var 11)) →
      Prov Δ' (Q6At Q (.var 10) pTrue (.var 11) (.var 12) (.var 13) (.var 14)))
    (hOr1 : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (MemL (orF (.var 15) (.var 16)) (.var 11)) → Prov Δ' (FormOk nilL (orF (.var 15) (.var 16))) →
      Prov Δ' (AddOneLt (.var 18) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 18) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 18) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pOr1 (.var 15) (.var 16) (.var 17)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hOr2 : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (MemL (orF (.var 15) (.var 16)) (.var 11)) → Prov Δ' (FormOk nilL (orF (.var 15) (.var 16))) →
      Prov Δ' (AddOneLt (.var 18) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (.var 16) (.var 11)) (.var 18) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (.var 16) (.var 11)) (.var 18) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pOr2 (.var 15) (.var 16) (.var 17)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hAnd : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (MemL (andF (.var 15) (.var 16)) (.var 11)) → Prov Δ' (FormOk nilL (andF (.var 15) (.var 16))) →
      Prov Δ' (LtO (.var 19) (.var 12)) → Prov Δ' (LtO (.var 20) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pAnd (.var 15) (.var 16) (.var 17) (.var 18)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hEx : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (MemL (exF (.var 15) (.var 16)) (.var 11)) → Prov Δ' (FormOk nilL (exF (.var 15) (.var 16))) →
      Prov Δ' (WithinBoundP (.var 10) (.var 14) (.var 17)) → Prov Δ' (InstF (.var 15) (.var 17) (.var 16) (.var 20)) →
      Prov Δ' (AddOneLt (.var 19) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 20) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 20) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pEx (.var 15) (.var 16) (.var 17) (.var 18)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hCut : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (FormOk nilL (.var 15)) → Prov Δ' (NegF (.var 15) (.var 16)) → Prov Δ' (RankLt (.var 15) (.var 13)) →
      Prov Δ' (LtO (.var 19) (.var 12)) → Prov Δ' (LtO (.var 20) (.var 12)) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (.var 15) (.var 11)) (.var 19) (.var 13) (.var 14)) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pCut (.var 15) (.var 17) (.var 18)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hAllLeaf : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (MemL (allF (.var 15) (.var 16)) (.var 11)) → Prov Δ' (FormOk nilL (allF (.var 15) (.var 16))) →
      Prov Δ' (O.AllLeaf (.var 10) (.var 17) (.var 15) (.var 16) (.var 11) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pAllLeaf (.var 15) (.var 16) (.var 17)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hLazy : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 12)) → Prov Δ' (NormLeP (.var 10) (.var 12) (.var 14)) →
      Prov Δ' (O.LazyLeaf (.var 10) (.var 15) (.var 11) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pLazy (.var 15)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hInvAndL : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (MemL (.var 15) (.var 11)) → Prov Δ' (FormOk nilL (andF (.var 15) (.var 16))) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (andF (.var 15) (.var 16)) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (andF (.var 15) (.var 16)) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pInvAndL (.var 15) (.var 16) (.var 17)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hInvAndR : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (MemL (.var 16) (.var 11)) → Prov Δ' (FormOk nilL (andF (.var 15) (.var 16))) →
      Prov Δ' (Valid O (.var 10) (.var 17) (consL (andF (.var 15) (.var 16)) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 17) (consL (andF (.var 15) (.var 16)) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pInvAndR (.var 15) (.var 16) (.var 17)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hAppAll : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (WithinBoundP (.var 10) (.var 14) (.var 17)) → Prov Δ' (InstF (.var 15) (.var 17) (.var 16) (.var 19)) →
      Prov Δ' (MemL (.var 19) (.var 11)) → Prov Δ' (FormOk nilL (allF (.var 15) (.var 16))) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (allF (.var 15) (.var 16)) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (allF (.var 15) (.var 16)) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pAppAll (.var 15) (.var 16) (.var 17) (.var 18)) (.var 11) (.var 12) (.var 13) (.var 14)))
    (hRed : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (IsCNF (.var 15)) → Prov Δ' (NormLeP (.var 10) (.var 15) (.var 14)) →
      Prov Δ' (IsPosF (.var 16)) → Prov Δ' (FormOk nilL (.var 16)) → Prov Δ' (NegF (.var 16) (.var 17)) →
      Prov Δ' (RankLe (.var 16) (.var 13)) →
      Prov Δ' (LeO (.var 20) (omegaPowO (.var 15))) → Prov Δ' (LeO (.var 12) (omegaPowO (.var 15))) →
      Prov Δ' (Valid O (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 18) (consL (.var 16) (.var 11)) (.var 20) (.var 13) (.var 14)) →
      Prov Δ' (Valid O (.var 10) (.var 19) (consL (.var 17) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 19) (consL (.var 17) (.var 11)) (.var 12) (.var 13) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pRed (.var 15) (.var 16) (.var 18) (.var 19)) (.var 11) (consO (.var 15) (.var 12)) (.var 13) (.var 14)))
    (hElim : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' →
      Prov Δ' (Valid O (.var 10) (.var 15) (.var 11) (.var 12) (.succ (.var 13)) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (.var 15) (.var 11) (.var 12) (.succ (.var 13)) (.var 14)) →
      Prov Δ' (Q6At Q (.var 10) (pElim (.var 15)) (.var 11) (omegaPowO (.var 12)) (.var 13) (.var 14))) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.imp (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) Q))))))) := by
  refine horn_ind6_valid O Q hBQ hQ795 hQ6 ?_
  have hEv2 : AllFreeBelow 2 (((validBody O).eval (indH O Q)).subst hornV (.var 1)) :=
    allFreeBelow_horn_ind_eval (validBody_valid O) (P6 Q) (p6_freeBelow1 hQ6) (by omega)
  have hGoal2 : AllFreeBelow 2 ((P6 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p6_freeBelow1 hQ6 z hz; omega)) (termBelow_var (by omega))
  have hEvEq : (((validBody O).eval (indH O Q)).subst hornV (.var 1)) =
      .or (exList [hv0, hv1, hv2, hv3, hv4]
        (.and (.eq (.var 1) (validTuple (.var hv0) pTrue (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4)) (MemL trueF (.var hv1))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pOr1 (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (orF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (orF (.var hv5) (.var hv6)))
        (.and (AddOneLt (.var hv8) (.var hv2))
              (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv8) (.var hv3) (.var hv4))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pOr2 (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (orF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (orF (.var hv5) (.var hv6)))
        (.and (AddOneLt (.var hv8) (.var hv2))
              (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv6) (.var hv1)) (.var hv8) (.var hv3) (.var hv4))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pAnd (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (andF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
        (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
        (.and (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
              (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pEx (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (exF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (exF (.var hv5) (.var hv6)))
        (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv10))
        (.and (AddOneLt (.var hv9) (.var hv2))
              (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv10) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pCut (.var hv5) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (FormOk nilL (.var hv5)) (.and (NegF (.var hv5) (.var hv6)) (.and (RankLt (.var hv5) (.var hv3))
        (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
        (.and (indH O Q (validTuple (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))
              (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))))))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pAllLeaf (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
        (.and (MemL (allF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (allF (.var hv5) (.var hv6)))
              (O.AllLeaf (.var hv0) (.var hv7) (.var hv5) (.var hv6) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pLazy (.var hv5)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
              (O.LazyLeaf (.var hv0) (.var hv5) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pInvAndL (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (MemL (.var hv5) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
              (indH O Q (validTuple (.var hv0) (.var hv7) (consL (andF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pInvAndR (.var hv5) (.var hv6) (.var hv7)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (MemL (.var hv6) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
              (indH O Q (validTuple (.var hv0) (.var hv7) (consL (andF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pAppAll (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
        (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv9))
        (.and (MemL (.var hv9) (.var hv1)) (.and (FormOk nilL (allF (.var hv5) (.var hv6)))
              (indH O Q (validTuple (.var hv0) (.var hv8) (consL (allF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))))
      (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pRed (.var hv5) (.var hv6) (.var hv8) (.var hv9)) (.var hv1) (consO (.var hv5) (.var hv2)) (.var hv3) (.var hv4)))
        (.and (IsCNF (.var hv5)) (.and (NormLeP (.var hv0) (.var hv5) (.var hv4))
        (.and (IsPosF (.var hv6)) (.and (FormOk nilL (.var hv6)) (.and (NegF (.var hv6) (.var hv7))
        (.and (RankLe (.var hv6) (.var hv3)) (.and (LeO (.var hv10) (omegaPowO (.var hv5))) (.and (LeO (.var hv2) (omegaPowO (.var hv5)))
        (.and (indH O Q (validTuple (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))
              (indH O Q (validTuple (.var hv0) (.var hv9) (consL (.var hv7) (.var hv1)) (.var hv2) (.var hv3) (.var hv4))))))))))))))
           (exList [hv0, hv1, hv2, hv3, hv4, hv5]
        (.and (.eq (.var 1) (validTuple (.var hv0) (pElim (.var hv5)) (.var hv1) (omegaPowO (.var hv2)) (.var hv3) (.var hv4)))
              (indH O Q (validTuple (.var hv0) (.var hv5) (.var hv1) (.var hv2) (.succ (.var hv3)) (.var hv4)))))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold validBody
    simp only [indH, HornBody.eval, exList_eval, exList, form_subst_or,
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
      horn_subst (validBody_valid O) (x := hornV) (Or.inl (by omega)),
      pAt6_subst hQ6 (show hornV ≠ 795 by omega),
      Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega,
      show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega, show hv6 ≠ hornV by omega, show hv7 ≠ hornV by omega,
      show hv8 ≠ hornV by omega, show hv9 ≠ hornV by omega, show hv10 ≠ hornV by omega]
  rw [hEvEq] at hEv2 ⊢
  refine orE13_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- 0. pTrue
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4] [10, 11, 12, 13, 14] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (hBM700 (memL_boundIn _ _)))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left hEv2) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 0 (termBelow_zero 700)) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL assumeHead) ?_
    exact hTrue hC21 (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))) (andER (andER (andER assumeHead)))
  · -- 1. pOr1
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [10, 11, 12, 13, 14, 15, 16, 17, 18] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
        (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBReq_ind O hBQ _)))))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine withHead fun hHead => ?_
    have hP := andER (andER (andER (andER (andER (andER hHead)))))
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 1 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
    exact hOr1 hC21 (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
      (andEL hP) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER hP))
  · -- 2. pOr2
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [10, 11, 12, 13, 14, 15, 16, 17, 18] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
        (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBReq_ind O hBQ _)))))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine withHead fun hHead => ?_
    have hP := andER (andER (andER (andER (andER (andER hHead)))))
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 2 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
    exact hOr2 hC21 (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
      (andEL hP) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER hP))
  · -- 3. pAnd
    exact vi_and O Q hBQ hQ795 hQ6 hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) hAnd
  · -- 4. pEx
    exact vi_ex O Q hBQ hQ795 hQ6 hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))) hEx
  · -- 5. pCut
    exact vi_cut O Q hBQ hQ795 hQ6 hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))) hCut
  · -- 6. pAllLeaf
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [10, 11, 12, 13, 14, 15, 16, 17] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
        (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBM700 (O.allLeaf_boundIn _ _ _ _ _ _ _ _)))))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAL_lo O, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 6 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL assumeHead) ?_
    exact hAllLeaf hC21 (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))) (andEL (andER (andER (andER assumeHead))))
      (andEL (andER (andER (andER (andER assumeHead))))) (andER (andER (andER (andER (andER assumeHead)))))
  · -- 7. pLazy
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5] [10, 11, 12, 13, 14, 15] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (hBM700 (O.lazyLeaf_boundIn _ _ _ _ _ _)))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubLL_lo O, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 7 (tbV7 15)) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL assumeHead) ?_
    exact hLazy hC21 (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))) (andER (andER (andER assumeHead)))
  · -- 8. pInvAndL
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [10, 11, 12, 13, 14, 15, 16, 17] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBReq_ind O hBQ _))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubMem_lo, hSubOk_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine withHead fun hHead => ?_
    have hP := andER (andER (andER hHead))
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 8 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
    exact hInvAndL hC21 (andEL (andER hHead)) (andEL (andER (andER hHead)))
      (andEL hP) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER hP))
  · -- 9. pInvAndR
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [10, 11, 12, 13, 14, 15, 16, 17] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBReq_ind O hBQ _))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubMem_lo, hSubOk_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine withHead fun hHead => ?_
    have hP := andER (andER (andER hHead))
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 9 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
    exact hInvAndR hC21 (andEL (andER hHead)) (andEL (andER (andER hHead)))
      (andEL hP) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER hP))
  · -- 10. pAppAll
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (withinBoundP_boundIn _ _ _)) (allBoundIn_and (hBM700 (instF_boundIn _ _ _ _))
        (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBReq_ind O hBQ _))))))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubWb_lo, hSubInst_lo, hSubMem_lo, hSubOk_lo, hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine withHead fun hHead => ?_
    have hP := andER (andER (andER (andER (andER hHead))))
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 10 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14) (andEL hHead) ?_
    exact hAppAll hC21 (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead)))))
      (andEL hP) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 18) (termBelow_consL (termBelow_allF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER hP))
  · -- 11. pRed
    exact vi_red O Q hBQ hQ795 hQ6 hGoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))))) hRed
  · -- 12. pElim
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5] [10, 11, 12, 13, 14, 15] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (hBReq_ind O hBQ _))
      (ctxFreeBelow_nil 2) hGoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubIndH_lo O hQ6, Term.subst, ↓reduceIte, if_neg] at hCtx ⊢
    have hC21 : CtxFreeBelow 21 _ := ctxFreeBelow_mono (by decide) hCtx
    refine withHead fun hHead => ?_
    have hP := andER hHead
    refine p6_mk hBQ hQ6 (ctxFreeBelow_mono (by omega) hC21) (tbV7 10) (termBelow_tagT 12 (tbV7 15))
      (tbV7 11) (termBelow_omegaPowO (tbV7 12)) (tbV7 13) (tbV7 14) (andEL hHead) ?_
    exact hElim hC21 (andEL hP) (pAt6_use hBQ hQ795 hQ6 (tbV7 10) (tbV7 15) (tbV7 11) (tbV7 12) (termBelow_succ (tbV7 13)) (tbV7 14) (ctxFreeBelow_mono (by omega) hC21) (andER hP))

/-! ## 2. `valid_isCNF_normLeP`, `valid_weak`, and `valid_mono_s` -/

theorem valid_isCNF_normLeP_closed (O : BuchholzOracle) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
            (.and (IsCNF (.var 3)) (NormLeP (.var 0) (.var 3) (.var 5)))))))))) := by
  let Q : Form := .and (IsCNF (.var 3)) (NormLeP (.var 0) (.var 3) (.var 5))
  have hBQ : AllBoundIn 706 906 Q :=
    allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (normLeP_boundIn _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    have := allBoundIn_and (isCNF_boundIn (.var 3)) (normLeP_boundIn (.var 0) (.var 3) (.var 5)) 795 hm; omega
  have hQ6 : AllFreeBelow 6 Q :=
    allFreeBelow_and (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 3) (.var 5) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
  have hEq : ∀ p h Γ α r s, TermBelow 700 p → TermBelow 700 α → TermBelow 700 s →
      Q6At Q p h Γ α r s = .and (IsCNF α) (NormLeP p α s) := fun p h Γ α r s hp ha hs => by
    simp (disch := omega) only [Q6At, Q, form_subst_and, csub_lo, nsub_lo, if_neg,
      Term.subst, ↓reduceIte, tb_sub_700 hp, tb_sub_700 ha]
  refine valid_ind_closed O Q hBQ hQ795 hQ6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ hc hn _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ hc hn _ _ _ _ _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ hc hn _ _ _ _ _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ hc hn _ _ _ _ _ _ _ _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ hc hn _ _ _ _ _ _ _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ hc hn _ _ _ _ _ _ _ _ _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ hc hn _ _ _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ hc hn _; rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)]; exact andI hc hn
  · intro _ _ _ _ _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH ⊢; exact hIH
  · intro _ _ _ _ _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH ⊢; exact hIH
  · intro _ _ _ _ _ _ _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH ⊢; exact hIH
  · intro _ _ hcnfμ hnormμ _ _ _ _ _ hle2 _ _ _ hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_consO (tbV7 15) (tbV7 12)) (tbV7 14)]
    exact andI (isCNF_cons_of_le_omegaPow (tbV8 15) (tbV8 12) hcnfμ (andEL hIH2) hle2)
      (normLeP_consO_of_le (tbV8 10) (tbV8 15) (tbV8 12) (tbV8 14)
        (isCNF_to_raw (tbV8 15) hcnfμ) (isCNF_to_raw (tbV8 12) (andEL hIH2)) hle2 hnormμ (andER hIH2))
  · intro _ _ _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_omegaPowO (tbV7 12)) (tbV7 14)]
    exact andI (isCNF_omegaPow (tbV8 12) (andEL hIH)) (normLeP_omegaPow (tbV8 10) (tbV8 12) (tbV8 14) (andER hIH))

theorem valid_isCNF_normLeP (O : BuchholzOracle) {Δ : List Form} {p h Γ α r s : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hG : TermBelow 800 Γ)
    (ha : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O p h Γ α r s)) : Prov Δ (.and (IsCNF α) (NormLeP p α s)) := by
  have hi := inst012345 (Γ := Δ) (valid_isCNF_normLeP_closed O)
    (allBoundIn_imp (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (isCNF_boundIn _) (normLeP_boundIn _ _ _))) hp hh hG ha hr hs
  simp (disch := omega) only [Form.subst, form_subst_and,
    vsub_lo O, vsub_hi O, csub_lo, csub_hi, nsub_lo, nsub_hi, if_neg,
    Term.subst, ↓reduceIte, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 hG, tb_sub_800 ha, tb_sub_800 hr] at hi
  exact impE hi hv

theorem valid_isCNF (O : BuchholzOracle) {Δ : List Form} {p h Γ α r s : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hG : TermBelow 800 Γ)
    (ha : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O p h Γ α r s)) : Prov Δ (IsCNF α) :=
  andEL (valid_isCNF_normLeP O hp hh hG ha hr hs hv)

theorem valid_normLeP (O : BuchholzOracle) {Δ : List Form} {p h Γ α r s : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hG : TermBelow 800 Γ)
    (ha : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O p h Γ α r s)) : Prov Δ (NormLeP p α s) :=
  andER (valid_isCNF_normLeP O hp hh hG ha hr hs hv)

theorem valid_weak_closed (O : BuchholzOracle) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
        (.all 710 (.imp (SubL (.var 2) (.var 710)) (Valid O (.var 0) (.var 1) (.var 710) (.var 3) (.var 4) (.var 5))))))))))) := by
  let Q : Form := .all 710 (.imp (SubL (.var 2) (.var 710)) (Valid O (.var 0) (.var 1) (.var 710) (.var 3) (.var 4) (.var 5)))
  have hBQ : AllBoundIn 706 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _))
      (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _)))
  have hQ795 : 795 ∉ boundVars Q := by
    simp only [Q, boundVars, List.mem_cons, List.mem_append, not_or]
    exact ⟨by omega, fun hm => by have := subL_boundIn (.var 2) (.var 710) 795 hm; omega,
      fun hm => by have := valid_boundIn O (.var 0) (.var 1) (.var 710) (.var 3) (.var 4) (.var 5) 795 hm; omega⟩
  have hQ6 : AllFreeBelow 6 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases subL_freeVars (.var 2) (.var 710) z h1 with h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inl h
    · have hv := (validTuple_vars (.var 0) (.var 1) (.var 710) (.var 3) (.var 4) (.var 5) z).mp (hornDerivable_freeVars (validBody_valid O) _ z h2)
      rcases hv with h | h | h | h | h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  have hEq : ∀ p h Γ α r s, TermBelow 700 p → TermBelow 700 h → TermBelow 700 Γ → TermBelow 700 α → TermBelow 700 r → TermBelow 700 s →
      Q6At Q p h Γ α r s = .all 710 (.imp (SubL Γ (.var 710)) (Valid O p h (.var 710) α r s)) := fun p h Γ α r s hp hh hG ha hr hs => by
    have hAllNe : ∀ {z : Nat} {f : Form} {u : Term}, 710 ≠ z → (Form.all 710 f).subst z u = .all 710 (f.subst z u) := fun hne => by simp [Form.subst, hne]
    simp (disch := omega) only [Q6At, Q, hAllNe, Form.subst, ssub_lo, vsub_lo O, if_neg,
      Term.subst, ↓reduceIte, tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr]
  have useIH7 : ∀ {Δ' : List Form} {p h Γ0 Γ1 α r s : Term},
      TermBelow 700 p → TermBelow 700 h → TermBelow 700 Γ0 → TermBelow 800 Γ1 → TermBelow 700 α → TermBelow 700 r → TermBelow 700 s →
      Prov Δ' (.all 710 (.imp (SubL Γ0 (.var 710)) (Valid O p h (.var 710) α r s))) →
      Prov Δ' (SubL Γ0 Γ1) → Prov Δ' (Valid O p h Γ1 α r s) := fun {Δ' p h Γ0 Γ1 α r s} hp hh hG0 hG1 ha hr hs hAll hSub => by
    have hi := allE 710 Γ1 _ (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)) hG1) hAll
    simp (disch := omega) only [Form.subst, subL_subst (z := 710) (by omega) (Or.inl (by omega)),
      valid_subst O (z := 710) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG0, tb_sub_700 ha, tb_sub_700 hr, tb_sub_700 hs] at hi
    exact impE hi hSub
  have hFr710 : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' → FreshInCtx 710 Δ' := fun hC => ctxFreeBelow_fresh (ctxFreeBelow_mono (N := 710) (by omega) hC) (by omega)
  refine valid_ind_closed O Q hBQ hQ795 hQ6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ hC hc hn hm
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 0 (termBelow_zero 700)) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_true O (tbV8 10) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14) (weakHead hc) (weakHead hn)
      (subL_mem (termBelow_trueF 800) (tbV8 11) (tbV8 710) assumeHead (weakHead hm))
  · intro _ hC hc hn hm hok hlt _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 1 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_or1 O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 710) (tbV8 12) (tbV8 18) (tbV8 13) (tbV8 14)
      (weakHead hc) (weakHead hn) (subL_mem (termBelow_orF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead (weakHead hm))
      (weakHead hok) (weakHead hlt)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (termBelow_consL (tbV8 15) (tbV8 710)) (tbV7 18) (tbV7 13) (tbV7 14)
        (weakHead hIH) (subL_cons_mono (tbV8 15) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hc hn hm hok hlt _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 2 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_or2 O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 710) (tbV8 12) (tbV8 18) (tbV8 13) (tbV8 14)
      (weakHead hc) (weakHead hn) (subL_mem (termBelow_orF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead (weakHead hm))
      (weakHead hok) (weakHead hlt)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 16) (tbV7 11)) (termBelow_consL (tbV8 16) (tbV8 710)) (tbV7 18) (tbV7 13) (tbV7 14)
        (weakHead hIH) (subL_cons_mono (tbV8 16) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hc hn hm hok hlt1 hlt2 _ hIH1 _ hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14)] at hIH1
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14)] at hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 3 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_and O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 710) (tbV8 12) (tbV8 19) (tbV8 20) (tbV8 13) (tbV8 14)
      (weakHead hc) (weakHead hn) (subL_mem (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead (weakHead hm))
      (weakHead hok) (weakHead hlt1) (weakHead hlt2)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (termBelow_consL (tbV8 15) (tbV8 710)) (tbV7 19) (tbV7 13) (tbV7 14)
        (weakHead hIH1) (subL_cons_mono (tbV8 15) (tbV8 11) (tbV8 710) assumeHead))
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (termBelow_consL (tbV8 16) (tbV8 710)) (tbV7 20) (tbV7 13) (tbV7 14)
        (weakHead hIH2) (subL_cons_mono (tbV8 16) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hc hn hm hok hwb hinst hlt _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 20) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 4 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_ex O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 710) (tbV8 12) (tbV8 19) (tbV8 20) (tbV8 13) (tbV8 14)
      (weakHead hc) (weakHead hn) (subL_mem (termBelow_exF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead (weakHead hm))
      (weakHead hok) (weakHead hwb) (weakHead hinst) (weakHead hlt)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 20) (tbV7 11)) (termBelow_consL (tbV8 20) (tbV8 710)) (tbV7 19) (tbV7 13) (tbV7 14)
        (weakHead hIH) (subL_cons_mono (tbV8 20) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hc hn hok hneg hrk hlt1 hlt2 _ hIH1 _ hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14)] at hIH1
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14)] at hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 5 (termBelow_pair3T (tbV7 15) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_cut O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 710) (tbV8 12) (tbV8 19) (tbV8 20) (tbV8 13) (tbV8 14)
      (weakHead hc) (weakHead hn) (weakHead hok) (weakHead hneg) (weakHead hrk) (weakHead hlt1) (weakHead hlt2)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (termBelow_consL (tbV8 15) (tbV8 710)) (tbV7 19) (tbV7 13) (tbV7 14)
        (weakHead hIH1) (subL_cons_mono (tbV8 15) (tbV8 11) (tbV8 710) assumeHead))
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (termBelow_consL (tbV8 16) (tbV8 710)) (tbV7 20) (tbV7 13) (tbV7 14)
        (weakHead hIH2) (subL_cons_mono (tbV8 16) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hc hn hm hok hl
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 6 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_allLeaf O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14)
      (weakHead hc) (weakHead hn) (subL_mem (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead (weakHead hm))
      (weakHead hok) (O.allLeaf_weak (tbV8 10) (tbV8 17) (tbV8 15) (tbV8 16) (tbV8 11) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14) assumeHead (weakHead hl))
  · intro _ hC hc hn hl
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 7 (tbV7 15)) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_lazy O (tbV8 10) (tbV8 15) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14)
      (weakHead hc) (weakHead hn) (O.lazyLeaf_weak (tbV8 10) (tbV8 15) (tbV8 11) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14) assumeHead (weakHead hl))
  · intro _ hC hm hok _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 8 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_invAndL O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14)
      (subL_mem (tbV8 15) (tbV8 11) (tbV8 710) assumeHead (weakHead hm)) (weakHead hok)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 710)) (tbV7 12) (tbV7 13) (tbV7 14)
        (weakHead hIH) (subL_cons_mono (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hm hok _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 9 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_invAndR O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14)
      (subL_mem (tbV8 16) (tbV8 11) (tbV8 710) assumeHead (weakHead hm)) (weakHead hok)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 710)) (tbV7 12) (tbV7 13) (tbV7 14)
        (weakHead hIH) (subL_cons_mono (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hwb hinst hm hok _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (termBelow_allF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 10 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_appAll O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 19) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14)
      (weakHead hwb) (weakHead hinst) (subL_mem (tbV8 19) (tbV8 11) (tbV8 710) assumeHead (weakHead hm)) (weakHead hok)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (termBelow_allF (tbV7 15) (tbV7 16)) (tbV7 11))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 710)) (tbV7 12) (tbV7 13) (tbV7 14)
        (weakHead hIH) (subL_cons_mono (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC hcnfμ hnormμ hpos hok hneg hrk hle1 hle2 _ hIH1 _ hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14)] at hIH1
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 19) (termBelow_consL (tbV7 17) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 11 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 18) (tbV7 19))) (tbV7 11) (termBelow_consO (tbV7 15) (tbV7 12)) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_red O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 19) (tbV8 710) (tbV8 20) (tbV8 12) (tbV8 13) (tbV8 14)
      (weakHead hcnfμ) (weakHead hnormμ) (weakHead hpos) (weakHead hok) (weakHead hneg) (weakHead hrk) (weakHead hle1) (weakHead hle2)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (termBelow_consL (tbV8 16) (tbV8 710)) (tbV7 20) (tbV7 13) (tbV7 14)
        (weakHead hIH1) (subL_cons_mono (tbV8 16) (tbV8 11) (tbV8 710) assumeHead))
      (useIH7 (tbV7 10) (tbV7 19) (termBelow_consL (tbV7 17) (tbV7 11)) (termBelow_consL (tbV8 17) (tbV8 710)) (tbV7 12) (tbV7 13) (tbV7 14)
        (weakHead hIH2) (subL_cons_mono (tbV8 17) (tbV8 11) (tbV8 710) assumeHead))
  · intro _ hC _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 15) (tbV7 11) (tbV7 12) (termBelow_succ (tbV7 13)) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 12 (tbV7 15)) (tbV7 11) (termBelow_omegaPowO (tbV7 12)) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_elim O (tbV8 10) (tbV8 15) (tbV8 710) (tbV8 12) (tbV8 13) (tbV8 14)
      (useIH7 (tbV7 10) (tbV7 15) (tbV7 11) (tbV8 710) (tbV7 12) (termBelow_succ (tbV7 13)) (tbV7 14) (weakHead hIH) assumeHead)

theorem valid_weak (O : BuchholzOracle) {Δ : List Form} {p h Γ0 Γ α r s : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hG0 : TermBelow 800 Γ0) (hG : TermBelow 800 Γ)
    (ha : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hsub : Prov Δ (SubL Γ0 Γ)) (hv : Prov Δ (Valid O p h Γ0 α r s)) :
    Prov Δ (Valid O p h Γ α r s) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
      (.imp (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
        (.imp (SubL (.var 2) (.var 6)) (Valid O (.var 0) (.var 1) (.var 6) (.var 3) (.var 4) (.var 5)))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
      (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _)
      (allI 6 (freshInCtx_nil _) (allI 7 (freshInCtx_nil _) (impI (impI ?_)))))))))
    have hInst := allE (Γ := [SubL (.var 2) (.var 6), Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives (valid_weak_closed O))
    rw [form_subst_self] at hInst
    have h1 := allE 1 (.var 1) _ (safe_self 1 _) hInst; rw [form_subst_self] at h1
    have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
    have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
    have h4 := allE 4 (.var 4) _ (safe_self 4 _) h3; rw [form_subst_self] at h4
    have h5 := allE 5 (.var 5) _ (safe_self 5 _) h4; rw [form_subst_self] at h5
    have h6 := allE 710 (.var 6) _ (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)) (tbV8 6)) (impE h5 (weakHead assumeHead))
    simp only [Form.subst, subL_subst (z := 710) (by omega) (Or.inl (by omega)), valid_subst O (z := 710) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 710 by omega, show (1 : Nat) ≠ 710 by omega, show (2 : Nat) ≠ 710 by omega,
      show (3 : Nat) ≠ 710 by omega, show (4 : Nat) ≠ 710 by omega, show (5 : Nat) ≠ 710 by omega] at h6
    exact impE h6 assumeHead
  have hi := inst01234567 (Γ := Δ) hClosed
    (allBoundIn_imp (valid_boundIn O _ _ _ _ _ _) (allBoundIn_imp (subL_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)))
    hp hh hG0 ha hr hs hG (termBelow_zero 800)
  simp (disch := omega) only [Form.subst, vsub_lo O, vsub_hi O, ssub_lo, ssub_hi, if_neg,
    Term.subst, ↓reduceIte, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 hG0, tb_sub_800 ha, tb_sub_800 hr, tb_sub_800 hs, tb_sub_800 hG] at hi
  exact impE (impE hi hv) hsub

theorem valid_mono_s_closed (O : BuchholzOracle) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
        (.all 710 (.imp (.le (.var 5) (.var 710)) (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 710))))))))))) := by
  let Q : Form := .all 710 (.imp (.le (.var 5) (.var 710)) (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 710)))
  have hBQ : AllBoundIn 706 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _)))
  have hQ795 : 795 ∉ boundVars Q := by
    simp only [Q, Form.le, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil, not_or]
    exact ⟨by omega, not_false, fun hm => by have := valid_boundIn O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 710) 795 hm; omega⟩
  have hQ6 : AllFreeBelow 6 Q := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with (rfl | rfl) | h2
    · exact Or.inr (by omega)
    · exact Or.inl rfl
    · have hv := (validTuple_vars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 710) z).mp (hornDerivable_freeVars (validBody_valid O) _ z h2)
      rcases hv with h | h | h | h | h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl h
  have hEq : ∀ p h Γ α r s, TermBelow 700 p → TermBelow 700 h → TermBelow 700 Γ → TermBelow 700 α → TermBelow 700 r → TermBelow 700 s →
      Q6At Q p h Γ α r s = .all 710 (.imp (.le s (.var 710)) (Valid O p h Γ α r (.var 710))) := fun p h Γ α r s hp hh hG ha hr hs => by
    have hAllNe : ∀ {z : Nat} {f : Form} {u : Term}, 710 ≠ z → (Form.all 710 f).subst z u = .all 710 (f.subst z u) := fun hne => by simp [Form.subst, hne]
    simp (disch := omega) only [Q6At, Q, hAllNe, Form.subst, subst_le, vsub_lo O, if_neg,
      Term.subst, ↓reduceIte, tb_sub_700 hp, tb_sub_700 hh, tb_sub_700 hG, tb_sub_700 ha, tb_sub_700 hr]
  have useIH7 : ∀ {Δ' : List Form} {p h Γ α r s : Term},
      TermBelow 700 p → TermBelow 700 h → TermBelow 700 Γ → TermBelow 700 α → TermBelow 700 r → TermBelow 700 s →
      Prov Δ' (.all 710 (.imp (.le s (.var 710)) (Valid O p h Γ α r (.var 710)))) →
      Prov Δ' (.le s (.var 710)) → Prov Δ' (Valid O p h Γ α r (.var 710)) := fun _ _ _ _ _ _ hAll hLe => by
    have hi := allE 710 (.var 710) _ (safe_self 710 _) hAll
    rw [form_subst_self] at hi; exact impE hi hLe
  have hFr710 : ∀ {Δ' : List Form}, CtxFreeBelow 21 Δ' → FreshInCtx 710 Δ' := fun hC => ctxFreeBelow_fresh (ctxFreeBelow_mono (N := 710) (by omega) hC) (by omega)
  refine valid_ind_closed O Q hBQ hQ795 hQ6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ hC hc hn hm
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 0 (termBelow_zero 700)) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_true O (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 710) (weakHead hc)
      (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn)) (weakHead hm)
  · intro _ hC hc hn hm hok hlt _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 1 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_or1 O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 11) (tbV8 12) (tbV8 18) (tbV8 13) (tbV8 710)
      (weakHead hc) (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn))
      (weakHead hm) (weakHead hok) (weakHead hlt)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14) (weakHead hIH) assumeHead)
  · intro _ hC hc hn hm hok hlt _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 2 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_or2 O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 11) (tbV8 12) (tbV8 18) (tbV8 13) (tbV8 710)
      (weakHead hc) (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn))
      (weakHead hm) (weakHead hok) (weakHead hlt)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 18) (tbV7 13) (tbV7 14) (weakHead hIH) assumeHead)
  · intro _ hC hc hn hm hok hlt1 hlt2 _ hIH1 _ hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14)] at hIH1
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14)] at hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 3 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_and O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 11) (tbV8 12) (tbV8 19) (tbV8 20) (tbV8 13) (tbV8 710)
      (weakHead hc) (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn))
      (weakHead hm) (weakHead hok) (weakHead hlt1) (weakHead hlt2)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14) (weakHead hIH1) assumeHead)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14) (weakHead hIH2) assumeHead)
  · intro _ hC hc hn hm hok hwb hinst hlt _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 20) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 4 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_ex O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 11) (tbV8 12) (tbV8 19) (tbV8 20) (tbV8 13) (tbV8 710)
      (weakHead hc) (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn))
      (weakHead hm) (weakHead hok)
      (withinBoundP_mono_s (tbV8 10) (tbV8 14) (tbV8 710) (tbV8 17) assumeHead (weakHead hwb)) (weakHead hinst) (weakHead hlt)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 20) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14) (weakHead hIH) assumeHead)
  · intro _ hC hc hn hok hneg hrk hlt1 hlt2 _ hIH1 _ hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14)] at hIH1
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14)] at hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 5 (termBelow_pair3T (tbV7 15) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_cut O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 11) (tbV8 12) (tbV8 19) (tbV8 20) (tbV8 13) (tbV8 710)
      (weakHead hc) (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn))
      (weakHead hok) (weakHead hneg) (weakHead hrk) (weakHead hlt1) (weakHead hlt2)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (tbV7 15) (tbV7 11)) (tbV7 19) (tbV7 13) (tbV7 14) (weakHead hIH1) assumeHead)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14) (weakHead hIH2) assumeHead)
  · intro _ hC hc hn hm hok hl
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 6 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_allLeaf O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 710)
      (weakHead hc) (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn))
      (weakHead hm) (weakHead hok)
      (O.allLeaf_mono_s (tbV8 10) (tbV8 17) (tbV8 15) (tbV8 16) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 14) (tbV8 710) assumeHead (weakHead hl))
  · intro _ hC hc hn hl
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 7 (tbV7 15)) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_lazy O (tbV8 10) (tbV8 15) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 710)
      (weakHead hc) (normLeP_mono_s (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 12) (weakHead hc)) assumeHead (weakHead hn))
      (O.lazyLeaf_mono_s (tbV8 10) (tbV8 15) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 14) (tbV8 710) assumeHead (weakHead hl))
  · intro _ hC hm hok _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 8 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_invAndL O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 710)
      (weakHead hm) (weakHead hok)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (weakHead hIH) assumeHead)
  · intro _ hC hm hok _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 9 (termBelow_pair3T (tbV7 15) (tbV7 16) (tbV7 17))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_invAndR O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 710)
      (weakHead hm) (weakHead hok)
      (useIH7 (tbV7 10) (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (weakHead hIH) assumeHead)
  · intro _ hC hwb hinst hm hok _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (termBelow_allF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 10 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 17) (tbV7 18))) (tbV7 11) (tbV7 12) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_appAll O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 19) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 710)
      (withinBoundP_mono_s (tbV8 10) (tbV8 14) (tbV8 710) (tbV8 17) assumeHead (weakHead hwb)) (weakHead hinst) (weakHead hm) (weakHead hok)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (termBelow_allF (tbV7 15) (tbV7 16)) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (weakHead hIH) assumeHead)
  · intro _ hC hcnfμ hnormμ hpos hok hneg hrk hle1 hle2 _ hIH1 _ hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14)] at hIH1
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 19) (termBelow_consL (tbV7 17) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14)] at hIH2
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 11 (termBelow_pair4T (tbV7 15) (tbV7 16) (tbV7 18) (tbV7 19))) (tbV7 11) (termBelow_consO (tbV7 15) (tbV7 12)) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_red O (tbV8 10) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 19) (tbV8 11) (tbV8 20) (tbV8 12) (tbV8 13) (tbV8 710)
      (weakHead hcnfμ) (normLeP_mono_s (tbV8 10) (tbV8 15) (tbV8 14) (tbV8 710) (isCNF_to_raw (tbV8 15) (weakHead hcnfμ)) assumeHead (weakHead hnormμ))
      (weakHead hpos) (weakHead hok) (weakHead hneg) (weakHead hrk) (weakHead hle1) (weakHead hle2)
      (useIH7 (tbV7 10) (tbV7 18) (termBelow_consL (tbV7 16) (tbV7 11)) (tbV7 20) (tbV7 13) (tbV7 14) (weakHead hIH1) assumeHead)
      (useIH7 (tbV7 10) (tbV7 19) (termBelow_consL (tbV7 17) (tbV7 11)) (tbV7 12) (tbV7 13) (tbV7 14) (weakHead hIH2) assumeHead)
  · intro _ hC _ hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (tbV7 15) (tbV7 11) (tbV7 12) (termBelow_succ (tbV7 13)) (tbV7 14)] at hIH
    rw [hEq _ _ _ _ _ _ (tbV7 10) (termBelow_tagT 12 (tbV7 15)) (tbV7 11) (termBelow_omegaPowO (tbV7 12)) (tbV7 13) (tbV7 14)]
    refine allI 710 (hFr710 hC) (impI ?_)
    exact valid_elim O (tbV8 10) (tbV8 15) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 710)
      (useIH7 (tbV7 10) (tbV7 15) (tbV7 11) (tbV7 12) (termBelow_succ (tbV7 13)) (tbV7 14) (weakHead hIH) assumeHead)

theorem valid_mono_s (O : BuchholzOracle) {Δ : List Form} {p h Γ α r s1 s2 : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hG : TermBelow 800 Γ)
    (ha : TermBelow 800 α) (hr : TermBelow 800 r) (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2)
    (hle : Prov Δ (.le s1 s2)) (hv : Prov Δ (Valid O p h Γ α r s1)) :
    Prov Δ (Valid O p h Γ α r s2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
      (.imp (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
        (.imp (.le (.var 5) (.var 6)) (Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
      (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _)
      (allI 6 (freshInCtx_nil _) (allI 7 (freshInCtx_nil _) (impI (impI ?_)))))))))
    have hInst := allE (Γ := [.le (.var 5) (.var 6), Valid O (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives (valid_mono_s_closed O))
    rw [form_subst_self] at hInst
    have h1 := allE 1 (.var 1) _ (safe_self 1 _) hInst; rw [form_subst_self] at h1
    have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
    have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
    have h4 := allE 4 (.var 4) _ (safe_self 4 _) h3; rw [form_subst_self] at h4
    have h5 := allE 5 (.var 5) _ (safe_self 5 _) h4; rw [form_subst_self] at h5
    have h6 := allE 710 (.var 6) _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_lt _ _ _ _) (valid_boundIn O _ _ _ _ _ _)) (tbV8 6)) (impE h5 (weakHead assumeHead))
    simp only [Form.subst, valid_subst O (z := 710) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 710 by omega, show (1 : Nat) ≠ 710 by omega, show (2 : Nat) ≠ 710 by omega,
      show (3 : Nat) ≠ 710 by omega, show (4 : Nat) ≠ 710 by omega, show (5 : Nat) ≠ 710 by omega] at h6
    exact impE h6 assumeHead
  have hi := inst01234567 (Γ := Δ) hClosed
    (allBoundIn_imp (valid_boundIn O _ _ _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (valid_boundIn O _ _ _ _ _ _)))
    hp hh hG ha hr hs1 hs2 (termBelow_zero 800)
  simp (disch := omega) only [Form.subst, subst_le, vsub_lo O, vsub_hi O, if_neg,
    Term.subst, ↓reduceIte, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 hG, tb_sub_800 ha, tb_sub_800 hr, tb_sub_800 hs1, tb_sub_800 hs2] at hi
  exact impE (impE hi hv) hle


end PAKit.Buchholz
