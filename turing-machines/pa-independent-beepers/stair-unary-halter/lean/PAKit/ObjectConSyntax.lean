import PAKit.ObjectConSyntax2

/-!
# Hilbert Proof-Row Dispatch Bridge (`StairCore.ObjectCon.allRows` → 19 Hilbert Clauses)

Exports inside `PAKit.Buchholz` (zero custom axioms):
1. `HilbertStepDisj i p`: clean 19-way existential disjunction (binders in `[830, 836)`) covering all
   19 `StairCore.ObjectCon.hilbertClauses` with every syntax premise already bridged to `PAKit.Buchholz`
   (`IsTermO`, `IsFormO`, `NotFreeFO`, `SafeSubstO`, `SubstFO`) and every `gP` premise as `j < i ∧ gPRow j ...`.
2. `allRows_gPRow_hilbert_disj`: from `allRows`, `i < S v0`, and `gPRow i p` (for any `TermBelow 800`
   `i, p` with `21 ∉ vars`, zero freshness on `Γ`), derives `HilbertStepDisj i p`.
3. `gPRow_hilbert_cases` and `row_gP_hilbert_cases`: plug-and-play 19-branch eliminators unpacking
   all existential witnesses into fresh low variables `u .. u+5` (`22 ≤ u`, `u + 6 ≤ 800`,
   `CtxFreeBelow u Γ`, `AllFreeBelow u goal`), adding a single conjunction hypothesis to `Γ` per branch.
-/
namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel
open StairCore.ObjectCon (slot row premise clauseAt allRows syntaxClauses hilbertClauses clauses
  railB railC gT gF gST gSF gNT gNF gS gP shift shiftTest CExpr Goal Clause Test
  tv tz ts ta tm eqn ltn imp neg all orN andN iffN bottom nz)
open StairCore.ObjectConPA (capTerm)

set_option autoImplicit false

/-! ## 1. `AllBoundIn21Or` & Existential Packing/Unpacking Utilities (`[830, 836)`) -/

macro "ev0" : term => `((830 : Nat))
macro "ev1" : term => `((831 : Nat))
macro "ev2" : term => `((832 : Nat))
macro "ev3" : term => `((833 : Nat))
macro "ev4" : term => `((834 : Nat))
macro "ev5" : term => `((835 : Nat))

def AllBoundIn21Or (lo hi : Nat) (f : Form) : Prop :=
  ∀ z ∈ boundVars f, z = 21 ∨ (lo ≤ z ∧ z < hi)

theorem ab21_of_ab {lo hi : Nat} {f : Form} (h : AllBoundIn lo hi f) : AllBoundIn21Or lo hi f :=
  fun z hz => Or.inr (h z hz)

theorem ab21_eq (lo hi : Nat) (a b : Term) : AllBoundIn21Or lo hi (.eq a b) := ab21_of_ab (allBoundIn_eq lo hi a b)
theorem ab21_lt (lo hi : Nat) (a b : Term) : AllBoundIn21Or lo hi (.lt a b) := ab21_of_ab (allBoundIn_lt lo hi a b)

theorem ab21_and {lo hi : Nat} {a b : Form} (ha : AllBoundIn21Or lo hi a) (hb : AllBoundIn21Or lo hi b) :
    AllBoundIn21Or lo hi (.and a b) := fun z hz => by
  simp only [Form.and, boundVars, List.mem_append] at hz
  rcases hz with h1 | h2; exact ha z h1; exact hb z h2

theorem ab21_or {lo hi : Nat} {a b : Form} (ha : AllBoundIn21Or lo hi a) (hb : AllBoundIn21Or lo hi b) :
    AllBoundIn21Or lo hi (.or a b) := fun z hz => by
  simp only [Form.or, boundVars, List.mem_append] at hz
  rcases hz with h1 | h2; exact ha z h1; exact hb z h2

theorem ab21_ex {lo hi x : Nat} {f : Form} (hlo : lo ≤ x) (hhi : x < hi) (hf : AllBoundIn21Or lo hi f) :
    AllBoundIn21Or lo hi (.ex x f) := fun z hz => by
  simp only [Form.ex, boundVars, List.mem_cons] at hz
  rcases hz with rfl | h; exact Or.inr ⟨hlo, hhi⟩; exact hf z h

theorem ab21_slot (lo hi j : Nat) (i a : Term) : AllBoundIn21Or lo hi (slot j i a) := fun z hz => by
  simp only [slot, Form.and, Form.bEx, Form.ex, boundVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hz
  exact Or.inl hz

theorem ab21_gPRow (lo hi : Nat) (i p : Term) : AllBoundIn21Or lo hi (gPRow i p) :=
  ab21_and (ab21_slot lo hi 0 i (.num 8)) (ab21_slot lo hi 1 i p)

theorem safe_of_ab21_below {lo hi x : Nat} {f : Form} {t : Term}
    (hf : AllBoundIn21Or lo hi f) (ht : TermBelow lo t) (ht21 : 21 ∉ t.vars) : SafeSubst x t f :=
  safe_of_not_bound fun z hz hm => by
    rcases hf z hz with rfl | ⟨h1, _⟩
    · exact ht21 hm
    · have := ht z hm; omega

theorem safe_of_ab21_above {lo hi x : Nat} {f : Form} {t : Term}
    (hf : AllBoundIn21Or lo hi f) (ht : ∀ z ∈ t.vars, hi ≤ z) (hhi : 22 ≤ hi) : SafeSubst x t f :=
  safe_of_not_bound fun z hz hm => by
    have h2 := ht z hm
    rcases hf z hz with rfl | ⟨_, h1⟩
    · omega
    · omega

private theorem exI_21 {Γ : List Form} (x : Nat) (t : Term) (p : Form)
    (hp : AllBoundIn21Or 800 906 p) (ht : TermBelow 800 t) (ht21 : 21 ∉ t.vars)
    (h : Prov Γ (p.subst x t)) : Prov Γ (.ex x p) :=
  exI x t p (safe_of_ab21_below hp ht ht21) h

private theorem exE1_21_low {Γ : List Form} {N : Nat} (y v : Nat) {p q : Form}
    (hex : Prov Γ (.ex y p)) (hy : 800 ≤ y) (hv : N ≤ v ∧ 22 ≤ v ∧ v < 800)
    (hBp : AllBoundIn21Or 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y p))
    (hbody : CtxFreeBelow (v + 1) (p.subst y (.var v) :: Γ) → Prov (p.subst y (.var v) :: Γ) q) : Prov Γ q := by
  have hyΓ : FreshInCtx y Γ := ctxFreeBelow_fresh hΓ (by omega)
  have hyq : y ∉ q.freeVars := allFreeBelow_not_mem hq (by omega)
  have hvΓ : FreshInCtx v Γ := ctxFreeBelow_fresh hΓ hv.1
  have hvq : v ∉ q.freeVars := allFreeBelow_not_mem hq hv.1
  have hvp : v ∉ p.freeVars := fun hm => by
    have : v ∈ (Form.ex y p).freeVars := by
      simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hm, by omega⟩
    exact Nat.not_lt_of_ge hv.1 (hp v this)
  refine exE y hyΓ hyq hex ?_
  have hExV : Prov (p :: Γ) (.ex v (.eq (.var v) (.var y))) :=
    exI v (.var y) (.eq (.var v) (.var y)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
  refine exE v (freshInCtx_cons hvp hvΓ) hvq hExV ?_
  have hSub : Prov (.eq (.var v) (.var y) :: p :: Γ) (p.subst y (.var v)) :=
    eqSubstCtx y (.var y) (.var v) p
      (safe_self y p) (safe_of_ab21_below hBp (termBelow_var hv.2.2) (by simp [Term.vars]; omega))
      (eqSymm assumeHead) (by rw [form_subst_self]; exact weakHead assumeHead)
  exact cut hSub (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    (hbody (ctxFreeBelow_cons (allFreeBelow_ex_subst hp hv.1) (ctxFreeBelow_mono (by omega) hΓ))))

private theorem termBelow_shift12 {a : CExpr} (h : StairCore.ObjectCon.termOK a = true) :
    TermBelow 20 (shift 12 a) :=
  StairCore.ObjectCon.shiftIn fun k hk => Nat.add_lt_add_left (StairCore.ObjectCon.termOK_exact h k hk) 12

private theorem bEx20_to_23_gP {Γ : List Form} {a : CExpr}
    (hPrem : Prov Γ (premise (gP a))) (hok : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (.bEx 23 (.var 11) (gPRow (.var 23) (shift 12 a))) := by
  have ha := termBelow_shift12 hok
  have hcore : Prov [premise (gP a)] (.bEx 23 (.var 11) (gPRow (.var 23) (shift 12 a))) := by
    refine bExE 20 (.var 11) (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl)) (freshInCtx_nil _))
      (not_mem_freeVars_bEx (Or.inr ⟨by simp [Term.vars], gPRow_not_free (z := 20) (by omega) (by simp [Term.vars]) (termBelow_not_mem ha (by omega))⟩))
      assumeHead ?_
    refine bExI 23 (.var 11) (.var 20) (gPRow (.var 23) (shift 12 a)) (by simp [Term.vars])
      (gPRow_safe (by simp [Term.vars])) assumeHead ?_
    rw [gPRow_subst (z := 23) (by omega) (by omega)]
    simp only [Term.subst, ↓reduceIte, term_subst_of_not_free (shift 12 a) 23 (.var 20) (termBelow_not_mem ha (by omega))]
    exact row_gP_to_gPRow (weakHead assumeHead)
  exact cut hPrem (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hcore)

private theorem bEx20_to_24_gP {Γ : List Form} {a : CExpr}
    (hPrem : Prov Γ (premise (gP a))) (hok : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (.bEx 24 (.var 11) (gPRow (.var 24) (shift 12 a))) := by
  have ha := termBelow_shift12 hok
  have hcore : Prov [premise (gP a)] (.bEx 24 (.var 11) (gPRow (.var 24) (shift 12 a))) := by
    refine bExE 20 (.var 11) (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl)) (freshInCtx_nil _))
      (not_mem_freeVars_bEx (Or.inr ⟨by simp [Term.vars], gPRow_not_free (z := 20) (by omega) (by simp [Term.vars]) (termBelow_not_mem ha (by omega))⟩))
      assumeHead ?_
    refine bExI 24 (.var 11) (.var 20) (gPRow (.var 24) (shift 12 a)) (by simp [Term.vars])
      (gPRow_safe (by simp [Term.vars])) assumeHead ?_
    rw [gPRow_subst (z := 24) (by omega) (by omega)]
    simp only [Term.subst, ↓reduceIte, term_subst_of_not_free (shift 12 a) 24 (.var 20) (termBelow_not_mem ha (by omega))]
    exact row_gP_to_gPRow (weakHead assumeHead)
  exact cut hPrem (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hcore)

/-! ## 2. `HilbertStepDisj`: Clean 19-Way Disjunction of the 19 Hilbert Clauses -/

def hCase1 (i p : Term) : Form :=
  .ex ev0 (.ex ev1 (.ex ev2 (.ex ev3
    (.and (.eq p (.var ev1))
    (.and (.lt (.var ev2) i)
    (.and (gPRow (.var ev2) (impO (.var ev0) (.var ev1)))
    (.and (.lt (.var ev3) i)
    (.and (gPRow (.var ev3) (.var ev0))
    (.and (IsFormO (.var ev0)) (IsFormO (.var ev1)))))))))))

def hCase2 (i p : Term) : Form :=
  .ex ev0 (.ex ev1 (.ex ev2
    (.and (.eq p (allO (.var ev0) (.var ev1)))
    (.and (.lt (.var ev2) i)
    (.and (gPRow (.var ev2) (.var ev1)) (IsFormO (.var ev1)))))))

def hCase3 (p : Term) : Form :=
  .ex ev0 (.ex ev1
    (.and (.eq p (impO (.var ev0) (impO (.var ev1) (.var ev0))))
    (.and (IsFormO (.var ev0)) (IsFormO (.var ev1)))))

def hCase4 (p : Term) : Form :=
  .ex ev0 (.ex ev1 (.ex ev2
    (.and (.eq p (impO (impO (.var ev0) (impO (.var ev1) (.var ev2))) (impO (impO (.var ev0) (.var ev1)) (impO (.var ev0) (.var ev2)))))
    (.and (IsFormO (.var ev0)) (.and (IsFormO (.var ev1)) (IsFormO (.var ev2)))))))

def hCase5 (p : Term) : Form :=
  .ex ev0 (.ex ev1
    (.and (.eq p (impO (impO (negO (.var ev1)) (negO (.var ev0))) (impO (.var ev0) (.var ev1))))
    (.and (IsFormO (.var ev0)) (IsFormO (.var ev1)))))

def hCase6 (p : Term) : Form :=
  .ex ev0 (.ex ev1 (.ex ev2
    (.and (.eq p (impO (allO (.var ev0) (impO (.var ev1) (.var ev2))) (impO (allO (.var ev0) (.var ev1)) (allO (.var ev0) (.var ev2)))))
    (.and (IsFormO (.var ev1)) (IsFormO (.var ev2))))))

def hCase7 (p : Term) : Form :=
  .ex ev0 (.ex ev1
    (.and (.eq p (impO (.var ev1) (allO (.var ev0) (.var ev1))))
    (.and (NotFreeFO (.var ev0) (.var ev1)) (IsFormO (.var ev1)))))

def hCase8 (p : Term) : Form :=
  .ex ev0 (.ex ev1 (.ex ev2 (.ex ev3
    (.and (.eq p (impO (allO (.var ev0) (.var ev2)) (.var ev3)))
    (.and (SafeSubstO (.var ev0) (.var ev1) (.var ev2))
    (.and (SubstFO (.var ev0) (.var ev1) (.var ev2) (.var ev3))
    (.and (IsTermO (.var ev1)) (.and (IsFormO (.var ev2)) (.and (IsFormO (.var ev3)) (.le (.var ev1) capTerm))))))))))

def hCase9 (p : Term) : Form :=
  .ex ev0 (.and (.eq p (eqnO (.var ev0) (.var ev0))) (IsTermO (.var ev0)))

def hCase10 (p : Term) : Form :=
  .ex ev0 (.ex ev1 (.ex ev2 (.ex ev3 (.ex ev4 (.ex ev5
    (.and (.eq p (impO (eqnO (.var ev1) (.var ev2)) (impO (.var ev4) (.var ev5))))
    (.and (SafeSubstO (.var ev0) (.var ev1) (.var ev3))
    (.and (SafeSubstO (.var ev0) (.var ev2) (.var ev3))
    (.and (SubstFO (.var ev0) (.var ev1) (.var ev3) (.var ev4))
    (.and (SubstFO (.var ev0) (.var ev2) (.var ev3) (.var ev5))
    (.and (IsTermO (.var ev1)) (.and (IsTermO (.var ev2))
    (.and (IsFormO (.var ev3)) (.and (IsFormO (.var ev4)) (IsFormO (.var ev5))))))))))))))))

def hCase11 (p : Term) : Form :=
  .ex ev0 (.and (.eq p (negO (eqnO (tsO (.var ev0)) tzO))) (IsTermO (.var ev0)))

def hCase12 (p : Term) : Form :=
  .ex ev0 (.ex ev1
    (.and (.eq p (impO (eqnO (tsO (.var ev0)) (tsO (.var ev1))) (eqnO (.var ev0) (.var ev1))))
    (.and (IsTermO (.var ev0)) (IsTermO (.var ev1)))))

def hCase13 (p : Term) : Form :=
  .ex ev0 (.and (.eq p (eqnO (taO (.var ev0) tzO) (.var ev0))) (IsTermO (.var ev0)))

def hCase14 (p : Term) : Form :=
  .ex ev0 (.ex ev1
    (.and (.eq p (eqnO (taO (.var ev0) (tsO (.var ev1))) (tsO (taO (.var ev0) (.var ev1)))))
    (.and (IsTermO (.var ev0)) (IsTermO (.var ev1)))))

def hCase15 (p : Term) : Form :=
  .ex ev0 (.and (.eq p (eqnO (tmO (.var ev0) tzO) tzO)) (IsTermO (.var ev0)))

def hCase16 (p : Term) : Form :=
  .ex ev0 (.ex ev1
    (.and (.eq p (eqnO (tmO (.var ev0) (tsO (.var ev1))) (taO (tmO (.var ev0) (.var ev1)) (.var ev0))))
    (.and (IsTermO (.var ev0)) (IsTermO (.var ev1)))))

def hCase17 (p : Term) : Form :=
  .ex ev0 (.and (.eq p (negO (ltnO (.var ev0) tzO))) (IsTermO (.var ev0)))

def hCase18 (p : Term) : Form :=
  .ex ev0 (.ex ev1
    (.and (.eq p (iffO (ltnO (.var ev0) (tsO (.var ev1))) (orO (ltnO (.var ev0) (.var ev1)) (eqnO (.var ev0) (.var ev1)))))
    (.and (IsTermO (.var ev0)) (IsTermO (.var ev1)))))

def hCase19 (p : Term) : Form :=
  .ex ev0 (.ex ev1 (.ex ev2 (.ex ev3
    (.and (.eq p (impO (.var ev2) (impO (allO (.var ev0) (impO (.var ev1) (.var ev3))) (allO (.var ev0) (.var ev1)))))
    (.and (SafeSubstO (.var ev0) tzO (.var ev1))
    (.and (SafeSubstO (.var ev0) (tsO (tvO (.var ev0))) (.var ev1))
    (.and (SubstFO (.var ev0) tzO (.var ev1) (.var ev2))
    (.and (SubstFO (.var ev0) (tsO (tvO (.var ev0))) (.var ev1) (.var ev3))
    (.and (IsFormO (.var ev1)) (.and (IsFormO (.var ev2)) (IsFormO (.var ev3))))))))))))

def HilbertStepDisj (i p : Term) : Form :=
  .or (hCase1 i p) (.or (hCase2 i p) (.or (hCase3 p) (.or (hCase4 p) (.or (hCase5 p)
  (.or (hCase6 p) (.or (hCase7 p) (.or (hCase8 p) (.or (hCase9 p) (.or (hCase10 p)
  (.or (hCase11 p) (.or (hCase12 p) (.or (hCase13 p) (.or (hCase14 p) (.or (hCase15 p)
  (.or (hCase16 p) (.or (hCase17 p) (.or (hCase18 p) (hCase19 p))))))))))))))))))

theorem hilbertStepDisj_boundIn (i p : Term) : AllBoundIn21Or 800 906 (HilbertStepDisj i p) := by
  have hbT : ∀ t, AllBoundIn21Or 800 906 (IsTermO t) := fun t => ab21_of_ab (isTermO_boundIn t)
  have hbF : ∀ f, AllBoundIn21Or 800 906 (IsFormO f) := fun f => ab21_of_ab (isFormO_boundIn f)
  have hbNF : ∀ x f, AllBoundIn21Or 800 906 (NotFreeFO x f) := fun x f => ab21_of_ab (notFreeFO_boundIn x f)
  have hbSS : ∀ x w f, AllBoundIn21Or 800 906 (SafeSubstO x w f) := fun x w f => ab21_of_ab (safeSubstO_boundIn x w f)
  have hbSF : ∀ x w a b, AllBoundIn21Or 800 906 (SubstFO x w a b) := fun x w a b => ab21_of_ab (substFO_boundIn x w a b)
  exact ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (hbF _) (hbF _))))))))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (hbF _))))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _))))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _)))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbNF _ _) (hbF _))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (ab21_lt _ _ _ _))))))))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (hbT _))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbT _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))))))))))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (hbT _))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (hbT _))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (hbT _))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (hbT _))) <|
    ab21_or (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))))) <|
    ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))))))))

theorem hilbertStepDisj_subst {z : Nat} (hz11 : 11 ≤ z) (hz21 : z ≠ 21) (hzB : z < 800 ∨ 906 ≤ z) (i p s : Term) :
    (HilbertStepDisj i p).subst z s = HilbertStepDisj (i.subst z s) (p.subst z s) := by
  have hzH : z < 900 ∨ 906 ≤ z := by omega
  simp only [HilbertStepDisj, hCase1, hCase2, hCase3, hCase4, hCase5, hCase6, hCase7, hCase8, hCase9,
    hCase10, hCase11, hCase12, hCase13, hCase14, hCase15, hCase16, hCase17, hCase18, hCase19,
    form_subst_or, form_subst_and,
    form_subst_ex_ne (show ev0 ≠ z by omega), form_subst_ex_ne (show ev1 ≠ z by omega),
    form_subst_ex_ne (show ev2 ≠ z by omega), form_subst_ex_ne (show ev3 ≠ z by omega),
    form_subst_ex_ne (show ev4 ≠ z by omega), form_subst_ex_ne (show ev5 ≠ z by omega),
    gPRow_subst hz11 hz21, Form.subst, subst_le, tagT_subst, Code.pairT_subst,
    term_subst_of_not_free capTerm z s (termBelow_not_mem termBelow_capTerm (by omega)),
    isTermO_subst (x := z) hzH, isFormO_subst (x := z) hzH, notFreeFO_subst (z := z) hzH,
    safeSubstO_subst (z := z) hzH, substFO_subst (z := z) hzH, Term.subst, ↓reduceIte,
    show ev0 ≠ z by omega, show ev1 ≠ z by omega, show ev2 ≠ z by omega,
    show ev3 ≠ z by omega, show ev4 ≠ z by omega, show ev5 ≠ z by omega]

theorem hilbertStepDisj_not_free {z : Nat} {i p : Term} (hz11 : 11 ≤ z) (hi : z ∉ i.vars) (hp : z ∉ p.vars) :
    z ∉ (HilbertStepDisj i p).freeVars := by
  have hEx : ∀ (x : Nat) (f : Form), (z ≠ x → z ∉ f.freeVars) → z ∉ (Form.ex x f).freeVars := fun x f h => by
    by_cases hzx : z = x; exact not_mem_freeVars_ex (Or.inl hzx); exact not_mem_freeVars_ex (Or.inr (h hzx))
  have hAnd := @not_mem_freeVars_and
  have hOr := @not_mem_freeVars_or
  have hEq : ∀ {a b : Term}, z ∉ a.vars → z ∉ b.vars → z ∉ (Form.eq a b).freeVars := fun ha hb hm => by
    simp only [Form.freeVars, List.mem_append] at hm; rcases hm with h | h; exact ha h; exact hb h
  have hLt : ∀ {a b : Term}, z ∉ a.vars → z ∉ b.vars → z ∉ (Form.lt a b).freeVars := fun ha hb hm => by
    simp only [Form.freeVars, List.mem_append] at hm; rcases hm with h | h; exact ha h; exact hb h
  have hT : ∀ {t : Term}, z ∉ t.vars → z ∉ (IsTermO t).freeVars := fun ht hm => ht (hornDerivable_freeVars isTermOBody_valid _ z hm)
  have hF : ∀ {f : Term}, z ∉ f.vars → z ∉ (IsFormO f).freeVars := fun hf hm => hf (hornDerivable_freeVars isFormOBody_valid _ z hm)
  have hNF : ∀ {x f : Term}, z ∉ x.vars → z ∉ f.vars → z ∉ (NotFreeFO x f).freeVars := fun hx hf hm => by
    rcases (pairT_vars _ _ z).mp (hornDerivable_freeVars notFreeFOBody_valid _ z hm) with h | h; exact hx h; exact hf h
  have hSS : ∀ {x w f : Term}, z ∉ x.vars → z ∉ w.vars → z ∉ f.vars → z ∉ (SafeSubstO x w f).freeVars := fun hx hw hf hm => by
    have h := (pairT_vars _ _ z).mp (hornDerivable_freeVars safeSubstOBody_valid _ z hm)
    simp only [pairT_vars] at h; rcases h with (h | h) | h; exact hx h; exact hw h; exact hf h
  have hSF : ∀ {x w a b : Term}, z ∉ x.vars → z ∉ w.vars → z ∉ a.vars → z ∉ b.vars → z ∉ (SubstFO x w a b).freeVars := fun hx hw ha hb hm => by
    rcases (pair4T_vars _ _ _ _ z).mp (hornDerivable_freeVars substFOBody_valid _ z hm) with h | h | h | h
    exact hx h; exact hw h; exact ha h; exact hb h
  have hV : ∀ {v : Nat}, z ≠ v → z ∉ (Term.var v).vars := fun hne => by simp [Term.vars, hne]
  have hTg : ∀ (k : Nat) {t : Term}, z ∉ t.vars → z ∉ (tagT k t).vars := fun k _ h hm => h ((tagT_vars k _ z).mp hm)
  have hPr : ∀ {a b : Term}, z ∉ a.vars → z ∉ b.vars → z ∉ (pairT a b).vars := fun ha hb => not_mem_pairT_vars ha hb
  have hTz : z ∉ tzO.vars := hTg 1 (by simp [Term.vars])
  exact hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hEx _ _ fun h2 => hEx _ _ fun h3 =>
      hAnd (hEq hp (hV h1)) (hAnd (hLt (hV h2) hi) (hAnd (gPRow_not_free hz11 (hV h2) (hTg 2 (hPr (hV h0) (hV h1))))
      (hAnd (hLt (hV h3) hi) (hAnd (gPRow_not_free hz11 (hV h3) (hV h0)) (hAnd (hF (hV h0)) (hF (hV h1)))))))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hEx _ _ fun h2 =>
      hAnd (hEq hp (hTg 4 (hPr (hV h0) (hV h1)))) (hAnd (hLt (hV h2) hi) (hAnd (gPRow_not_free hz11 (hV h2) (hV h1)) (hF (hV h1))))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hAnd (hEq hp (hTg 2 (hPr (hV h0) (hTg 2 (hPr (hV h1) (hV h0)))))) (hAnd (hF (hV h0)) (hF (hV h1)))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hEx _ _ fun h2 =>
      hAnd (hEq hp (hTg 2 (hPr (hTg 2 (hPr (hV h0) (hTg 2 (hPr (hV h1) (hV h2))))) (hTg 2 (hPr (hTg 2 (hPr (hV h0) (hV h1))) (hTg 2 (hPr (hV h0) (hV h2))))))))
      (hAnd (hF (hV h0)) (hAnd (hF (hV h1)) (hF (hV h2))))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 =>
      hAnd (hEq hp (hTg 2 (hPr (hTg 2 (hPr (hTg 3 (hV h1)) (hTg 3 (hV h0)))) (hTg 2 (hPr (hV h0) (hV h1)))))) (hAnd (hF (hV h0)) (hF (hV h1)))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hEx _ _ fun h2 =>
      hAnd (hEq hp (hTg 2 (hPr (hTg 4 (hPr (hV h0) (hTg 2 (hPr (hV h1) (hV h2))))) (hTg 2 (hPr (hTg 4 (hPr (hV h0) (hV h1))) (hTg 4 (hPr (hV h0) (hV h2))))))))
      (hAnd (hF (hV h1)) (hF (hV h2)))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hAnd (hEq hp (hTg 2 (hPr (hV h1) (hTg 4 (hPr (hV h0) (hV h1)))))) (hAnd (hNF (hV h0) (hV h1)) (hF (hV h1)))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hEx _ _ fun h2 => hEx _ _ fun h3 =>
      hAnd (hEq hp (hTg 2 (hPr (hTg 4 (hPr (hV h0) (hV h2))) (hV h3))))
      (hAnd (hSS (hV h0) (hV h1) (hV h2)) (hAnd (hSF (hV h0) (hV h1) (hV h2) (hV h3))
      (hAnd (hT (hV h1)) (hAnd (hF (hV h2)) (hAnd (hF (hV h3)) (hLt (hV h1) (fun hm => termBelow_not_mem termBelow_capTerm (by omega) (by simpa [Term.vars] using hm))))))))) <|
    hOr (hEx _ _ fun h0 => hAnd (hEq hp (hTg 0 (hPr (hV h0) (hV h0)))) (hT (hV h0))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hEx _ _ fun h2 => hEx _ _ fun h3 => hEx _ _ fun h4 => hEx _ _ fun h5 =>
      hAnd (hEq hp (hTg 2 (hPr (hTg 0 (hPr (hV h1) (hV h2))) (hTg 2 (hPr (hV h4) (hV h5))))))
      (hAnd (hSS (hV h0) (hV h1) (hV h3)) (hAnd (hSS (hV h0) (hV h2) (hV h3))
      (hAnd (hSF (hV h0) (hV h1) (hV h3) (hV h4)) (hAnd (hSF (hV h0) (hV h2) (hV h3) (hV h5))
      (hAnd (hT (hV h1)) (hAnd (hT (hV h2)) (hAnd (hF (hV h3)) (hAnd (hF (hV h4)) (hF (hV h5))))))))))) <|
    hOr (hEx _ _ fun h0 => hAnd (hEq hp (hTg 3 (hTg 0 (hPr (hTg 2 (hV h0)) hTz)))) (hT (hV h0))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hAnd (hEq hp (hTg 2 (hPr (hTg 0 (hPr (hTg 2 (hV h0)) (hTg 2 (hV h1)))) (hTg 0 (hPr (hV h0) (hV h1)))))) (hAnd (hT (hV h0)) (hT (hV h1)))) <|
    hOr (hEx _ _ fun h0 => hAnd (hEq hp (hTg 0 (hPr (hTg 3 (hPr (hV h0) hTz)) (hV h0)))) (hT (hV h0))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hAnd (hEq hp (hTg 0 (hPr (hTg 3 (hPr (hV h0) (hTg 2 (hV h1)))) (hTg 2 (hTg 3 (hPr (hV h0) (hV h1))))))) (hAnd (hT (hV h0)) (hT (hV h1)))) <|
    hOr (hEx _ _ fun h0 => hAnd (hEq hp (hTg 0 (hPr (hTg 4 (hPr (hV h0) hTz)) hTz))) (hT (hV h0))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 => hAnd (hEq hp (hTg 0 (hPr (hTg 4 (hPr (hV h0) (hTg 2 (hV h1)))) (hTg 3 (hPr (hTg 4 (hPr (hV h0) (hV h1))) (hV h0)))))) (hAnd (hT (hV h0)) (hT (hV h1)))) <|
    hOr (hEx _ _ fun h0 => hAnd (hEq hp (hTg 3 (hTg 1 (hPr (hV h0) hTz)))) (hT (hV h0))) <|
    hOr (hEx _ _ fun h0 => hEx _ _ fun h1 =>
      let lhs := hTg 1 (hPr (hV h0) (hTg 2 (hV h1)))
      let rhs := hTg 2 (hPr (hTg 3 (hTg 1 (hPr (hV h0) (hV h1)))) (hTg 0 (hPr (hV h0) (hV h1))))
      hAnd (hEq hp (hTg 3 (hTg 2 (hPr (hTg 2 (hPr lhs rhs)) (hTg 3 (hTg 2 (hPr rhs lhs))))))) (hAnd (hT (hV h0)) (hT (hV h1)))) <|
    hEx _ _ fun h0 => hEx _ _ fun h1 => hEx _ _ fun h2 => hEx _ _ fun h3 =>
      hAnd (hEq hp (hTg 2 (hPr (hV h2) (hTg 2 (hPr (hTg 4 (hPr (hV h0) (hTg 2 (hPr (hV h1) (hV h3))))) (hTg 4 (hPr (hV h0) (hV h1))))))))
      (hAnd (hSS (hV h0) hTz (hV h1)) (hAnd (hSS (hV h0) (hTg 2 (hTg 0 (hV h0))) (hV h1))
      (hAnd (hSF (hV h0) hTz (hV h1) (hV h2)) (hAnd (hSF (hV h0) (hTg 2 (hTg 0 (hV h0))) (hV h1) (hV h3))
      (hAnd (hF (hV h1)) (hAnd (hF (hV h2)) (hF (hV h3))))))))

theorem hilbertStepDisj_freeBelow {N : Nat} {i p : Term} (hN : 11 ≤ N) (hi : TermBelow N i) (hp : TermBelow N p) :
    AllFreeBelow N (HilbertStepDisj i p) :=
  fun z hz => Classical.byContradiction fun hlt =>
    hilbertStepDisj_not_free (by omega) (termBelow_not_mem hi (Nat.le_of_not_lt hlt))
      (termBelow_not_mem hp (Nat.le_of_not_lt hlt)) hz

/-! ## 3. Canonical Derivation `allRows_gPRow_hilbert_disj` -/

private abbrev hBaseCtx : List Form := [gPRow (.var 11) (.var 22), .lt (.var 11) (.succ (.var 0)), allRows]

private theorem unpack_hclause {c : Clause}
    (hbody : Prov (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)) :: hBaseCtx)
               (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))) →
             Prov (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)) :: hBaseCtx)
               (gPRow (.var 11) (.var 22)) →
             Prov (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)) :: hBaseCtx)
               (.lt (.var 11) (.succ (.var 0))) →
             Prov (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)) :: hBaseCtx)
               allRows →
             Prov (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)) :: hBaseCtx)
               (HilbertStepDisj (.var 11) (.var 22))) :
    Prov (clauseAt c :: hBaseCtx) (HilbertStepDisj (.var 11) (.var 22)) :=
  exE_range8
    (fun j hj => freshInCtx_cons (by
        have h : 12 + j ∉ (clauseAt c).freeVars := by
          -- clauseAt binds 12..19 directly
          exact fun hm => by
            have := List.mem_range.mpr hj
            exact absurd hm (by
              -- direct induction on List.range 8
              have hex : ∀ (ls : List Nat) (f : Form) (k : Nat), k ∈ ls → 12 + k ∉ (ls.foldr (fun r acc => Form.ex (12 + r) acc) f).freeVars := by
                intro ls; induction ls with
                | nil => intro _ _ h; cases h
                | cons a as ih =>
                  intro f k hk; rcases List.mem_cons.mp hk with rfl | hmem
                  · exact not_mem_freeVars_ex_self _ _
                  · exact not_mem_freeVars_ex (Or.inr (ih f k hmem))
              exact hex (List.range 8) _ j this)
        exact h)
      (freshInCtx_cons (gPRow_not_free (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
      (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)))))
    (fun j hj => hilbertStepDisj_not_free (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    assumeHead
    (weakSub (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
      (hbody assumeHead (weakHead assumeHead) (weakHead (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))))

private theorem syntaxClauses_tag_ne_8 : ∀ c ∈ syntaxClauses, c.head.tag ≠ 8 := by decide

private theorem hilbert_disj_of_syntax_clause (c : Clause) (hc : c ∈ syntaxClauses) :
    Prov (clauseAt c :: hBaseCtx) (HilbertStepDisj (.var 11) (.var 22)) := by
  have hne : c.head.tag ≠ 8 := syntaxClauses_tag_ne_8 c hc
  refine unpack_hclause fun hH hGP _ _ => ?_
  have hRow : Prov _ (row (.var 11) c.head) := conjList_proj List.mem_cons_self hH
  have hSlot0 : Prov _ (slot 0 (.var 11) (.num c.head.tag)) := conjList_proj List.mem_cons_self hRow
  exact slot0_ne_contra (by simp [Term.vars]) hne hSlot0 (andEL hGP)

private theorem prem_gT {Γ : List Form} {a : CExpr}
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gT a))) (hok : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (IsTermO (shift 12 a)) := by
  have ha := termBelow_shift12 hok
  exact allRows_premise_gT (termBelow_mono (by omega) ha) (termBelow_not_mem ha (by omega)) (termBelow_not_mem ha (by omega)) hAll hLt hPrem

private theorem prem_gF {Γ : List Form} {a : CExpr}
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gF a))) (hok : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (IsFormO (shift 12 a)) := by
  have ha := termBelow_shift12 hok
  exact allRows_premise_gF (termBelow_mono (by omega) ha) (termBelow_not_mem ha (by omega)) (termBelow_not_mem ha (by omega)) hAll hLt hPrem

private theorem prem_gNF_full {Γ : List Form} {x a : CExpr}
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gNF x a)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide)
    (hak : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (.and (NotFreeFO (shift 12 x) (shift 12 a)) (IsFormO (shift 12 a))) := by
  have hx := termBelow_shift12 hxk; have ha := termBelow_shift12 hak
  exact allRows_premise_gNF_full (termBelow_mono (by omega) hx) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hx (by omega))
    (termBelow_mono (by omega) ha) (termBelow_not_mem ha (by omega)) (termBelow_not_mem ha (by omega)) hAll hLt hPrem

private theorem prem_gS_full {Γ : List Form} {x w a : CExpr}
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gS x w a)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide)
    (hwk : StairCore.ObjectCon.termOK w = true := by decide)
    (hak : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Γ (.and (SafeSubstO (shift 12 x) (shift 12 w) (shift 12 a)) (.and (IsTermO (shift 12 w)) (IsFormO (shift 12 a)))) := by
  have hx := termBelow_shift12 hxk; have hw := termBelow_shift12 hwk; have ha := termBelow_shift12 hak
  exact allRows_premise_gS_full (termBelow_mono (by omega) hx) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hx (by omega))
    (termBelow_mono (by omega) hw) (termBelow_not_mem hw (by omega)) (termBelow_not_mem hw (by omega))
    (termBelow_mono (by omega) ha) (termBelow_not_mem ha (by omega)) (termBelow_not_mem ha (by omega)) hAll hLt hPrem

private theorem prem_gSF_full {Γ : List Form} {x w a b : CExpr}
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gSF x w a b)))
    (hxk : StairCore.ObjectCon.termOK x = true := by decide)
    (hwk : StairCore.ObjectCon.termOK w = true := by decide)
    (hak : StairCore.ObjectCon.termOK a = true := by decide)
    (hbk : StairCore.ObjectCon.termOK b = true := by decide) :
    Prov Γ (.and (SubstFO (shift 12 x) (shift 12 w) (shift 12 a) (shift 12 b))
      (.and (IsTermO (shift 12 w)) (.and (IsFormO (shift 12 a)) (IsFormO (shift 12 b))))) := by
  have hx := termBelow_shift12 hxk; have hw := termBelow_shift12 hwk
  have ha := termBelow_shift12 hak; have hb := termBelow_shift12 hbk
  exact allRows_premise_gSF_full (termBelow_mono (by omega) hx) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hx (by omega))
    (termBelow_mono (by omega) hw) (termBelow_not_mem hw (by omega)) (termBelow_not_mem hw (by omega))
    (termBelow_mono (by omega) ha) (termBelow_not_mem ha (by omega)) (termBelow_not_mem ha (by omega))
    (termBelow_mono (by omega) hb) (termBelow_not_mem hb (by omega)) (termBelow_not_mem hb (by omega)) hAll hLt hPrem

private theorem prem_gS_w_le_capTerm {Γ : List Form} {x w a : CExpr}
    (hPrem : Prov Γ (premise (gS x w a)))
    (hwk : StairCore.ObjectCon.termOK w = true := by decide) :
    Prov Γ (.le (shift 12 w) capTerm) := by
  have hw := termBelow_shift12 hwk
  have hcore : Prov [premise (gS x w a)] (.le (shift 12 w) capTerm) := by
    refine bExE 20 (.var 11) (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl)) (freshInCtx_nil _))
      (by simp only [Form.le, Form.freeVars, Term.vars, List.mem_append]; intro h; rcases h with h | h
          · exact termBelow_not_mem hw (by omega) h
          · exact termBelow_not_mem termBelow_capTerm (by omega) h)
      assumeHead ?_
    exact slot_le_capTerm (j := 2) (by omega) (termBelow_not_mem hw (by omega)) (andEL (andER (andER (weakHead assumeHead))))
  exact cut hPrem (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) hcore)

private theorem eq22_of_row {Δ : List Form} {a : CExpr}
    (hGP : Prov Δ (gPRow (.var 11) (.var 22))) (hRow : Prov Δ (row (.var 11) (gP a)))
    (hok : StairCore.ObjectCon.termOK a = true := by decide) :
    Prov Δ (.eq (.var 22) (shift 12 a)) :=
  slot_unique (j := 1) (by omega) (by simp [Term.vars]) (by simp [Term.vars])
    (termBelow_not_mem (termBelow_shift12 hok) (by omega)) (andER hGP) (andEL (andER hRow))

private theorem hilbert_disj_of_hilbert_clause (c : Clause) (hc : c ∈ hilbertClauses) :
    Prov (clauseAt c :: hBaseCtx) (HilbertStepDisj (.var 11) (.var 22)) := by
  have hbT : ∀ t, AllBoundIn21Or 800 906 (IsTermO t) := fun t => ab21_of_ab (isTermO_boundIn t)
  have hbF : ∀ f, AllBoundIn21Or 800 906 (IsFormO f) := fun f => ab21_of_ab (isFormO_boundIn f)
  have hbNF : ∀ x f, AllBoundIn21Or 800 906 (NotFreeFO x f) := fun x f => ab21_of_ab (notFreeFO_boundIn x f)
  have hbSS : ∀ x w f, AllBoundIn21Or 800 906 (SafeSubstO x w f) := fun x w f => ab21_of_ab (safeSubstO_boundIn x w f)
  have hbSF : ∀ x w a b, AllBoundIn21Or 800 906 (SubstFO x w a b) := fun x w a b => ab21_of_ab (substFO_boundIn x w a b)
  simp only [hilbertClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. MP: gP q from gP (imp p q), gP p
    refine unpack_hclause fun hH hGP hLt hAll => ?_
    have h1 := bEx20_to_23_gP (andEL (andER hH))
    have h2 := bEx20_to_24_gP (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    have hcore : Prov [.eq (.var 22) (.var 18), .bEx 23 (.var 11) (gPRow (.var 23) (impO (.var 17) (.var 18))),
        .bEx 24 (.var 11) (gPRow (.var 24) (.var 17)), .lt (.var 11) (.succ (.var 0)), allRows] (hCase1 (.var 11) (.var 22)) := by
      refine bExE 23 (.var 11)
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl))
        (freshInCtx_cons (not_mem_freeVars_bEx (Or.inr ⟨by simp [Term.vars], gPRow_not_free (z := 23) (by omega) (by simp [Term.vars]) (by simp [Term.vars])⟩))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))))))
        (fun h => hilbertStepDisj_not_free (z := 23) (i := .var 11) (p := .var 22) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [HilbertStepDisj, Form.or, Form.freeVars, h]))
        (weakHead assumeHead) ?_
      refine bExE 24 (.var 11)
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (gPRow_not_free (z := 24) (by omega) (by simp [Term.vars]) (by simp [tagT_vars, pairT_vars, Term.vars]))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (not_mem_freeVars_bEx (Or.inr ⟨by simp [Term.vars], gPRow_not_free (z := 24) (by omega) (by simp [Term.vars]) (by simp [tagT_vars, pairT_vars, Term.vars])⟩))
        (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))))))))
        (fun h => hilbertStepDisj_not_free (z := 24) (i := .var 11) (p := .var 22) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [HilbertStepDisj, Form.or, Form.freeVars, h]))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_
      refine exI_21 ev0 (.var 17) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
        (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (hbF _) (hbF _)))))))))) (tbV8 17) (by simp [Term.vars]) ?_
      simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_ex_ne (show ev2 ≠ ev0 by omega), form_subst_ex_ne (show ev3 ≠ ev0 by omega),
        form_subst_and, gPRow_subst (z := ev0) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (22 : Nat) ≠ ev0 by omega, show (11 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega]
      refine exI_21 ev1 (.var 18) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
        (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (hbF _) (hbF _))))))))) (tbV8 18) (by simp [Term.vars]) ?_
      simp only [form_subst_ex_ne (show ev2 ≠ ev1 by omega), form_subst_ex_ne (show ev3 ≠ ev1 by omega),
        form_subst_and, gPRow_subst (z := ev1) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (22 : Nat) ≠ ev1 by omega, show (11 : Nat) ≠ ev1 by omega, show (17 : Nat) ≠ ev1 by omega, show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega]
      refine exI_21 ev2 (.var 23) _ (ab21_ex (by omega) (by omega)
        (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (hbF _) (hbF _)))))))) (tbV8 23) (by simp [Term.vars]) ?_
      simp only [form_subst_ex_ne (show ev3 ≠ ev2 by omega),
        form_subst_and, gPRow_subst (z := ev2) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (22 : Nat) ≠ ev2 by omega, show (11 : Nat) ≠ ev2 by omega, show (17 : Nat) ≠ ev2 by omega, show (18 : Nat) ≠ ev2 by omega, show ev3 ≠ ev2 by omega]
      refine exI_21 ev3 (.var 24) _
        (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (ab21_and (hbF _) (hbF _))))))) (tbV8 24) (by simp [Term.vars]) ?_
      simp only [form_subst_and, gPRow_subst (z := ev3) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (22 : Nat) ≠ ev3 by omega, show (11 : Nat) ≠ ev3 by omega, show (17 : Nat) ≠ ev3 by omega, show (18 : Nat) ≠ ev3 by omega, show (23 : Nat) ≠ ev3 by omega]
      exact andI (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (andI (weakHead (weakHead assumeHead)) (andI (weakHead (weakHead (weakHead assumeHead)))
        (andI assumeHead (andI (weakHead assumeHead)
          (isFormO_imp_inv (tbV8 17) (tbV8 18)
            (allRows_gPRow_isFormO (tbV8 23) (by simp [Term.vars]) (termBelow_impO (tbV8 17) (tbV8 18)) (by simp [tagT_vars, pairT_vars, Term.vars])
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (ltTransCtx (b := .var 11) (weakHead (weakHead assumeHead))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (weakHead (weakHead (weakHead assumeHead)))))))))
    exact orIL (cut hAll (cut (weakHead hLt) (cut (weakHead (weakHead h2)) (cut (weakHead (weakHead (weakHead h1))) (cut (weakHead (weakHead (weakHead (weakHead hEq))))
      (weakSub (by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hcore))))))
  · -- 2. Gen: gP (all x p) from gP p
    refine unpack_hclause fun hH hGP hLt hAll => ?_
    have h1 := bEx20_to_23_gP (andER hH)
    have hEq := eq22_of_row hGP (andEL hH)
    have hcore : Prov [.eq (.var 22) (allO (.var 14) (.var 17)), .bEx 23 (.var 11) (gPRow (.var 23) (.var 17)),
        .lt (.var 11) (.succ (.var 0)), allRows] (hCase2 (.var 11) (.var 22)) := by
      refine bExE 23 (.var 11)
        (freshInCtx_cons (by simp [Form.freeVars, tagT_vars, pairT_vars, Term.vars])
        (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl))
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)))))
        (fun h => hilbertStepDisj_not_free (z := 23) (i := .var 11) (p := .var 22) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [HilbertStepDisj, Form.or, Form.freeVars, h]))
        (weakHead assumeHead) ?_
      refine exI_21 ev0 (.var 14) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
        (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (hbF _)))))) (tbV8 14) (by simp [Term.vars]) ?_
      simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_ex_ne (show ev2 ≠ ev0 by omega),
        form_subst_and, gPRow_subst (z := ev0) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (22 : Nat) ≠ ev0 by omega, show (11 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega]
      refine exI_21 ev1 (.var 17) _ (ab21_ex (by omega) (by omega)
        (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (hbF _))))) (tbV8 17) (by simp [Term.vars]) ?_
      simp only [form_subst_ex_ne (show ev2 ≠ ev1 by omega),
        form_subst_and, gPRow_subst (z := ev1) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (22 : Nat) ≠ ev1 by omega, show (11 : Nat) ≠ ev1 by omega, show (14 : Nat) ≠ ev1 by omega, show ev2 ≠ ev1 by omega]
      refine exI_21 ev2 (.var 23) _
        (ab21_and (ab21_eq _ _ _ _) (ab21_and (ab21_lt _ _ _ _) (ab21_and (ab21_gPRow _ _ _ _) (hbF _)))) (tbV8 23) (by simp [Term.vars]) ?_
      simp only [form_subst_and, gPRow_subst (z := ev2) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (22 : Nat) ≠ ev2 by omega, show (11 : Nat) ≠ ev2 by omega, show (14 : Nat) ≠ ev2 by omega, show (17 : Nat) ≠ ev2 by omega]
      exact andI (weakHead (weakHead assumeHead)) (andI assumeHead (andI (weakHead assumeHead)
        (allRows_gPRow_isFormO (tbV8 23) (by simp [Term.vars]) (tbV8 17) (by simp [Term.vars])
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (ltTransCtx (b := .var 11) assumeHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (weakHead assumeHead))))
    exact orIR (orIL (cut hAll (cut (weakHead hLt) (cut (weakHead (weakHead h1)) (cut (weakHead (weakHead (weakHead hEq)))
      (weakSub (by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hcore))))))
  · -- 3. K: imp p (imp q p)
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIL ?_))
    have hp := prem_gF hAll hLt (andEL (andER hH))
    have hq := prem_gF hAll hLt (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 17) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _)))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 18) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _))) (tbV8 18) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (17 : Nat) ≠ ev1 by omega]
    exact andI hEq (andI hp hq)
  · -- 4. S
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIL ?_)))
    have hp := prem_gF hAll hLt (andEL (andER hH))
    have hq := prem_gF hAll hLt (andEL (andER (andER hH)))
    have hr := prem_gF hAll hLt (andER (andER (andER hH)))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 17) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_ex_ne (show ev2 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 18) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _))))) (tbV8 18) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev2 ≠ ev1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (17 : Nat) ≠ ev1 by omega, show ev2 ≠ ev1 by omega]
    refine exI_21 ev2 (.var 19) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))) (tbV8 19) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev2 by omega, show (17 : Nat) ≠ ev2 by omega, show (18 : Nat) ≠ ev2 by omega]
    exact andI hEq (andI hp (andI hq hr))
  · -- 5. Contra
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIL ?_))))
    have hp := prem_gF hAll hLt (andEL (andER hH))
    have hq := prem_gF hAll hLt (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 17) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _)))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 18) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _))) (tbV8 18) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (17 : Nat) ≠ ev1 by omega]
    exact andI hEq (andI hp hq)
  · -- 6. AllDist
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIL ?_)))))
    have hp := prem_gF hAll hLt (andEL (andER hH))
    have hq := prem_gF hAll hLt (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 14) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _))))) (tbV8 14) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_ex_ne (show ev2 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 17) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _)))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev2 ≠ ev1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (14 : Nat) ≠ ev1 by omega, show ev2 ≠ ev1 by omega]
    refine exI_21 ev2 (.var 18) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbF _) (hbF _))) (tbV8 18) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := ev2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev2 by omega, show (14 : Nat) ≠ ev2 by omega, show (17 : Nat) ≠ ev2 by omega]
    exact andI hEq (andI hp hq)
  · -- 7. AllVac
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))
    have hnf := prem_gNF_full hAll hLt (andER hH)
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 14) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbNF _ _) (hbF _)))) (tbV8 14) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      notFreeFO_subst (z := ev0) (Or.inl (by omega)), isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 17) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbNF _ _) (hbF _))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      notFreeFO_subst (z := ev1) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (14 : Nat) ≠ ev1 by omega]
    exact andI hEq hnf
  · -- 8. UI
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))
    have hss := prem_gS_full hAll hLt (andEL (andER hH))
    have hsf := prem_gSF_full hAll hLt (andER (andER hH))
    have hwle := prem_gS_w_le_capTerm (andEL (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    have hcapS : ∀ e s, 11 ≤ e → capTerm.subst e s = capTerm := fun e s he => term_subst_of_not_free capTerm e s (termBelow_not_mem termBelow_capTerm he)
    refine exI_21 ev0 (.var 14) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (ab21_lt _ _ _ _)))))))))) (tbV8 14) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_ex_ne (show ev2 ≠ ev0 by omega), form_subst_ex_ne (show ev3 ≠ ev0 by omega),
      form_subst_and, subst_le, Form.subst, tagT_subst, Code.pairT_subst, hcapS ev0 _ (by omega), safeSubstO_subst (z := ev0) (Or.inl (by omega)), substFO_subst (z := ev0) (Or.inl (by omega)),
      isTermO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 13) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (ab21_lt _ _ _ _))))))))) (tbV8 13) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev2 ≠ ev1 by omega), form_subst_ex_ne (show ev3 ≠ ev1 by omega),
      form_subst_and, subst_le, Form.subst, tagT_subst, Code.pairT_subst, hcapS ev1 _ (by omega), safeSubstO_subst (z := ev1) (Or.inl (by omega)), substFO_subst (z := ev1) (Or.inl (by omega)),
      isTermO_subst (x := ev1) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (14 : Nat) ≠ ev1 by omega, show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega]
    refine exI_21 ev2 (.var 17) _ (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (ab21_lt _ _ _ _)))))))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev3 ≠ ev2 by omega),
      form_subst_and, subst_le, Form.subst, tagT_subst, Code.pairT_subst, hcapS ev2 _ (by omega), safeSubstO_subst (z := ev2) (Or.inl (by omega)), substFO_subst (z := ev2) (Or.inl (by omega)),
      isTermO_subst (x := ev2) (Or.inl (by omega)), isFormO_subst (x := ev2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev2 by omega, show (14 : Nat) ≠ ev2 by omega, show (13 : Nat) ≠ ev2 by omega, show ev3 ≠ ev2 by omega]
    refine exI_21 ev3 (.var 18) _
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (ab21_lt _ _ _ _))))))) (tbV8 18) (by simp [Term.vars]) ?_
    simp only [form_subst_and, subst_le, Form.subst, tagT_subst, Code.pairT_subst, hcapS ev3 _ (by omega), safeSubstO_subst (z := ev3) (Or.inl (by omega)), substFO_subst (z := ev3) (Or.inl (by omega)),
      isTermO_subst (x := ev3) (Or.inl (by omega)), isFormO_subst (x := ev3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev3 by omega, show (14 : Nat) ≠ ev3 by omega, show (13 : Nat) ≠ ev3 by omega, show (17 : Nat) ≠ ev3 by omega]
    exact andI hEq (andI (andEL hss) (andI (andEL hsf) (andI (andEL (andER hsf)) (andI (andEL (andER (andER hsf))) (andI (andER (andER (andER hsf))) hwle)))))
  · -- 9. EqRefl
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))))
    have hv := prem_gT hAll hLt (andER hH)
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_and (ab21_eq _ _ _ _) (hbT _)) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (22 : Nat) ≠ ev0 by omega]
    exact andI hEq hv
  · -- 10. EqSubst
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))))
    have hss1 := prem_gS_full hAll hLt (andEL (andER hH))
    have hss2 := prem_gS_full hAll hLt (andEL (andER (andER hH)))
    have hsf1 := prem_gSF_full hAll hLt (andEL (andER (andER (andER hH))))
    have hsf2 := prem_gSF_full hAll hLt (andER (andER (andER (andER hH))))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 14) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbT _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _))))))))))))))) (tbV8 14) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_ex_ne (show ev2 ≠ ev0 by omega), form_subst_ex_ne (show ev3 ≠ ev0 by omega),
      form_subst_ex_ne (show ev4 ≠ ev0 by omega), form_subst_ex_ne (show ev5 ≠ ev0 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev0) (Or.inl (by omega)), substFO_subst (z := ev0) (Or.inl (by omega)),
      isTermO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega, show ev4 ≠ ev0 by omega, show ev5 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 12) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbT _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))))))))))) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev2 ≠ ev1 by omega), form_subst_ex_ne (show ev3 ≠ ev1 by omega),
      form_subst_ex_ne (show ev4 ≠ ev1 by omega), form_subst_ex_ne (show ev5 ≠ ev1 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev1) (Or.inl (by omega)), substFO_subst (z := ev1) (Or.inl (by omega)),
      isTermO_subst (x := ev1) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (14 : Nat) ≠ ev1 by omega, show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega, show ev4 ≠ ev1 by omega, show ev5 ≠ ev1 by omega]
    refine exI_21 ev2 (.var 13) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbT _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _))))))))))))) (tbV8 13) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev3 ≠ ev2 by omega), form_subst_ex_ne (show ev4 ≠ ev2 by omega), form_subst_ex_ne (show ev5 ≠ ev2 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev2) (Or.inl (by omega)), substFO_subst (z := ev2) (Or.inl (by omega)),
      isTermO_subst (x := ev2) (Or.inl (by omega)), isFormO_subst (x := ev2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev2 by omega, show (14 : Nat) ≠ ev2 by omega, show (12 : Nat) ≠ ev2 by omega, show ev3 ≠ ev2 by omega, show ev4 ≠ ev2 by omega, show ev5 ≠ ev2 by omega]
    refine exI_21 ev3 (.var 17) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbT _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))))))))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev4 ≠ ev3 by omega), form_subst_ex_ne (show ev5 ≠ ev3 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev3) (Or.inl (by omega)), substFO_subst (z := ev3) (Or.inl (by omega)),
      isTermO_subst (x := ev3) (Or.inl (by omega)), isFormO_subst (x := ev3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev3 by omega, show (14 : Nat) ≠ ev3 by omega, show (12 : Nat) ≠ ev3 by omega, show (13 : Nat) ≠ ev3 by omega, show ev4 ≠ ev3 by omega, show ev5 ≠ ev3 by omega]
    refine exI_21 ev4 (.var 18) _ (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbT _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _))))))))))) (tbV8 18) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev5 ≠ ev4 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev4) (Or.inl (by omega)), substFO_subst (z := ev4) (Or.inl (by omega)),
      isTermO_subst (x := ev4) (Or.inl (by omega)), isFormO_subst (x := ev4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev4 by omega, show (14 : Nat) ≠ ev4 by omega, show (12 : Nat) ≠ ev4 by omega, show (13 : Nat) ≠ ev4 by omega, show (17 : Nat) ≠ ev4 by omega, show ev5 ≠ ev4 by omega]
    refine exI_21 ev5 (.var 19) _
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbT _) (ab21_and (hbT _) (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))))))) (tbV8 19) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev5) (Or.inl (by omega)), substFO_subst (z := ev5) (Or.inl (by omega)),
      isTermO_subst (x := ev5) (Or.inl (by omega)), isFormO_subst (x := ev5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev5 by omega, show (14 : Nat) ≠ ev5 by omega, show (12 : Nat) ≠ ev5 by omega, show (13 : Nat) ≠ ev5 by omega, show (17 : Nat) ≠ ev5 by omega, show (18 : Nat) ≠ ev5 by omega]
    exact andI hEq (andI (andEL hss1) (andI (andEL hss2) (andI (andEL hsf1) (andI (andEL hsf2)
      (andI (andEL (andER hsf1)) (andI (andEL (andER hsf2)) (andI (andEL (andER (andER hsf1)))
        (andI (andER (andER (andER hsf1))) (andER (andER (andER hsf2)))))))))))
  · -- 11. SuccNeZero
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))))))
    have hv := prem_gT hAll hLt (andER hH)
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_and (ab21_eq _ _ _ _) (hbT _)) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (22 : Nat) ≠ ev0 by omega]
    exact andI hEq hv
  · -- 12. SuccInj
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))))))
    have hv := prem_gT hAll hLt (andEL (andER hH))
    have hw := prem_gT hAll hLt (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _)))) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 13) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))) (tbV8 13) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (12 : Nat) ≠ ev1 by omega]
    exact andI hEq (andI hv hw)
  · -- 13. AddZero
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))))))))
    have hv := prem_gT hAll hLt (andER hH)
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_and (ab21_eq _ _ _ _) (hbT _)) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (22 : Nat) ≠ ev0 by omega]
    exact andI hEq hv
  · -- 14. AddSucc
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))))))))
    have hv := prem_gT hAll hLt (andEL (andER hH))
    have hw := prem_gT hAll hLt (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _)))) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 13) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))) (tbV8 13) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (12 : Nat) ≠ ev1 by omega]
    exact andI hEq (andI hv hw)
  · -- 15. MulZero
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))))))))))
    have hv := prem_gT hAll hLt (andER hH)
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_and (ab21_eq _ _ _ _) (hbT _)) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (22 : Nat) ≠ ev0 by omega]
    exact andI hEq hv
  · -- 16. MulSucc
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))))))))))
    have hv := prem_gT hAll hLt (andEL (andER hH))
    have hw := prem_gT hAll hLt (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _)))) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 13) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))) (tbV8 13) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (12 : Nat) ≠ ev1 by omega]
    exact andI hEq (andI hv hw)
  · -- 17. LtZero
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_))))))))))))))))
    have hv := prem_gT hAll hLt (andER hH)
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_and (ab21_eq _ _ _ _) (hbT _)) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (22 : Nat) ≠ ev0 by omega]
    exact andI hEq hv
  · -- 18. LtSucc
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL ?_)))))))))))))))))
    have hv := prem_gT hAll hLt (andEL (andER hH))
    have hw := prem_gT hAll hLt (andER (andER hH))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 12) _ (ab21_ex (by omega) (by omega) (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _)))) (tbV8 12) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 13) _ (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbT _) (hbT _))) (tbV8 13) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (12 : Nat) ≠ ev1 by omega]
    exact andI hEq (andI hv hw)
  · -- 19. Ind
    refine unpack_hclause fun hH hGP hLt hAll => orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR ?_)))))))))))))))))
    have hss1 := prem_gS_full hAll hLt (andEL (andER hH))
    have hss2 := prem_gS_full hAll hLt (andEL (andER (andER hH)))
    have hsf1 := prem_gSF_full hAll hLt (andEL (andER (andER (andER hH))))
    have hsf2 := prem_gSF_full hAll hLt (andER (andER (andER (andER hH))))
    have hEq := eq22_of_row hGP (andEL hH)
    refine exI_21 ev0 (.var 14) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbF _) (ab21_and (hbF _) (hbF _))))))))))) (tbV8 14) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev1 ≠ ev0 by omega), form_subst_ex_ne (show ev2 ≠ ev0 by omega), form_subst_ex_ne (show ev3 ≠ ev0 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev0) (Or.inl (by omega)), substFO_subst (z := ev0) (Or.inl (by omega)),
      isFormO_subst (x := ev0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev0 by omega, show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega]
    refine exI_21 ev1 (.var 17) _ (ab21_ex (by omega) (by omega) (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))))))) (tbV8 17) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev2 ≠ ev1 by omega), form_subst_ex_ne (show ev3 ≠ ev1 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev1) (Or.inl (by omega)), substFO_subst (z := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev1 by omega, show (14 : Nat) ≠ ev1 by omega, show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega]
    refine exI_21 ev2 (.var 18) _ (ab21_ex (by omega) (by omega)
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbF _) (ab21_and (hbF _) (hbF _))))))))) (tbV8 18) (by simp [Term.vars]) ?_
    simp only [form_subst_ex_ne (show ev3 ≠ ev2 by omega),
      form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev2) (Or.inl (by omega)), substFO_subst (z := ev2) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev2 by omega, show (14 : Nat) ≠ ev2 by omega, show (17 : Nat) ≠ ev2 by omega, show ev3 ≠ ev2 by omega]
    refine exI_21 ev3 (.var 19) _
      (ab21_and (ab21_eq _ _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSS _ _ _) (ab21_and (hbSF _ _ _ _) (ab21_and (hbSF _ _ _ _)
        (ab21_and (hbF _) (ab21_and (hbF _) (hbF _)))))))) (tbV8 19) (by simp [Term.vars]) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, safeSubstO_subst (z := ev3) (Or.inl (by omega)), substFO_subst (z := ev3) (Or.inl (by omega)),
      isFormO_subst (x := ev3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (22 : Nat) ≠ ev3 by omega, show (14 : Nat) ≠ ev3 by omega, show (17 : Nat) ≠ ev3 by omega, show (18 : Nat) ≠ ev3 by omega]
    exact andI hEq (andI (andEL hss1) (andI (andEL hss2) (andI (andEL hsf1) (andI (andEL hsf2)
      (andI (andEL (andER (andER hsf1))) (andI (andER (andER (andER hsf1))) (andER (andER (andER hsf2)))))))))

private theorem allRows_gPRow_hilbert_disj_closed :
    Prov [allRows] (.all 906 (.all 907 (.imp (.lt (.var 906) (.succ (.var 0)))
      (.imp (gPRow (.var 906) (.var 907)) (HilbertStepDisj (.var 906) (.var 907)))))) := by
  have hbase : Prov hBaseCtx (HilbertStepDisj (.var 11) (.var 22)) := by
    have hDisj : Prov hBaseCtx (disjList (clauses.map clauseAt)) :=
      bAllE_self 11 (.succ (.var 0)) (disjList (clauses.map clauseAt)) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    refine disjList_elim hDisj (fun f hf => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hc with hs | hh
    · exact hilbert_disj_of_syntax_clause c hs
    · exact hilbert_disj_of_hilbert_clause c hh
  have h11 : Prov [allRows] (.all 11 (.all 22 (.imp (.lt (.var 11) (.succ (.var 0)))
      (.imp (gPRow (.var 11) (.var 22)) (HilbertStepDisj (.var 11) (.var 22)))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 22 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) (impI (impI hbase)))
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_)
  have e1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨gPRow_safe (by simp [Term.vars]),
      safe_of_ab21_above (hilbertStepDisj_boundIn _ _) (fun _ hz => by simp [Term.vars] at hz; omega) (by omega)⟩⟩⟩)
  simp only [Form.subst, gPRow_subst (z := 11) (by omega) (by omega),
    hilbertStepDisj_subst (z := 11) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (22 : Nat) ≠ 11 by omega] at e1
  have e2 := allE' e1 (.var 907)
    ⟨trivial, ⟨gPRow_safe (by simp [Term.vars]),
      safe_of_ab21_above (hilbertStepDisj_boundIn _ _) (fun _ hz => by simp [Term.vars] at hz; omega) (by omega)⟩⟩
  simp only [Form.subst, gPRow_subst (z := 22) (by omega) (by omega),
    hilbertStepDisj_subst (z := 22) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 22 by omega, show (906 : Nat) ≠ 22 by omega] at e2
  exact e2

/-- From `allRows`, `i < S v0`, and `gPRow i p` (any `TermBelow 800`, `21 ∉ vars`, zero freshness on `Γ`),
    derive the 19-way Hilbert step disjunction `HilbertStepDisj i p`. -/
theorem allRows_gPRow_hilbert_disj {Γ : List Form} {i p : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars) (hp : TermBelow 800 p) (hp21 : 21 ∉ p.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0)))) (hGP : Prov Γ (gPRow i p)) :
    Prov Γ (HilbertStepDisj i p) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_gPRow_hilbert_disj_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega),
    ⟨trivial, ⟨gPRow_safe hi21, safe_of_ab21_below (hilbertStepDisj_boundIn _ _) hi hi21⟩⟩⟩)
  simp only [Form.subst, gPRow_subst (z := 906) (by omega) (by omega),
    hilbertStepDisj_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 p
    ⟨trivial, ⟨gPRow_safe hp21, safe_of_ab21_below (hilbertStepDisj_boundIn _ _) hp hp21⟩⟩
  simp only [Form.subst, gPRow_subst (z := 907) (by omega) (by omega),
    hilbertStepDisj_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, term_subst_of_not_free i 907 p (termBelow_not_mem hi (by omega))] at q2
  exact impE (impE q2 hLt) hGP

/-! ## 4. Plug-and-Play 19-Branch Eliminators (`gPRow_hilbert_cases`, `row_gP_hilbert_cases`) -/

private theorem exE2_21_low {Γ : List Form} {N : Nat} (y1 y2 v1 v2 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 p))) (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hyne : y1 ≠ y2)
    (hv : N ≤ v1 ∧ 22 ≤ v1 ∧ v1 < v2 ∧ v2 < 800)
    (hBp : AllBoundIn21Or 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 p)))
    (hbody : Prov ((p.subst y1 (.var v1)).subst y2 (.var v2) :: Γ) q) : Prov Γ q :=
  exE1_21_low y1 v1 hex hy1 ⟨hv.1, hv.2.1, by omega⟩ (ab21_ex hy2.1 hy2.2 hBp) hΓ hq hp fun hCtx1 => by
    rw [form_subst_ex_ne (Ne.symm hyne)] at hCtx1 ⊢
    refine exE1_21_low y2 v2 assumeHead hy2.1 ⟨by omega, by omega, hv.2.2.2⟩
      (by intro z hz; rw [boundVars_subst] at hz; exact hBp z hz) hCtx1 (allFreeBelow_mono (by omega) hq)
      (by have := hCtx1 _ List.mem_cons_self; exact this) fun _ =>
        weakSub (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody

private theorem exE3_21_low {Γ : List Form} {N : Nat} (y1 y2 y3 v1 v2 v3 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 p))))
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hylt : y1 < y2 ∧ y2 < y3)
    (hv : N ≤ v1 ∧ 22 ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hBp : AllBoundIn21Or 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 p))))
    (hbody : Prov (((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3) :: Γ) q) : Prov Γ q :=
  exE1_21_low y1 v1 hex hy1 ⟨hv.1, hv.2.1, by omega⟩ (ab21_ex hy2.1 hy2.2 (ab21_ex hy3.1 hy3.2 hBp)) hΓ hq hp fun hCtx1 => by
    rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)] at hCtx1 ⊢
    refine exE2_21_low y2 y3 v2 v3 assumeHead hy2.1 hy3 (by omega) ⟨by omega, by omega, hv.2.2.2.1, hv.2.2.2.2⟩
      (by intro z hz; rw [boundVars_subst] at hz; exact hBp z hz) hCtx1 (allFreeBelow_mono (by omega) hq)
      (hCtx1 _ List.mem_cons_self)
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

private theorem exE4_21_low {Γ : List Form} {N : Nat} (y1 y2 y3 y4 v1 v2 v3 v4 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 (.ex y4 p)))))
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906) (hy4 : 800 ≤ y4 ∧ y4 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4)
    (hv : N ≤ v1 ∧ 22 ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 800)
    (hBp : AllBoundIn21Or 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 p)))))
    (hbody : Prov ((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4) :: Γ) q) : Prov Γ q :=
  exE1_21_low y1 v1 hex hy1 ⟨hv.1, hv.2.1, by omega⟩
    (ab21_ex hy2.1 hy2.2 (ab21_ex hy3.1 hy3.2 (ab21_ex hy4.1 hy4.2 hBp))) hΓ hq hp fun hCtx1 => by
    rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)] at hCtx1 ⊢
    refine exE3_21_low y2 y3 y4 v2 v3 v4 assumeHead hy2.1 hy3 hy4 ⟨by omega, by omega⟩
      ⟨by omega, by omega, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
      (by intro z hz; rw [boundVars_subst] at hz; exact hBp z hz) hCtx1 (allFreeBelow_mono (by omega) hq)
      (hCtx1 _ List.mem_cons_self)
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

private theorem exE6_21_low {Γ : List Form} {N : Nat} (y1 y2 y3 y4 y5 y6 v1 v2 v3 v4 v5 v6 : Nat) {p q : Form}
    (hex : Prov Γ (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p)))))))
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906)
    (hy4 : 800 ≤ y4 ∧ y4 < 906) (hy5 : 800 ≤ y5 ∧ y5 < 906) (hy6 : 800 ≤ y6 ∧ y6 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4 ∧ y4 < y5 ∧ y5 < y6)
    (hv : N ≤ v1 ∧ 22 ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < v5 ∧ v5 < v6 ∧ v6 < 800)
    (hBp : AllBoundIn21Or 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p)))))))
    (hbody : Prov ((((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5)).subst y6 (.var v6) :: Γ) q) :
    Prov Γ q :=
  exE2_21_low y1 y2 v1 v2 hex hy1 hy2 (by omega) ⟨hv.1, hv.2.1, hv.2.2.1, by omega⟩
    (ab21_ex hy3.1 hy3.2 (ab21_ex hy4.1 hy4.2 (ab21_ex hy5.1 hy5.2 (ab21_ex hy6.1 hy6.2 hBp)))) hΓ hq hp (by
      rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega),
          form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
      have hp1 : AllFreeBelow (v1 + 1) ((Form.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p))))).subst y1 (.var v1)) :=
        allFreeBelow_ex_subst hp hv.1
      rw [form_subst_ex_ne (by omega)] at hp1
      have hp2 : AllFreeBelow (v2 + 1) (((Form.ex y3 (.ex y4 (.ex y5 (.ex y6 p)))).subst y1 (.var v1)).subst y2 (.var v2)) :=
        allFreeBelow_ex_subst hp1 (by omega)
      rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega),
          form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)] at hp2
      refine exE4_21_low y3 y4 y5 y6 v3 v4 v5 v6 assumeHead hy3.1 hy4 hy5 hy6 ⟨by omega, by omega, by omega⟩
        ⟨by omega, by omega, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩
        (by intro z hz; rw [boundVars_subst, boundVars_subst] at hz; exact hBp z hz)
        (ctxFreeBelow_cons hp2 (ctxFreeBelow_mono (by omega) hΓ)) (allFreeBelow_mono (by omega) hq) hp2
        (weakSub (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody))

private theorem afb_or_left {N : Nat} {a b : Form} (h : AllFreeBelow N (.or a b)) : AllFreeBelow N a :=
  fun z hz => h z (by simp [Form.or, Form.freeVars, hz])

private theorem afb_or_right {N : Nat} {a b : Form} (h : AllFreeBelow N (.or a b)) : AllFreeBelow N b :=
  fun z hz => h z (by simp [Form.or, Form.freeVars, hz])

private theorem ab21_or_left {lo hi : Nat} {a b : Form} (h : AllBoundIn21Or lo hi (.or a b)) : AllBoundIn21Or lo hi a :=
  fun z hz => h z (by simp [Form.or, boundVars, hz])

private theorem ab21_or_right {lo hi : Nat} {a b : Form} (h : AllBoundIn21Or lo hi (.or a b)) : AllBoundIn21Or lo hi b :=
  fun z hz => h z (by simp [Form.or, boundVars, hz])

private theorem ab21_ex_inv {lo hi x : Nat} {f : Form} (h : AllBoundIn21Or lo hi (.ex x f)) : AllBoundIn21Or lo hi f :=
  fun z hz => h z (by simp [Form.ex, boundVars, hz])

private theorem orE_19 {Γ : List Form}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 q : Form}
    (h : Prov Γ (.or a1 (.or a2 (.or a3 (.or a4 (.or a5 (.or a6 (.or a7 (.or a8 (.or a9
      (.or a10 (.or a11 (.or a12 (.or a13 (.or a14 (.or a15 (.or a16 (.or a17 (.or a18 a19)))))))))))))))))))
    (h1 : Prov (a1 :: Γ) q) (h2 : Prov (a2 :: Γ) q) (h3 : Prov (a3 :: Γ) q) (h4 : Prov (a4 :: Γ) q)
    (h5 : Prov (a5 :: Γ) q) (h6 : Prov (a6 :: Γ) q) (h7 : Prov (a7 :: Γ) q) (h8 : Prov (a8 :: Γ) q)
    (h9 : Prov (a9 :: Γ) q) (h10 : Prov (a10 :: Γ) q) (h11 : Prov (a11 :: Γ) q) (h12 : Prov (a12 :: Γ) q)
    (h13 : Prov (a13 :: Γ) q) (h14 : Prov (a14 :: Γ) q) (h15 : Prov (a15 :: Γ) q) (h16 : Prov (a16 :: Γ) q)
    (h17 : Prov (a17 :: Γ) q) (h18 : Prov (a18 :: Γ) q) (h19 : Prov (a19 :: Γ) q) : Prov Γ q := by
  have step : ∀ {x y : Form}, Prov (x :: Γ) q → Prov (y :: Γ) q → Prov (.or x y :: Γ) q :=
    fun hx hy => orE assumeHead
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hx)
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hy)
  exact cut h (step h1 (step h2 (step h3 (step h4 (step h5 (step h6 (step h7 (step h8 (step h9
    (step h10 (step h11 (step h12 (step h13 (step h14 (step h15 (step h16 (step h17 (step h18 h19))))))))))))))))))

private theorem weakDrop2 {Γ : List Form} {a b q : Form} (h : Prov (a :: Γ) q) : Prov (a :: b :: Γ) q :=
  weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) h

/-- Clean 19-branch Hilbert proof-row eliminator. Given `allRows`, `i < S v0`, and `gPRow i p`
    in a context `Γ` with `CtxFreeBelow u Γ` and goal `goal` with `AllFreeBelow u goal` (`22 ≤ u`,
    `u + 6 ≤ 800`), unpacks all existential witnesses into fresh low variables `u .. u+5` with
    all syntax premises already bridged to `PAKit.Buchholz` (`IsTermO`, `IsFormO`, `NotFreeFO`,
    `SafeSubstO`, `SubstFO`) and all `gP` premises as `j < i ∧ gPRow j ...`. -/
theorem gPRow_hilbert_cases {Γ : List Form} {u : Nat} {i p : Term} {goal : Form}
    (hu22 : 22 ≤ u) (hu800 : u + 6 ≤ 800)
    (hΓ : CtxFreeBelow u Γ) (hgoal : AllFreeBelow u goal)
    (hi : TermBelow u i) (hi21 : 21 ∉ i.vars) (hp : TermBelow u p) (hp21 : 21 ∉ p.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0)))) (hGP : Prov Γ (gPRow i p))
    (hMP : Prov ((.and (.eq p (.var (u + 1)))
        (.and (.lt (.var (u + 2)) i) (.and (gPRow (.var (u + 2)) (impO (.var u) (.var (u + 1))))
        (.and (.lt (.var (u + 3)) i) (.and (gPRow (.var (u + 3)) (.var u))
        (.and (IsFormO (.var u)) (IsFormO (.var (u + 1))))))))) :: Γ) goal)
    (hGen : Prov ((.and (.eq p (allO (.var u) (.var (u + 1))))
        (.and (.lt (.var (u + 2)) i) (.and (gPRow (.var (u + 2)) (.var (u + 1))) (IsFormO (.var (u + 1)))))) :: Γ) goal)
    (hK : Prov ((.and (.eq p (impO (.var u) (impO (.var (u + 1)) (.var u))))
        (.and (IsFormO (.var u)) (IsFormO (.var (u + 1))))) :: Γ) goal)
    (hS : Prov ((.and (.eq p (impO (impO (.var u) (impO (.var (u + 1)) (.var (u + 2)))) (impO (impO (.var u) (.var (u + 1))) (impO (.var u) (.var (u + 2))))))
        (.and (IsFormO (.var u)) (.and (IsFormO (.var (u + 1))) (IsFormO (.var (u + 2)))))) :: Γ) goal)
    (hContra : Prov ((.and (.eq p (impO (impO (negO (.var (u + 1))) (negO (.var u))) (impO (.var u) (.var (u + 1)))))
        (.and (IsFormO (.var u)) (IsFormO (.var (u + 1))))) :: Γ) goal)
    (hAllDist : Prov ((.and (.eq p (impO (allO (.var u) (impO (.var (u + 1)) (.var (u + 2)))) (impO (allO (.var u) (.var (u + 1))) (allO (.var u) (.var (u + 2))))))
        (.and (IsFormO (.var (u + 1))) (IsFormO (.var (u + 2))))) :: Γ) goal)
    (hAllVac : Prov ((.and (.eq p (impO (.var (u + 1)) (allO (.var u) (.var (u + 1)))))
        (.and (NotFreeFO (.var u) (.var (u + 1))) (IsFormO (.var (u + 1))))) :: Γ) goal)
    (hUI : Prov ((.and (.eq p (impO (allO (.var u) (.var (u + 2))) (.var (u + 3))))
        (.and (SafeSubstO (.var u) (.var (u + 1)) (.var (u + 2)))
        (.and (SubstFO (.var u) (.var (u + 1)) (.var (u + 2)) (.var (u + 3)))
        (.and (IsTermO (.var (u + 1))) (.and (IsFormO (.var (u + 2))) (.and (IsFormO (.var (u + 3))) (.le (.var (u + 1)) capTerm))))))) :: Γ) goal)
    (hEqRefl : Prov ((.and (.eq p (eqnO (.var u) (.var u))) (IsTermO (.var u))) :: Γ) goal)
    (hEqSubst : Prov ((.and (.eq p (impO (eqnO (.var (u + 1)) (.var (u + 2))) (impO (.var (u + 4)) (.var (u + 5)))))
        (.and (SafeSubstO (.var u) (.var (u + 1)) (.var (u + 3)))
        (.and (SafeSubstO (.var u) (.var (u + 2)) (.var (u + 3)))
        (.and (SubstFO (.var u) (.var (u + 1)) (.var (u + 3)) (.var (u + 4)))
        (.and (SubstFO (.var u) (.var (u + 2)) (.var (u + 3)) (.var (u + 5)))
        (.and (IsTermO (.var (u + 1))) (.and (IsTermO (.var (u + 2)))
        (.and (IsFormO (.var (u + 3))) (.and (IsFormO (.var (u + 4))) (IsFormO (.var (u + 5)))))))))))) :: Γ) goal)
    (hSuccNeZero : Prov ((.and (.eq p (negO (eqnO (tsO (.var u)) tzO))) (IsTermO (.var u))) :: Γ) goal)
    (hSuccInj : Prov ((.and (.eq p (impO (eqnO (tsO (.var u)) (tsO (.var (u + 1)))) (eqnO (.var u) (.var (u + 1)))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hAddZero : Prov ((.and (.eq p (eqnO (taO (.var u) tzO) (.var u))) (IsTermO (.var u))) :: Γ) goal)
    (hAddSucc : Prov ((.and (.eq p (eqnO (taO (.var u) (tsO (.var (u + 1)))) (tsO (taO (.var u) (.var (u + 1))))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hMulZero : Prov ((.and (.eq p (eqnO (tmO (.var u) tzO) tzO)) (IsTermO (.var u))) :: Γ) goal)
    (hMulSucc : Prov ((.and (.eq p (eqnO (tmO (.var u) (tsO (.var (u + 1)))) (taO (tmO (.var u) (.var (u + 1))) (.var u))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hLtZero : Prov ((.and (.eq p (negO (ltnO (.var u) tzO))) (IsTermO (.var u))) :: Γ) goal)
    (hLtSucc : Prov ((.and (.eq p (iffO (ltnO (.var u) (tsO (.var (u + 1)))) (orO (ltnO (.var u) (.var (u + 1))) (eqnO (.var u) (.var (u + 1))))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hInd : Prov ((.and (.eq p (impO (.var (u + 2)) (impO (allO (.var u) (impO (.var (u + 1)) (.var (u + 3)))) (allO (.var u) (.var (u + 1))))))
        (.and (SafeSubstO (.var u) tzO (.var (u + 1)))
        (.and (SafeSubstO (.var u) (tsO (tvO (.var u))) (.var (u + 1)))
        (.and (SubstFO (.var u) tzO (.var (u + 1)) (.var (u + 2)))
        (.and (SubstFO (.var u) (tsO (tvO (.var u))) (.var (u + 1)) (.var (u + 3)))
        (.and (IsFormO (.var (u + 1))) (.and (IsFormO (.var (u + 2))) (IsFormO (.var (u + 3)))))))))) :: Γ) goal) :
    Prov Γ goal := by
  have hDisj : Prov Γ (HilbertStepDisj i p) :=
    allRows_gPRow_hilbert_disj (termBelow_mono (by omega) hi) hi21 (termBelow_mono (by omega) hp) hp21 hAll hLt hGP
  have hFB : AllFreeBelow u (HilbertStepDisj i p) := hilbertStepDisj_freeBelow (by omega) hi hp
  have hBD : AllBoundIn21Or 800 906 (HilbertStepDisj i p) := hilbertStepDisj_boundIn i p
  have hiS : ∀ (e : Nat) (s : Term), 800 ≤ e → i.subst e s = i :=
    fun e s he => term_subst_of_not_free i e s (termBelow_not_mem hi (by omega))
  have hpS : ∀ (e : Nat) (s : Term), 800 ≤ e → p.subst e s = p :=
    fun e s he => term_subst_of_not_free p e s (termBelow_not_mem hp (by omega))
  have hfb1 := afb_or_left hFB; have hr1 := afb_or_right hFB
  have hfb2 := afb_or_left hr1; have hr2 := afb_or_right hr1
  have hfb3 := afb_or_left hr2; have hr3 := afb_or_right hr2
  have hfb4 := afb_or_left hr3; have hr4 := afb_or_right hr3
  have hfb5 := afb_or_left hr4; have hr5 := afb_or_right hr4
  have hfb6 := afb_or_left hr5; have hr6 := afb_or_right hr5
  have hfb7 := afb_or_left hr6; have hr7 := afb_or_right hr6
  have hfb8 := afb_or_left hr7; have hr8 := afb_or_right hr7
  have hfb9 := afb_or_left hr8; have hr9 := afb_or_right hr8
  have hfb10 := afb_or_left hr9; have hr10 := afb_or_right hr9
  have hfb11 := afb_or_left hr10; have hr11 := afb_or_right hr10
  have hfb12 := afb_or_left hr11; have hr12 := afb_or_right hr11
  have hfb13 := afb_or_left hr12; have hr13 := afb_or_right hr12
  have hfb14 := afb_or_left hr13; have hr14 := afb_or_right hr13
  have hfb15 := afb_or_left hr14; have hr15 := afb_or_right hr14
  have hfb16 := afb_or_left hr15; have hr16 := afb_or_right hr15
  have hfb17 := afb_or_left hr16; have hr17 := afb_or_right hr16
  have hfb18 := afb_or_left hr17; have hfb19 := afb_or_right hr17
  have hbd1 := ab21_or_left hBD; have hbr1 := ab21_or_right hBD
  have hbd2 := ab21_or_left hbr1; have hbr2 := ab21_or_right hbr1
  have hbd3 := ab21_or_left hbr2; have hbr3 := ab21_or_right hbr2
  have hbd4 := ab21_or_left hbr3; have hbr4 := ab21_or_right hbr3
  have hbd5 := ab21_or_left hbr4; have hbr5 := ab21_or_right hbr4
  have hbd6 := ab21_or_left hbr5; have hbr6 := ab21_or_right hbr5
  have hbd7 := ab21_or_left hbr6; have hbr7 := ab21_or_right hbr6
  have hbd8 := ab21_or_left hbr7; have hbr8 := ab21_or_right hbr7
  have hbd9 := ab21_or_left hbr8; have hbr9 := ab21_or_right hbr8
  have hbd10 := ab21_or_left hbr9; have hbr10 := ab21_or_right hbr9
  have hbd11 := ab21_or_left hbr10; have hbr11 := ab21_or_right hbr10
  have hbd12 := ab21_or_left hbr11; have hbr12 := ab21_or_right hbr11
  have hbd13 := ab21_or_left hbr12; have hbr13 := ab21_or_right hbr12
  have hbd14 := ab21_or_left hbr13; have hbr14 := ab21_or_right hbr13
  have hbd15 := ab21_or_left hbr14; have hbr15 := ab21_or_right hbr14
  have hbd16 := ab21_or_left hbr15; have hbr16 := ab21_or_right hbr15
  have hbd17 := ab21_or_left hbr16; have hbr17 := ab21_or_right hbr16
  have hbd18 := ab21_or_left hbr17; have hbd19 := ab21_or_right hbr17
  refine orE_19 hDisj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- 1. MP (4 witnesses)
    refine exE4_21_low ev0 ev1 ev2 ev3 u (u + 1) (u + 2) (u + 3) assumeHead
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨Nat.le_refl _, hu22, by omega, by omega, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv hbd1)))) (ctxFreeBelow_cons hfb1 hΓ) hgoal hfb1 ?_
    simp only [form_subst_and, gPRow_subst (z := ev0) (by omega) (by omega), gPRow_subst (z := ev1) (by omega) (by omega),
      gPRow_subst (z := ev2) (by omega) (by omega), gPRow_subst (z := ev3) (by omega) (by omega),
      Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)), isFormO_subst (x := ev3) (Or.inl (by omega)),
      hiS ev0 _ (by omega), hiS ev1 _ (by omega), hiS ev2 _ (by omega), hiS ev3 _ (by omega),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), hpS ev2 _ (by omega), hpS ev3 _ (by omega),
      Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega,
      show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega, show ev3 ≠ ev2 by omega,
      show u ≠ ev1 by omega, show u ≠ ev2 by omega, show u ≠ ev3 by omega,
      show u + 1 ≠ ev2 by omega, show u + 1 ≠ ev3 by omega, show u + 2 ≠ ev3 by omega]
    exact weakDrop2 hMP
  · -- 2. Gen (3 witnesses)
    refine exE3_21_low ev0 ev1 ev2 u (u + 1) (u + 2) assumeHead
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨Nat.le_refl _, hu22, by omega, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv hbd2))) (ctxFreeBelow_cons hfb2 hΓ) hgoal hfb2 ?_
    simp only [form_subst_and, gPRow_subst (z := ev0) (by omega) (by omega), gPRow_subst (z := ev1) (by omega) (by omega),
      gPRow_subst (z := ev2) (by omega) (by omega), Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)),
      hiS ev0 _ (by omega), hiS ev1 _ (by omega), hiS ev2 _ (by omega),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), hpS ev2 _ (by omega),
      Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev2 ≠ ev1 by omega,
      show u ≠ ev1 by omega, show u ≠ ev2 by omega, show u + 1 ≠ ev2 by omega]
    exact weakDrop2 hGen
  · -- 3. K (2 witnesses)
    refine exE2_21_low ev0 ev1 u (u + 1) assumeHead
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨Nat.le_refl _, hu22, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv hbd3)) (ctxFreeBelow_cons hfb3 hΓ) hgoal hfb3 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show u ≠ ev1 by omega]
    exact weakDrop2 hK
  · -- 4. S (3 witnesses)
    refine exE3_21_low ev0 ev1 ev2 u (u + 1) (u + 2) assumeHead
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨Nat.le_refl _, hu22, by omega, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv hbd4))) (ctxFreeBelow_cons hfb4 hΓ) hgoal hfb4 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), hpS ev2 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev2 ≠ ev1 by omega,
      show u ≠ ev1 by omega, show u ≠ ev2 by omega, show u + 1 ≠ ev2 by omega]
    exact weakDrop2 hS
  · -- 5. Contra (2 witnesses)
    refine exE2_21_low ev0 ev1 u (u + 1) assumeHead
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨Nat.le_refl _, hu22, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv hbd5)) (ctxFreeBelow_cons hfb5 hΓ) hgoal hfb5 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show u ≠ ev1 by omega]
    exact weakDrop2 hContra
  · -- 6. AllDist (3 witnesses)
    refine exE3_21_low ev0 ev1 ev2 u (u + 1) (u + 2) assumeHead
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨Nat.le_refl _, hu22, by omega, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv hbd6))) (ctxFreeBelow_cons hfb6 hΓ) hgoal hfb6 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), hpS ev2 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev2 ≠ ev1 by omega,
      show u ≠ ev1 by omega, show u ≠ ev2 by omega, show u + 1 ≠ ev2 by omega]
    exact weakDrop2 hAllDist
  · -- 7. AllVac (2 witnesses)
    refine exE2_21_low ev0 ev1 u (u + 1) assumeHead
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨Nat.le_refl _, hu22, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv hbd7)) (ctxFreeBelow_cons hfb7 hΓ) hgoal hfb7 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      notFreeFO_subst (z := ev0) (Or.inl (by omega)), notFreeFO_subst (z := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show u ≠ ev1 by omega]
    exact weakDrop2 hAllVac
  · -- 8. UI (4 witnesses)
    refine exE4_21_low ev0 ev1 ev2 ev3 u (u + 1) (u + 2) (u + 3) assumeHead
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨Nat.le_refl _, hu22, by omega, by omega, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv hbd8)))) (ctxFreeBelow_cons hfb8 hΓ) hgoal hfb8 ?_
    have hcapS : ∀ e s, 11 ≤ e → capTerm.subst e s = capTerm := fun e s he => term_subst_of_not_free capTerm e s (termBelow_not_mem termBelow_capTerm he)
    simp only [form_subst_and, subst_le, Form.subst, tagT_subst, Code.pairT_subst,
      hcapS ev0 _ (by omega), hcapS ev1 _ (by omega), hcapS ev2 _ (by omega), hcapS ev3 _ (by omega),
      safeSubstO_subst (z := ev0) (Or.inl (by omega)), safeSubstO_subst (z := ev1) (Or.inl (by omega)),
      safeSubstO_subst (z := ev2) (Or.inl (by omega)), safeSubstO_subst (z := ev3) (Or.inl (by omega)),
      substFO_subst (z := ev0) (Or.inl (by omega)), substFO_subst (z := ev1) (Or.inl (by omega)),
      substFO_subst (z := ev2) (Or.inl (by omega)), substFO_subst (z := ev3) (Or.inl (by omega)),
      isTermO_subst (x := ev0) (Or.inl (by omega)), isTermO_subst (x := ev1) (Or.inl (by omega)),
      isTermO_subst (x := ev2) (Or.inl (by omega)), isTermO_subst (x := ev3) (Or.inl (by omega)),
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)), isFormO_subst (x := ev3) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), hpS ev2 _ (by omega), hpS ev3 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega,
      show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega, show ev3 ≠ ev2 by omega,
      show u ≠ ev1 by omega, show u ≠ ev2 by omega, show u ≠ ev3 by omega,
      show u + 1 ≠ ev2 by omega, show u + 1 ≠ ev3 by omega, show u + 2 ≠ ev3 by omega]
    exact weakDrop2 hUI
  · -- 9. EqRefl (1 witness)
    refine exE1_21_low ev0 u assumeHead (by omega) ⟨Nat.le_refl _, hu22, by omega⟩
      (ab21_ex_inv hbd9) (ctxFreeBelow_cons hfb9 hΓ) hgoal hfb9 fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), hpS ev0 _ (by omega), Term.subst, ↓reduceIte]
    exact weakDrop2 hEqRefl
  · -- 10. EqSubst (6 witnesses)
    refine exE6_21_low ev0 ev1 ev2 ev3 ev4 ev5 u (u + 1) (u + 2) (u + 3) (u + 4) (u + 5) assumeHead
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨Nat.le_refl _, hu22, by omega, by omega, by omega, by omega, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv hbd10))))))
      (ctxFreeBelow_cons hfb10 hΓ) hgoal hfb10 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := ev0) (Or.inl (by omega)), safeSubstO_subst (z := ev1) (Or.inl (by omega)),
      safeSubstO_subst (z := ev2) (Or.inl (by omega)), safeSubstO_subst (z := ev3) (Or.inl (by omega)),
      safeSubstO_subst (z := ev4) (Or.inl (by omega)), safeSubstO_subst (z := ev5) (Or.inl (by omega)),
      substFO_subst (z := ev0) (Or.inl (by omega)), substFO_subst (z := ev1) (Or.inl (by omega)),
      substFO_subst (z := ev2) (Or.inl (by omega)), substFO_subst (z := ev3) (Or.inl (by omega)),
      substFO_subst (z := ev4) (Or.inl (by omega)), substFO_subst (z := ev5) (Or.inl (by omega)),
      isTermO_subst (x := ev0) (Or.inl (by omega)), isTermO_subst (x := ev1) (Or.inl (by omega)),
      isTermO_subst (x := ev2) (Or.inl (by omega)), isTermO_subst (x := ev3) (Or.inl (by omega)),
      isTermO_subst (x := ev4) (Or.inl (by omega)), isTermO_subst (x := ev5) (Or.inl (by omega)),
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)), isFormO_subst (x := ev3) (Or.inl (by omega)),
      isFormO_subst (x := ev4) (Or.inl (by omega)), isFormO_subst (x := ev5) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), hpS ev2 _ (by omega),
      hpS ev3 _ (by omega), hpS ev4 _ (by omega), hpS ev5 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega, show ev4 ≠ ev0 by omega, show ev5 ≠ ev0 by omega,
      show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega, show ev4 ≠ ev1 by omega, show ev5 ≠ ev1 by omega,
      show ev3 ≠ ev2 by omega, show ev4 ≠ ev2 by omega, show ev5 ≠ ev2 by omega,
      show ev4 ≠ ev3 by omega, show ev5 ≠ ev3 by omega, show ev5 ≠ ev4 by omega,
      show u ≠ ev1 by omega, show u ≠ ev2 by omega, show u ≠ ev3 by omega, show u ≠ ev4 by omega, show u ≠ ev5 by omega,
      show u + 1 ≠ ev2 by omega, show u + 1 ≠ ev3 by omega, show u + 1 ≠ ev4 by omega, show u + 1 ≠ ev5 by omega,
      show u + 2 ≠ ev3 by omega, show u + 2 ≠ ev4 by omega, show u + 2 ≠ ev5 by omega,
      show u + 3 ≠ ev4 by omega, show u + 3 ≠ ev5 by omega, show u + 4 ≠ ev5 by omega]
    exact weakDrop2 hEqSubst
  · -- 11. SuccNeZero (1 witness)
    refine exE1_21_low ev0 u assumeHead (by omega) ⟨Nat.le_refl _, hu22, by omega⟩
      (ab21_ex_inv hbd11) (ctxFreeBelow_cons hfb11 hΓ) hgoal hfb11 fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), hpS ev0 _ (by omega), Term.subst, ↓reduceIte]
    exact weakDrop2 hSuccNeZero
  · -- 12. SuccInj (2 witnesses)
    refine exE2_21_low ev0 ev1 u (u + 1) assumeHead
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨Nat.le_refl _, hu22, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv hbd12)) (ctxFreeBelow_cons hfb12 hΓ) hgoal hfb12 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), isTermO_subst (x := ev1) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show u ≠ ev1 by omega]
    exact weakDrop2 hSuccInj
  · -- 13. AddZero (1 witness)
    refine exE1_21_low ev0 u assumeHead (by omega) ⟨Nat.le_refl _, hu22, by omega⟩
      (ab21_ex_inv hbd13) (ctxFreeBelow_cons hfb13 hΓ) hgoal hfb13 fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), hpS ev0 _ (by omega), Term.subst, ↓reduceIte]
    exact weakDrop2 hAddZero
  · -- 14. AddSucc (2 witnesses)
    refine exE2_21_low ev0 ev1 u (u + 1) assumeHead
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨Nat.le_refl _, hu22, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv hbd14)) (ctxFreeBelow_cons hfb14 hΓ) hgoal hfb14 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), isTermO_subst (x := ev1) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show u ≠ ev1 by omega]
    exact weakDrop2 hAddSucc
  · -- 15. MulZero (1 witness)
    refine exE1_21_low ev0 u assumeHead (by omega) ⟨Nat.le_refl _, hu22, by omega⟩
      (ab21_ex_inv hbd15) (ctxFreeBelow_cons hfb15 hΓ) hgoal hfb15 fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), hpS ev0 _ (by omega), Term.subst, ↓reduceIte]
    exact weakDrop2 hMulZero
  · -- 16. MulSucc (2 witnesses)
    refine exE2_21_low ev0 ev1 u (u + 1) assumeHead
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨Nat.le_refl _, hu22, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv hbd16)) (ctxFreeBelow_cons hfb16 hΓ) hgoal hfb16 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), isTermO_subst (x := ev1) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show u ≠ ev1 by omega]
    exact weakDrop2 hMulSucc
  · -- 17. LtZero (1 witness)
    refine exE1_21_low ev0 u assumeHead (by omega) ⟨Nat.le_refl _, hu22, by omega⟩
      (ab21_ex_inv hbd17) (ctxFreeBelow_cons hfb17 hΓ) hgoal hfb17 fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), hpS ev0 _ (by omega), Term.subst, ↓reduceIte]
    exact weakDrop2 hLtZero
  · -- 18. LtSucc (2 witnesses)
    refine exE2_21_low ev0 ev1 u (u + 1) assumeHead
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨Nat.le_refl _, hu22, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv hbd18)) (ctxFreeBelow_cons hfb18 hΓ) hgoal hfb18 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isTermO_subst (x := ev0) (Or.inl (by omega)), isTermO_subst (x := ev1) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show u ≠ ev1 by omega]
    exact weakDrop2 hLtSucc
  · -- 19. Ind (4 witnesses)
    refine exE4_21_low ev0 ev1 ev2 ev3 u (u + 1) (u + 2) (u + 3) assumeHead
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨Nat.le_refl _, hu22, by omega, by omega, by omega, by omega⟩
      (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv (ab21_ex_inv hbd19)))) (ctxFreeBelow_cons hfb19 hΓ) hgoal hfb19 ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := ev0) (Or.inl (by omega)), safeSubstO_subst (z := ev1) (Or.inl (by omega)),
      safeSubstO_subst (z := ev2) (Or.inl (by omega)), safeSubstO_subst (z := ev3) (Or.inl (by omega)),
      substFO_subst (z := ev0) (Or.inl (by omega)), substFO_subst (z := ev1) (Or.inl (by omega)),
      substFO_subst (z := ev2) (Or.inl (by omega)), substFO_subst (z := ev3) (Or.inl (by omega)),
      isFormO_subst (x := ev0) (Or.inl (by omega)), isFormO_subst (x := ev1) (Or.inl (by omega)),
      isFormO_subst (x := ev2) (Or.inl (by omega)), isFormO_subst (x := ev3) (Or.inl (by omega)),
      hpS ev0 _ (by omega), hpS ev1 _ (by omega), hpS ev2 _ (by omega), hpS ev3 _ (by omega), Term.subst, ↓reduceIte,
      show ev1 ≠ ev0 by omega, show ev2 ≠ ev0 by omega, show ev3 ≠ ev0 by omega,
      show ev2 ≠ ev1 by omega, show ev3 ≠ ev1 by omega, show ev3 ≠ ev2 by omega,
      show u ≠ ev1 by omega, show u ≠ ev2 by omega, show u ≠ ev3 by omega,
      show u + 1 ≠ ev2 by omega, show u + 1 ≠ ev3 by omega, show u + 2 ≠ ev3 by omega]
    exact weakDrop2 hInd

/-- Convenience wrapper of `gPRow_hilbert_cases` directly taking `row i (gP a)`. -/
theorem row_gP_hilbert_cases {Γ : List Form} {u : Nat} {i : Term} {a : CExpr} {goal : Form}
    (hu22 : 22 ≤ u) (hu800 : u + 6 ≤ 800)
    (hΓ : CtxFreeBelow u Γ) (hgoal : AllFreeBelow u goal)
    (hi : TermBelow u i) (hi21 : 21 ∉ i.vars)
    (ha : TermBelow u (shift 12 a)) (ha21 : 21 ∉ (shift 12 a).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0)))) (hRow : Prov Γ (row i (gP a)))
    (hMP : Prov ((.and (.eq (shift 12 a) (.var (u + 1)))
        (.and (.lt (.var (u + 2)) i) (.and (gPRow (.var (u + 2)) (impO (.var u) (.var (u + 1))))
        (.and (.lt (.var (u + 3)) i) (.and (gPRow (.var (u + 3)) (.var u))
        (.and (IsFormO (.var u)) (IsFormO (.var (u + 1))))))))) :: Γ) goal)
    (hGen : Prov ((.and (.eq (shift 12 a) (allO (.var u) (.var (u + 1))))
        (.and (.lt (.var (u + 2)) i) (.and (gPRow (.var (u + 2)) (.var (u + 1))) (IsFormO (.var (u + 1)))))) :: Γ) goal)
    (hK : Prov ((.and (.eq (shift 12 a) (impO (.var u) (impO (.var (u + 1)) (.var u))))
        (.and (IsFormO (.var u)) (IsFormO (.var (u + 1))))) :: Γ) goal)
    (hS : Prov ((.and (.eq (shift 12 a) (impO (impO (.var u) (impO (.var (u + 1)) (.var (u + 2)))) (impO (impO (.var u) (.var (u + 1))) (impO (.var u) (.var (u + 2))))))
        (.and (IsFormO (.var u)) (.and (IsFormO (.var (u + 1))) (IsFormO (.var (u + 2)))))) :: Γ) goal)
    (hContra : Prov ((.and (.eq (shift 12 a) (impO (impO (negO (.var (u + 1))) (negO (.var u))) (impO (.var u) (.var (u + 1)))))
        (.and (IsFormO (.var u)) (IsFormO (.var (u + 1))))) :: Γ) goal)
    (hAllDist : Prov ((.and (.eq (shift 12 a) (impO (allO (.var u) (impO (.var (u + 1)) (.var (u + 2)))) (impO (allO (.var u) (.var (u + 1))) (allO (.var u) (.var (u + 2))))))
        (.and (IsFormO (.var (u + 1))) (IsFormO (.var (u + 2))))) :: Γ) goal)
    (hAllVac : Prov ((.and (.eq (shift 12 a) (impO (.var (u + 1)) (allO (.var u) (.var (u + 1)))))
        (.and (NotFreeFO (.var u) (.var (u + 1))) (IsFormO (.var (u + 1))))) :: Γ) goal)
    (hUI : Prov ((.and (.eq (shift 12 a) (impO (allO (.var u) (.var (u + 2))) (.var (u + 3))))
        (.and (SafeSubstO (.var u) (.var (u + 1)) (.var (u + 2)))
        (.and (SubstFO (.var u) (.var (u + 1)) (.var (u + 2)) (.var (u + 3)))
        (.and (IsTermO (.var (u + 1))) (.and (IsFormO (.var (u + 2))) (.and (IsFormO (.var (u + 3))) (.le (.var (u + 1)) capTerm))))))) :: Γ) goal)
    (hEqRefl : Prov ((.and (.eq (shift 12 a) (eqnO (.var u) (.var u))) (IsTermO (.var u))) :: Γ) goal)
    (hEqSubst : Prov ((.and (.eq (shift 12 a) (impO (eqnO (.var (u + 1)) (.var (u + 2))) (impO (.var (u + 4)) (.var (u + 5)))))
        (.and (SafeSubstO (.var u) (.var (u + 1)) (.var (u + 3)))
        (.and (SafeSubstO (.var u) (.var (u + 2)) (.var (u + 3)))
        (.and (SubstFO (.var u) (.var (u + 1)) (.var (u + 3)) (.var (u + 4)))
        (.and (SubstFO (.var u) (.var (u + 2)) (.var (u + 3)) (.var (u + 5)))
        (.and (IsTermO (.var (u + 1))) (.and (IsTermO (.var (u + 2)))
        (.and (IsFormO (.var (u + 3))) (.and (IsFormO (.var (u + 4))) (IsFormO (.var (u + 5)))))))))))) :: Γ) goal)
    (hSuccNeZero : Prov ((.and (.eq (shift 12 a) (negO (eqnO (tsO (.var u)) tzO))) (IsTermO (.var u))) :: Γ) goal)
    (hSuccInj : Prov ((.and (.eq (shift 12 a) (impO (eqnO (tsO (.var u)) (tsO (.var (u + 1)))) (eqnO (.var u) (.var (u + 1)))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hAddZero : Prov ((.and (.eq (shift 12 a) (eqnO (taO (.var u) tzO) (.var u))) (IsTermO (.var u))) :: Γ) goal)
    (hAddSucc : Prov ((.and (.eq (shift 12 a) (eqnO (taO (.var u) (tsO (.var (u + 1)))) (tsO (taO (.var u) (.var (u + 1))))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hMulZero : Prov ((.and (.eq (shift 12 a) (eqnO (tmO (.var u) tzO) tzO)) (IsTermO (.var u))) :: Γ) goal)
    (hMulSucc : Prov ((.and (.eq (shift 12 a) (eqnO (tmO (.var u) (tsO (.var (u + 1)))) (taO (tmO (.var u) (.var (u + 1))) (.var u))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hLtZero : Prov ((.and (.eq (shift 12 a) (negO (ltnO (.var u) tzO))) (IsTermO (.var u))) :: Γ) goal)
    (hLtSucc : Prov ((.and (.eq (shift 12 a) (iffO (ltnO (.var u) (tsO (.var (u + 1)))) (orO (ltnO (.var u) (.var (u + 1))) (eqnO (.var u) (.var (u + 1))))))
        (.and (IsTermO (.var u)) (IsTermO (.var (u + 1))))) :: Γ) goal)
    (hInd : Prov ((.and (.eq (shift 12 a) (impO (.var (u + 2)) (impO (allO (.var u) (impO (.var (u + 1)) (.var (u + 3)))) (allO (.var u) (.var (u + 1))))))
        (.and (SafeSubstO (.var u) tzO (.var (u + 1)))
        (.and (SafeSubstO (.var u) (tsO (tvO (.var u))) (.var (u + 1)))
        (.and (SubstFO (.var u) tzO (.var (u + 1)) (.var (u + 2)))
        (.and (SubstFO (.var u) (tsO (tvO (.var u))) (.var (u + 1)) (.var (u + 3)))
        (.and (IsFormO (.var (u + 1))) (.and (IsFormO (.var (u + 2))) (IsFormO (.var (u + 3)))))))))) :: Γ) goal) :
    Prov Γ goal :=
  gPRow_hilbert_cases hu22 hu800 hΓ hgoal hi hi21 ha ha21 hAll hLt (row_gP_to_gPRow hRow)
    hMP hGen hK hS hContra hAllDist hAllVac hUI hEqRefl hEqSubst
    hSuccNeZero hSuccInj hAddZero hAddSucc hMulZero hMulSucc hLtZero hLtSucc hInd

end PAKit.Buchholz
