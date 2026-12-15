import PAKit.BuchholzEnv

/-!
# Buchholz / Tait NNF Formula & Term Layer in `BeeperPA.Spec.PA`

Defines the pair-coded constant-folded NNF formula/term language (`TermF`, `FormF`),
generic constant-folding relations (`IsConstF`, `FoldSucc`, `FoldBinT`, `FoldBinR`),
well-formedness (`TermOk`, `FormOk`) with closed-term/closed-formula inversion
(`termOk_nil_isConst`, `formOk_nil_cases`), NNF negation (`NegF`), and logical rank (`RankF`).

Variable-band discipline (inherited from `BuchholzSyntax` / `BuchholzEnv`):
- `0 .. 699`: user variables & unpacked `700`-band witnesses
- `700 .. 779`: outer quantifiers inside `horn_ind*_closed`
- `795`: `PAt` binder
- `800 .. 807`: `hv0..hv7` Horn-body existential binders
- `820 .. 823`: `fb0..fb3` non-Horn formula binders (`IsConstF`, `Fold*`, totality witnesses)
- `899 .. 905`: `hornV` and internal `hornLedger` binders
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Peel

set_option autoImplicit false

/-! ## 1. `TermF`, `FormF`, `IsConstF`, and Constant Folding (`FoldSucc`, `FoldBinT`, `FoldBinR`) -/

abbrev constF (n : Term) : Term := tagT 0 n
abbrev varF (x : Term) : Term := tagT 1 x
abbrev succF (t : Term) : Term := tagT 2 t
abbrev addF (a b : Term) : Term := tagT 3 (pairT a b)
abbrev mulF (a b : Term) : Term := tagT 4 (pairT a b)

theorem termBelow_constF {N : Nat} {n : Term} (h : TermBelow N n) : TermBelow N (constF n) := termBelow_tagT 0 h
theorem termBelow_varF {N : Nat} {x : Term} (h : TermBelow N x) : TermBelow N (varF x) := termBelow_tagT 1 h
theorem termBelow_succF {N : Nat} {t : Term} (h : TermBelow N t) : TermBelow N (succF t) := termBelow_tagT 2 h
theorem termBelow_addF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (addF a b) :=
  termBelow_tagT 3 (termBelow_pairT ha hb)
theorem termBelow_mulF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (mulF a b) :=
  termBelow_tagT 4 (termBelow_pairT ha hb)

abbrev trueF : Term := tagT 0 .zero
abbrev falseF : Term := tagT 1 .zero
abbrev eqF (a b : Term) : Term := tagT 2 (pairT a b)
abbrev neqF (a b : Term) : Term := tagT 3 (pairT a b)
abbrev ltF (a b : Term) : Term := tagT 4 (pairT a b)
abbrev geF (a b : Term) : Term := tagT 5 (pairT a b)
abbrev andF (a b : Term) : Term := tagT 6 (pairT a b)
abbrev orF (a b : Term) : Term := tagT 7 (pairT a b)
abbrev allF (x a : Term) : Term := tagT 8 (pairT x a)
abbrev exF (x a : Term) : Term := tagT 9 (pairT x a)

theorem termBelow_trueF (N : Nat) : TermBelow N trueF := termBelow_tagT 0 (termBelow_zero N)
theorem termBelow_falseF (N : Nat) : TermBelow N falseF := termBelow_tagT 1 (termBelow_zero N)
theorem termBelow_eqF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (eqF a b) :=
  termBelow_tagT 2 (termBelow_pairT ha hb)
theorem termBelow_neqF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (neqF a b) :=
  termBelow_tagT 3 (termBelow_pairT ha hb)
theorem termBelow_ltF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (ltF a b) :=
  termBelow_tagT 4 (termBelow_pairT ha hb)
theorem termBelow_geF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (geF a b) :=
  termBelow_tagT 5 (termBelow_pairT ha hb)
theorem termBelow_andF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (andF a b) :=
  termBelow_tagT 6 (termBelow_pairT ha hb)
theorem termBelow_orF {N : Nat} {a b : Term} (ha : TermBelow N a) (hb : TermBelow N b) : TermBelow N (orF a b) :=
  termBelow_tagT 7 (termBelow_pairT ha hb)
theorem termBelow_allF {N : Nat} {x a : Term} (hx : TermBelow N x) (ha : TermBelow N a) : TermBelow N (allF x a) :=
  termBelow_tagT 8 (termBelow_pairT hx ha)
theorem termBelow_exF {N : Nat} {x a : Term} (hx : TermBelow N x) (ha : TermBelow N a) : TermBelow N (exF x a) :=
  termBelow_tagT 9 (termBelow_pairT hx ha)

/-- `IsConstF t`: `∃ fb0, t = constF fb0`. -/
def IsConstF (t : Term) : Form := .ex fb0 (.eq t (constF (.var fb0)))

theorem isConstF_boundIn (t : Term) : AllBoundIn 800 906 (IsConstF t) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)

theorem isConstF_subst {z : Nat} (hz : z ≠ fb0) (t s : Term) :
    (IsConstF t).subst z s = IsConstF (t.subst z s) := by
  simp only [IsConstF, form_subst_ex_ne (Ne.symm hz), Form.subst, tagT_subst, Term.subst, Ne.symm hz, ↓reduceIte]

theorem isConstF_freeVars (t : Term) (z : Nat) (hz : z ∈ (IsConstF t).freeVars) : z ∈ t.vars := by
  simp only [IsConstF, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
    List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
  rcases hz.1 with ht | rfl
  · exact ht
  · exact absurd rfl hz.2

theorem allFreeBelow_isConstF {N : Nat} {t : Term} (ht : TermBelow N t) : AllFreeBelow N (IsConstF t) :=
  fun z hz => ht z (isConstF_freeVars t z hz)

theorem valid_pure_isConstF {bound : List Nat} {t : Term}
    (ht : ∀ x ∈ t.vars, x = hornV ∨ x ∈ bound) : HornBody.Valid bound (.pure (IsConstF t)) :=
  ⟨isConstF_boundIn t, fun z hz => ht z (isConstF_freeVars t z hz)⟩

theorem isConstF_of_constF {Γ : List Form} {n : Term} (hn : TermBelow 800 n) : Prov Γ (IsConstF (constF n)) := by
  refine exI_b fb0 n _ (allBoundIn_eq _ _ _ _) hn ?_
  simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free n fb0 n (termBelow_not_mem hn (by omega))]
  exact eqRefl _

theorem isConstF_congr {Γ : List Form} {t1 t2 : Term}
    (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2)
    (heq : Prov Γ (.eq t1 t2)) (hc : Prov Γ (IsConstF t1)) : Prov Γ (IsConstF t2) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (.eq (.var 0) (.var 1)) (.imp (IsConstF (.var 0)) (IsConstF (.var 1)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    have hΓ2 : CtxFreeBelow 2 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 2)
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) hΓ2
      (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) ?_
    simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega]
    refine exI_b fb0 (.var 10) _ (allBoundIn_eq _ _ _ _) (tbV8 10) ?_
    simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
    exact eqTrans (eqSymm (weakHead assumeHead)) assumeHead
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (isConstF_boundIn _) (isConstF_boundIn _))) h1 h2
  simp only [Form.subst, isConstF_subst (z := 0) (by omega), isConstF_subst (z := 1) (by omega),
    isConstF_subst (z := 906) (by omega), isConstF_subst (z := 907) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free t1 907 t2 (termBelow_not_mem h1 (by omega))] at hi
  exact impE (impE hi heq) hc

theorem not_isConstF_of_tag {Γ : List Form} {k : Nat} (hk : k ≠ 0) {u : Term} (hu : TermBelow 800 u) :
    Prov Γ (.neg (IsConstF (tagT k u))) := by
  have hClosed : Derives (.all 0 (.neg (IsConstF (tagT k (.var 0))))) := by
    refine allI 0 (freshInCtx_nil _) (negI ?_)
    refine exE1_high_head fb0 (by omega) (ctxFreeBelow_nil 800) (by simp [AllFreeBelow, Form.bot, Form.freeVars, Term.vars]) ?_
    exact tag_contra hk assumeHead
  have hi := inst0 (Γ := Γ) hClosed (allBoundIn_neg (isConstF_boundIn _)) hu
  simp only [Form.subst, isConstF_subst (z := 0) (by omega), tagT_subst, Term.subst, ↓reduceIte] at hi
  exact hi

/-! ### `FoldSucc` -/

def FoldSucc (a out : Term) : Form :=
  .or (.ex fb0 (.and (.eq a (constF (.var fb0))) (.eq out (constF (.succ (.var fb0))))))
      (.and (.neg (IsConstF a)) (.eq out (succF a)))

theorem foldSucc_boundIn (a out : Term) : AllBoundIn 800 906 (FoldSucc a out) :=
  allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
    (allBoundIn_and (allBoundIn_neg (isConstF_boundIn _)) (allBoundIn_eq _ _ _ _))

theorem foldSucc_subst {z : Nat} (hz : z ≠ fb0) (a out s : Term) :
    (FoldSucc a out).subst z s = FoldSucc (a.subst z s) (out.subst z s) := by
  simp only [FoldSucc, form_subst_or, form_subst_and, form_subst_ex_ne (Ne.symm hz),
    Form.subst, isConstF_subst hz, tagT_subst, Term.subst, Ne.symm hz, ↓reduceIte]

theorem foldSucc_freeVars (a out : Term) (z : Nat) (hz : z ∈ (FoldSucc a out).freeVars) :
    z ∈ a.vars ∨ z ∈ out.vars := by
  simp only [FoldSucc, Form.or, Form.and, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
    List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
  rcases hz with h1 | h2
  · rcases h1.1 with (ha | rfl) | (ho | rfl)
    · exact Or.inl ha
    · exact absurd rfl h1.2
    · exact Or.inr ho
    · exact absurd rfl h1.2
  · rcases h2 with hc | (ho | ha)
    · exact Or.inl (isConstF_freeVars a z hc)
    · exact Or.inr ho
    · exact Or.inl ha

theorem allFreeBelow_foldSucc {N : Nat} {a out : Term} (ha : TermBelow N a) (ho : TermBelow N out) :
    AllFreeBelow N (FoldSucc a out) := fun z hz => by
  rcases foldSucc_freeVars a out z hz with h | h; exact ha z h; exact ho z h

theorem valid_pure_foldSucc {bound : List Nat} {a out : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (ho : ∀ x ∈ out.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (FoldSucc a out)) :=
  ⟨foldSucc_boundIn a out, fun z hz => by
    rcases foldSucc_freeVars a out z hz with h | h; exact ha z h; exact ho z h⟩

theorem foldSucc_const {Γ : List Form} {n : Term} (hn : TermBelow 800 n) :
    Prov Γ (FoldSucc (constF n) (constF (.succ n))) := by
  refine orIL (exI_b fb0 n _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)) hn ?_)
  simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free n fb0 n (termBelow_not_mem hn (by omega))]
  exact andI (eqRefl _) (eqRefl _)

theorem foldSucc_nonconst {Γ : List Form} {a : Term} (hnc : Prov Γ (.neg (IsConstF a))) :
    Prov Γ (FoldSucc a (succF a)) :=
  orIR (andI hnc (eqRefl _))

theorem foldSucc_const_inv {Γ : List Form} {n out : Term}
    (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldSucc (constF n) out)) : Prov Γ (.eq out (constF (.succ n))) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (FoldSucc (constF (.var 0)) (.var 1)) (.eq (.var 1) (constF (.succ (.var 0))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    refine orE2_head ?_ ?_
    · refine exE1_high_head fb0 (by omega) (ctxFreeBelow_nil 800)
        (allFreeBelow_eq (tbV8 1) (termBelow_constF (termBelow_succ (tbV8 0)))) ?_
      exact eqTrans (andER assumeHead) (tag_congr 0 (congrSucc (eqSymm (tag_inj (andEL assumeHead)))))
    · exact botE (negE (andEL assumeHead) (isConstF_of_constF (tbV8 0)))
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (foldSucc_boundIn _ _) (allBoundIn_eq _ _ _ _)) hn ho
  simp only [Form.subst, foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega), tagT_subst, Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free n 907 out (termBelow_not_mem hn (by omega))] at hi
  exact impE hi hf

theorem foldSucc_nonconst_inv {Γ : List Form} {a out : Term}
    (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (hnc : Prov Γ (.neg (IsConstF a))) (hf : Prov Γ (FoldSucc a out)) : Prov Γ (.eq out (succF a)) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (.neg (IsConstF (.var 0))) (.imp (FoldSucc (.var 0) (.var 1)) (.eq (.var 1) (succF (.var 0))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    have hΓ2 : CtxFreeBelow 2 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega)))) (ctxFreeBelow_nil 2)
    refine orE2_head ?_ (andER assumeHead)
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))
      hΓ2 (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_succF (termBelow_var (x := 0) (by omega))))
      (allFreeBelow_or_left (allFreeBelow_foldSucc (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega]
    exact botE (negE (weakHead assumeHead) (isConstF_congr (termBelow_constF (tbV8 10)) (tbV8 0) (eqSymm (andEL assumeHead)) (isConstF_of_constF (tbV8 10))))
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_neg (isConstF_boundIn _)) (allBoundIn_imp (foldSucc_boundIn _ _) (allBoundIn_eq _ _ _ _))) ha ho
  simp only [Form.subst, isConstF_subst (z := 0) (by omega), isConstF_subst (z := 1) (by omega),
    isConstF_subst (z := 906) (by omega), isConstF_subst (z := 907) (by omega),
    foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega), tagT_subst, Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 out (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hnc) hf

theorem foldSucc_congr {Γ : List Form} {a1 o1 a2 o2 : Term}
    (ha1 : TermBelow 800 a1) (ho1 : TermBelow 800 o1) (ha2 : TermBelow 800 a2) (ho2 : TermBelow 800 o2)
    (he1 : Prov Γ (.eq a1 a2)) (he2 : Prov Γ (.eq o1 o2)) (hf : Prov Γ (FoldSucc a1 o1)) : Prov Γ (FoldSucc a2 o2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) (.imp (FoldSucc (.var 0) (.var 1)) (FoldSucc (.var 2) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 4))
    refine orE2_head ?_ ?_
    · refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))
        hΓ4 (allFreeBelow_foldSucc (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))
        (allFreeBelow_or_left (allFreeBelow_foldSucc (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega]
      refine orIL (exI_b fb0 (.var 10) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)) (tbV8 10) ?_)
      simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega]
      exact andI (eqTrans (eqSymm (weakHead (weakHead assumeHead))) (andEL assumeHead))
        (eqTrans (eqSymm (weakHead assumeHead)) (andER assumeHead))
    · refine orIR (andI (negI (negE (andEL (weakHead assumeHead))
          (isConstF_congr (tbV8 2) (tbV8 0) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) assumeHead)))
        (eqTrans (eqSymm (weakHead assumeHead)) (eqTrans (andER assumeHead) (tag_congr 2 (weakHead (weakHead assumeHead))))))
  have hi := inst0123 (Γ := Γ) hClosed
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (foldSucc_boundIn _ _) (foldSucc_boundIn _ _))))
    ha1 ho1 ha2 ho2
  simp only [Form.subst, foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega),
    foldSucc_subst (z := 2) (by omega), foldSucc_subst (z := 3) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega),
    foldSucc_subst (z := 908) (by omega), foldSucc_subst (z := 909) (by omega), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a1 907 o1 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free a1 908 a2 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free a1 909 o2 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free o1 908 a2 (termBelow_not_mem ho1 (by omega)),
    term_subst_of_not_free o1 909 o2 (termBelow_not_mem ho1 (by omega)),
    term_subst_of_not_free a2 909 o2 (termBelow_not_mem ha2 (by omega))] at hi
  exact impE (impE (impE hi he1) he2) hf

theorem foldSucc_total {Γ : List Form} {a : Term} (ha : TermBelow 800 a) :
    Prov Γ (.ex fb2 (FoldSucc a (.var fb2))) := by
  have hClosed : Derives (.all 0 (.ex fb2 (FoldSucc (.var 0) (.var fb2)))) := by
    refine allI 0 (freshInCtx_nil _) (orE (em (IsConstF (.var 0))) ?_ ?_)
    · refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 1)
        (allFreeBelow_ex fun z hz => by
          rcases foldSucc_freeVars (.var 0) (.var fb2) z hz with h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h)
        (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega]
      refine exI_b fb2 (constF (.succ (.var 10))) _ (foldSucc_boundIn _ _) (termBelow_constF (termBelow_succ (tbV8 10))) ?_
      simp only [foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega]
      exact foldSucc_congr (termBelow_constF (tbV8 10)) (termBelow_constF (termBelow_succ (tbV8 10)))
        (tbV8 0) (termBelow_constF (termBelow_succ (tbV8 10))) (eqSymm assumeHead) (eqRefl _) (foldSucc_const (tbV8 10))
    · refine exI_b fb2 (succF (.var 0)) _ (foldSucc_boundIn _ _) (termBelow_succF (tbV8 0)) ?_
      simp only [foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega]
      exact foldSucc_nonconst assumeHead
  have hi := inst0 (Γ := Γ) hClosed (allBoundIn_ex (by omega) (by omega) (foldSucc_boundIn _ _)) ha
  simp only [form_subst_ex_ne (show fb2 ≠ 0 by omega), foldSucc_subst (z := 0) (by omega), Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega] at hi
  exact hi

theorem foldSucc_unique {Γ : List Form} {a o1 o2 : Term}
    (ha : TermBelow 800 a) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (FoldSucc a o1)) (h2 : Prov Γ (FoldSucc a o2)) : Prov Γ (.eq o1 o2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FoldSucc (.var 0) (.var 1)) (.imp (FoldSucc (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_foldSucc (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_foldSucc (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (ctxFreeBelow_nil 3))
    refine orE (em (IsConstF (.var 0))) ?_ ?_
    · refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) hΓ3
        (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))
        (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega]
      exact eqTrans
        (foldSucc_const_inv (tbV8 10) (tbV8 1) (foldSucc_congr (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 10)) (tbV8 1)
          assumeHead (eqRefl _) (weakHead (weakHead assumeHead))))
        (eqSymm (foldSucc_const_inv (tbV8 10) (tbV8 2) (foldSucc_congr (tbV8 0) (tbV8 2) (termBelow_constF (tbV8 10)) (tbV8 2)
          assumeHead (eqRefl _) (weakHead assumeHead))))
    · exact eqTrans (foldSucc_nonconst_inv (tbV8 0) (tbV8 1) assumeHead (weakHead (weakHead assumeHead)))
        (eqSymm (foldSucc_nonconst_inv (tbV8 0) (tbV8 2) assumeHead (weakHead assumeHead)))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (foldSucc_boundIn _ _) (allBoundIn_imp (foldSucc_boundIn _ _) (allBoundIn_eq _ _ _ _))) ha ho1 ho2
  simp only [Form.subst, foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega), foldSucc_subst (z := 2) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega), foldSucc_subst (z := 908) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 o1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 o2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free o1 908 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ### Generic Binary Term Folding (`FoldBinT`, instantiating `FoldAdd` and `FoldMul`) -/

def termOp (isMul : Bool) (x y : Term) : Term := if isMul then .mul x y else .add x y

theorem termOp_subst (isMul : Bool) (x y : Term) (z : Nat) (s : Term) :
    (termOp isMul x y).subst z s = termOp isMul (x.subst z s) (y.subst z s) := by cases isMul <;> rfl
theorem termOp_vars (isMul : Bool) (x y : Term) (z : Nat) :
    z ∈ (termOp isMul x y).vars ↔ z ∈ x.vars ∨ z ∈ y.vars := by cases isMul <;> simp [termOp, Term.vars]
theorem termBelow_termOp {N : Nat} (isMul : Bool) {x y : Term} (hx : TermBelow N x) (hy : TermBelow N y) :
    TermBelow N (termOp isMul x y) := by cases isMul; exact termBelow_add hx hy; exact termBelow_mul hx hy
theorem termOp_congr {Γ : List Form} (isMul : Bool) {x1 y1 x2 y2 : Term}
    (hx : Prov Γ (.eq x1 x2)) (hy : Prov Γ (.eq y1 y2)) : Prov Γ (.eq (termOp isMul x1 y1) (termOp isMul x2 y2)) := by
  cases isMul; exact congrAdd hx hy; exact congrMul hx hy

def FoldBinT (k : Nat) (isMul : Bool) (a b out : Term) : Form :=
  .or (.ex fb0 (.ex fb1 (.and (.eq a (constF (.var fb0)))
        (.and (.eq b (constF (.var fb1))) (.eq out (constF (termOp isMul (.var fb0) (.var fb1))))))))
      (.and (.neg (.and (IsConstF a) (IsConstF b))) (.eq out (tagT k (pairT a b))))

abbrev FoldAdd (a b out : Term) : Form := FoldBinT 3 false a b out
abbrev FoldMul (a b out : Term) : Form := FoldBinT 4 true a b out

theorem foldBinT_boundIn (k : Nat) (isMul : Bool) (a b out : Term) : AllBoundIn 800 906 (FoldBinT k isMul a b out) :=
  allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))
    (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _))) (allBoundIn_eq _ _ _ _))

theorem foldBinT_subst {z : Nat} (hz0 : z ≠ fb0) (hz1 : z ≠ fb1) (k : Nat) (isMul : Bool) (a b out s : Term) :
    (FoldBinT k isMul a b out).subst z s = FoldBinT k isMul (a.subst z s) (b.subst z s) (out.subst z s) := by
  simp only [FoldBinT, form_subst_or, form_subst_and, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1),
    Form.subst, isConstF_subst hz0, tagT_subst, Code.pairT_subst, termOp_subst, Term.subst, Ne.symm hz0, Ne.symm hz1, ↓reduceIte]

theorem foldBinT_freeVars (k : Nat) (isMul : Bool) (a b out : Term) (z : Nat) (hz : z ∈ (FoldBinT k isMul a b out).freeVars) :
    z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ out.vars := by
  simp only [FoldBinT, Form.or, Form.and, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
    List.mem_append, tagT_vars, pairT_vars, termOp_vars, Term.vars, List.mem_singleton] at hz
  rcases hz with h1 | h2
  · rcases h1.1.1 with (ha | rfl) | (hb | rfl) | (ho | rfl | rfl)
    · exact Or.inl ha
    · exact absurd rfl h1.2
    · exact Or.inr (Or.inl hb)
    · exact absurd rfl h1.1.2
    · exact Or.inr (Or.inr ho)
    · exact absurd rfl h1.2
    · exact absurd rfl h1.1.2
  · rcases h2 with (hca | hcb) | (ho | ha | hb)
    · exact Or.inl (isConstF_freeVars a z hca)
    · exact Or.inr (Or.inl (isConstF_freeVars b z hcb))
    · exact Or.inr (Or.inr ho)
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)

theorem allFreeBelow_foldBinT {N : Nat} (k : Nat) (isMul : Bool) {a b out : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (ho : TermBelow N out) : AllFreeBelow N (FoldBinT k isMul a b out) :=
  fun z hz => by rcases foldBinT_freeVars k isMul a b out z hz with h | h | h; exact ha z h; exact hb z h; exact ho z h

theorem valid_pure_foldBinT {bound : List Nat} (k : Nat) (isMul : Bool) {a b out : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) (ho : ∀ x ∈ out.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (FoldBinT k isMul a b out)) :=
  ⟨foldBinT_boundIn k isMul a b out, fun z hz => by
    rcases foldBinT_freeVars k isMul a b out z hz with h | h | h; exact ha z h; exact hb z h; exact ho z h⟩

theorem foldBinT_const {Γ : List Form} (k : Nat) (isMul : Bool) {m n : Term}
    (hm : TermBelow 800 m) (hn : TermBelow 800 n) :
    Prov Γ (FoldBinT k isMul (constF m) (constF n) (constF (termOp isMul m n))) := by
  refine orIL (exI_b fb0 m _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))) hm ?_)
  simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
    show fb1 ≠ fb0 by omega, term_subst_of_not_free m fb0 m (termBelow_not_mem hm (by omega)), term_subst_of_not_free n fb0 m (termBelow_not_mem hn (by omega))]
  refine exI_b fb1 n _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))) hn ?_
  simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free m fb1 n (termBelow_not_mem hm (by omega)), term_subst_of_not_free n fb1 n (termBelow_not_mem hn (by omega))]
  exact andI (eqRefl _) (andI (eqRefl _) (eqRefl _))

theorem foldBinT_nonconst {Γ : List Form} (k : Nat) (isMul : Bool) {a b : Term}
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) :
    Prov Γ (FoldBinT k isMul a b (tagT k (pairT a b))) :=
  orIR (andI hnc (eqRefl _))

theorem foldBinT_const_inv {Γ : List Form} (k : Nat) (isMul : Bool) {m n out : Term}
    (hm : TermBelow 800 m) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldBinT k isMul (constF m) (constF n) out)) :
    Prov Γ (.eq out (constF (termOp isMul m n))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FoldBinT k isMul (constF (.var 0)) (constF (.var 1)) (.var 2))
      (.eq (.var 2) (constF (termOp isMul (.var 0) (.var 1)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    refine orE2_head ?_ ?_
    · refine exE2_high_head fb0 fb1 (by omega) (by omega) (ctxFreeBelow_nil 800)
        (allFreeBelow_eq (tbV8 2) (termBelow_constF (termBelow_termOp isMul (tbV8 0) (tbV8 1)))) ?_
      exact eqTrans (andER (andER assumeHead))
        (tag_congr 0 (termOp_congr isMul (eqSymm (tag_inj (andEL assumeHead))) (eqSymm (tag_inj (andEL (andER assumeHead))))))
    · exact botE (negE (andEL assumeHead) (andI (isConstF_of_constF (tbV8 0)) (isConstF_of_constF (tbV8 1))))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (foldBinT_boundIn k isMul _ _ _) (allBoundIn_eq _ _ _ _)) hm hn ho
  simp only [Form.subst, foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega),
    foldBinT_subst (z := 2) (by omega) (by omega), foldBinT_subst (z := 906) (by omega) (by omega),
    foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega),
    tagT_subst, termOp_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free m 907 n (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 908 out (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free n 908 out (termBelow_not_mem hn (by omega))] at hi
  exact impE hi hf

theorem foldBinT_nonconst_inv {Γ : List Form} (k : Nat) (isMul : Bool) {a b out : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (hf : Prov Γ (FoldBinT k isMul a b out)) :
    Prov Γ (.eq out (tagT k (pairT a b))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (.neg (.and (IsConstF (.var 0)) (IsConstF (.var 1))))
      (.imp (FoldBinT k isMul (.var 0) (.var 1) (.var 2)) (.eq (.var 2) (tagT k (pairT (.var 0) (.var 1))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_and
      (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 3)
    refine orE2_head ?_ (andER assumeHead)
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
      hΓ3 (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))))
      (allFreeBelow_or_left (allFreeBelow_foldBinT k isMul (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega,
      show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    exact botE (negE (weakHead assumeHead) (andI
      (isConstF_congr (termBelow_constF (tbV8 10)) (tbV8 0) (eqSymm (andEL assumeHead)) (isConstF_of_constF (tbV8 10)))
      (isConstF_congr (termBelow_constF (tbV8 11)) (tbV8 1) (eqSymm (andEL (andER assumeHead))) (isConstF_of_constF (tbV8 11)))))
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
      (allBoundIn_imp (foldBinT_boundIn k isMul _ _ _) (allBoundIn_eq _ _ _ _))) ha hb ho
  simp only [Form.subst, form_subst_and,
    isConstF_subst (z := 0) (by omega), isConstF_subst (z := 1) (by omega), isConstF_subst (z := 2) (by omega),
    isConstF_subst (z := 906) (by omega), isConstF_subst (z := 907) (by omega), isConstF_subst (z := 908) (by omega),
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega), foldBinT_subst (z := 2) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega),
    tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 out (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE hi hnc) hf

theorem foldBinT_congr {Γ : List Form} (k : Nat) (isMul : Bool) {a1 b1 o1 a2 b2 o2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ho1 : TermBelow 800 o1)
    (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2) (ho2 : TermBelow 800 o2)
    (hea : Prov Γ (.eq a1 a2)) (heb : Prov Γ (.eq b1 b2)) (heo : Prov Γ (.eq o1 o2))
    (hf : Prov Γ (FoldBinT k isMul a1 b1 o1)) : Prov Γ (FoldBinT k isMul a2 b2 o2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (.eq (.var 0) (.var 3)) (.imp (.eq (.var 1) (.var 4)) (.imp (.eq (.var 2) (.var 5))
        (.imp (FoldBinT k isMul (.var 0) (.var 1) (.var 2)) (FoldBinT k isMul (.var 3) (.var 4) (.var 5)))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
      (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))))
    have hΓ6 : CtxFreeBelow 6 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 5) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 4) (by omega)))
        (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 6)))
    refine orE2_head ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hΓ6 (allFreeBelow_foldBinT k isMul (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega)))
        (allFreeBelow_or_left (allFreeBelow_foldBinT k isMul (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
        show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      refine orIL (exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))) (tbV8 10) ?_)
      simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
        show fb1 ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega, show (4 : Nat) ≠ fb0 by omega, show (5 : Nat) ≠ fb0 by omega]
      refine exI_b fb1 (.var 11) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))) (tbV8 11) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ fb1 by omega, show (4 : Nat) ≠ fb1 by omega, show (5 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact andI (eqTrans (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andEL assumeHead))
        (andI (eqTrans (eqSymm (weakHead (weakHead assumeHead))) (andEL (andER assumeHead)))
          (eqTrans (eqSymm (weakHead assumeHead)) (andER (andER assumeHead))))
    · refine orIR (andI (negI (negE (andEL (weakHead assumeHead)) (andI
          (isConstF_congr (tbV8 3) (tbV8 0) (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
          (isConstF_congr (tbV8 4) (tbV8 1) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead)))))
        (eqTrans (eqSymm (weakHead assumeHead))
          (eqTrans (andER assumeHead) (tag_congr k (pair_congr (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)))))))
  have hi := inst012345 (Γ := Γ) hClosed
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _)
      (allBoundIn_imp (foldBinT_boundIn k isMul _ _ _) (foldBinT_boundIn k isMul _ _ _))))) ha1 hb1 ho1 ha2 hb2 ho2
  simp only [Form.subst,
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega), foldBinT_subst (z := 2) (by omega) (by omega),
    foldBinT_subst (z := 3) (by omega) (by omega), foldBinT_subst (z := 4) (by omega) (by omega), foldBinT_subst (z := 5) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega),
    foldBinT_subst (z := 909) (by omega) (by omega), foldBinT_subst (z := 910) (by omega) (by omega), foldBinT_subst (z := 911) (by omega) (by omega),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
    term_subst_of_not_free a1 907 b1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a1 908 o1 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free a1 909 a2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a1 910 b2 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free a1 911 o2 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free b1 908 o1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b1 909 a2 (termBelow_not_mem hb1 (by omega)),
    term_subst_of_not_free b1 910 b2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b1 911 o2 (termBelow_not_mem hb1 (by omega)),
    term_subst_of_not_free o1 909 a2 (termBelow_not_mem ho1 (by omega)), term_subst_of_not_free o1 910 b2 (termBelow_not_mem ho1 (by omega)),
    term_subst_of_not_free o1 911 o2 (termBelow_not_mem ho1 (by omega)),
    term_subst_of_not_free a2 910 b2 (termBelow_not_mem ha2 (by omega)), term_subst_of_not_free a2 911 o2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b2 911 o2 (termBelow_not_mem hb2 (by omega))] at hi
  exact impE (impE (impE (impE hi hea) heb) heo) hf

theorem foldBinT_total {Γ : List Form} (k : Nat) (isMul : Bool) {a b : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (.ex fb2 (FoldBinT k isMul a b (.var fb2))) := by
  have hClosed : Derives (.all 0 (.all 1 (.ex fb2 (FoldBinT k isMul (.var 0) (.var 1) (.var fb2))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (orE (em (.and (IsConstF (.var 0)) (IsConstF (.var 1)))) ?_ ?_))
    · have hGoal : AllFreeBelow 2 (.ex fb2 (FoldBinT k isMul (.var 0) (.var 1) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          rcases foldBinT_freeVars k isMul (.var 0) (.var 1) (.var fb2) z hz with h | h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h
      refine exE1_low fb0 10 (andEL assumeHead) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 2))
        hGoal (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega] at hCtx11 ⊢
      refine exE1_low fb0 11 (andER (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        hCtx11 (allFreeBelow_mono (by omega) hGoal) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))) fun _ => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
      refine exI_b fb2 (constF (termOp isMul (.var 10) (.var 11))) _ (foldBinT_boundIn k isMul _ _ _)
        (termBelow_constF (termBelow_termOp isMul (tbV8 10) (tbV8 11))) ?_
      simp only [foldBinT_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega]
      exact foldBinT_congr k isMul (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11))
        (termBelow_constF (termBelow_termOp isMul (tbV8 10) (tbV8 11)))
        (tbV8 0) (tbV8 1) (termBelow_constF (termBelow_termOp isMul (tbV8 10) (tbV8 11)))
        (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (eqRefl _) (foldBinT_const k isMul (tbV8 10) (tbV8 11))
    · refine exI_b fb2 (tagT k (pairT (.var 0) (.var 1))) _ (foldBinT_boundIn k isMul _ _ _)
        (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) ?_
      simp only [foldBinT_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega]
      exact foldBinT_nonconst k isMul assumeHead
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_ex (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _)) ha hb
  simp only [form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega),
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega),
    Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega))] at hi
  exact hi

theorem foldBinT_unique {Γ : List Form} (k : Nat) (isMul : Bool) {a b o1 o2 : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (FoldBinT k isMul a b o1)) (h2 : Prov Γ (FoldBinT k isMul a b o2)) : Prov Γ (.eq o1 o2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (FoldBinT k isMul (.var 0) (.var 1) (.var 2))
      (.imp (FoldBinT k isMul (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_foldBinT k isMul (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_foldBinT k isMul (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 4))
    refine orE (em (.and (IsConstF (.var 0)) (IsConstF (.var 1)))) ?_ ?_
    · refine exE1_low fb0 10 (andEL assumeHead) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega)))) hΓ4)
        (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))
        (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega] at hCtx11 ⊢
      refine exE1_low fb0 11 (andER (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        hCtx11 (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))
        (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))) fun _ => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
      exact eqTrans
        (foldBinT_const_inv k isMul (tbV8 10) (tbV8 11) (tbV8 2)
          (foldBinT_congr k isMul (tbV8 0) (tbV8 1) (tbV8 2) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 2)
            (weakHead assumeHead) assumeHead (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (eqSymm (foldBinT_const_inv k isMul (tbV8 10) (tbV8 11) (tbV8 3)
          (foldBinT_congr k isMul (tbV8 0) (tbV8 1) (tbV8 3) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 3)
            (weakHead assumeHead) assumeHead (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))))
    · exact eqTrans (foldBinT_nonconst_inv k isMul (tbV8 0) (tbV8 1) (tbV8 2) assumeHead (weakHead (weakHead assumeHead)))
        (eqSymm (foldBinT_nonconst_inv k isMul (tbV8 0) (tbV8 1) (tbV8 3) assumeHead (weakHead assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (foldBinT_boundIn k isMul _ _ _) (allBoundIn_imp (foldBinT_boundIn k isMul _ _ _) (allBoundIn_eq _ _ _ _))) ha hb ho1 ho2
  simp only [Form.subst,
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega),
    foldBinT_subst (z := 2) (by omega) (by omega), foldBinT_subst (z := 3) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega),
    foldBinT_subst (z := 908) (by omega) (by omega), foldBinT_subst (z := 909) (by omega) (by omega), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 o1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 o2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 908 o1 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 o2 (termBelow_not_mem hb (by omega)), term_subst_of_not_free o1 909 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ### Generic Binary Relation Folding (`FoldBinR`, instantiating `FoldEq`, `FoldNeq`, `FoldLt`, `FoldGe`) -/

def relForm (isLt : Bool) (x y : Term) : Form := if isLt then .lt x y else .eq x y
def polTrue (negPol : Bool) : Term := if negPol then falseF else trueF
def polFalse (negPol : Bool) : Term := if negPol then trueF else falseF

theorem relForm_subst (isLt : Bool) (x y : Term) (z : Nat) (s : Term) :
    (relForm isLt x y).subst z s = relForm isLt (x.subst z s) (y.subst z s) := by cases isLt <;> rfl
theorem relForm_boundIn (lo hi : Nat) (isLt : Bool) (x y : Term) : AllBoundIn lo hi (relForm isLt x y) := by
  cases isLt; exact allBoundIn_eq lo hi x y; exact allBoundIn_lt lo hi x y
theorem relForm_freeVars (isLt : Bool) (x y : Term) (z : Nat) :
    z ∈ (relForm isLt x y).freeVars ↔ z ∈ x.vars ∨ z ∈ y.vars := by cases isLt <;> simp [relForm, Form.freeVars]
theorem relForm_congr {Γ : List Form} (isLt : Bool) {x1 y1 x2 y2 : Term}
    (hx : Prov Γ (.eq x1 x2)) (hy : Prov Γ (.eq y1 y2)) (hr : Prov Γ (relForm isLt x1 y1)) : Prov Γ (relForm isLt x2 y2) := by
  cases isLt
  · exact eqTrans (eqSymm hx) (eqTrans hr hy)
  · exact ltRwR _ hy (ltRwL _ hx hr)

theorem polTrue_subst (negPol : Bool) (z : Nat) (s : Term) : (polTrue negPol).subst z s = polTrue negPol := by
  cases negPol <;> simp [polTrue, tagT_subst, Term.subst]
theorem polFalse_subst (negPol : Bool) (z : Nat) (s : Term) : (polFalse negPol).subst z s = polFalse negPol := by
  cases negPol <;> simp [polFalse, tagT_subst, Term.subst]
theorem polTrue_vars (negPol : Bool) (z : Nat) : z ∈ (polTrue negPol).vars ↔ False := by
  cases negPol <;> simp [polTrue, tagT_vars, Term.vars]
theorem polFalse_vars (negPol : Bool) (z : Nat) : z ∈ (polFalse negPol).vars ↔ False := by
  cases negPol <;> simp [polFalse, tagT_vars, Term.vars]
theorem termBelow_polTrue (N : Nat) (negPol : Bool) : TermBelow N (polTrue negPol) := by
  cases negPol; exact termBelow_trueF N; exact termBelow_falseF N
theorem termBelow_polFalse (N : Nat) (negPol : Bool) : TermBelow N (polFalse negPol) := by
  cases negPol; exact termBelow_falseF N; exact termBelow_trueF N

def FoldBinR (k : Nat) (isLt negPol : Bool) (a b out : Term) : Form :=
  .or (.ex fb0 (.ex fb1 (.and (.eq a (constF (.var fb0))) (.and (.eq b (constF (.var fb1)))
        (.or (.and (relForm isLt (.var fb0) (.var fb1)) (.eq out (polTrue negPol)))
             (.and (.neg (relForm isLt (.var fb0) (.var fb1))) (.eq out (polFalse negPol))))))))
      (.and (.neg (.and (IsConstF a) (IsConstF b))) (.eq out (tagT k (pairT a b))))

abbrev FoldEq (a b out : Term) : Form := FoldBinR 2 false false a b out
abbrev FoldNeq (a b out : Term) : Form := FoldBinR 3 false true a b out
abbrev FoldLt (a b out : Term) : Form := FoldBinR 4 true false a b out
abbrev FoldGe (a b out : Term) : Form := FoldBinR 5 true true a b out

theorem foldBinR_boundIn (k : Nat) (isLt negPol : Bool) (a b out : Term) : AllBoundIn 800 906 (FoldBinR k isLt negPol a b out) :=
  allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
          (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))))
    (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _))) (allBoundIn_eq _ _ _ _))

theorem foldBinR_subst {z : Nat} (hz0 : z ≠ fb0) (hz1 : z ≠ fb1) (k : Nat) (isLt negPol : Bool) (a b out s : Term) :
    (FoldBinR k isLt negPol a b out).subst z s = FoldBinR k isLt negPol (a.subst z s) (b.subst z s) (out.subst z s) := by
  simp only [FoldBinR, form_subst_or, form_subst_and, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1),
    Form.subst, isConstF_subst hz0, tagT_subst, Code.pairT_subst, relForm_subst, polTrue_subst, polFalse_subst,
    Term.subst, Ne.symm hz0, Ne.symm hz1, ↓reduceIte]

theorem foldBinR_freeVars (k : Nat) (isLt negPol : Bool) (a b out : Term) (z : Nat) (hz : z ∈ (FoldBinR k isLt negPol a b out).freeVars) :
    z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ out.vars := by
  simp only [FoldBinR, Form.or, Form.and, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq,
    List.mem_append, tagT_vars, pairT_vars, relForm_freeVars, polTrue_vars, polFalse_vars, Term.vars, List.mem_singleton, or_false] at hz
  rcases hz with h1 | h2
  · rcases h1.1.1 with (ha | rfl) | (hb | rfl) | ((rfl | rfl) | ho) | ((rfl | rfl) | ho)
    · exact Or.inl ha
    · exact absurd rfl h1.2
    · exact Or.inr (Or.inl hb)
    · exact absurd rfl h1.1.2
    · exact absurd rfl h1.2
    · exact absurd rfl h1.1.2
    · exact Or.inr (Or.inr ho)
    · exact absurd rfl h1.2
    · exact absurd rfl h1.1.2
    · exact Or.inr (Or.inr ho)
  · rcases h2 with (hca | hcb) | (ho | ha | hb)
    · exact Or.inl (isConstF_freeVars a z hca)
    · exact Or.inr (Or.inl (isConstF_freeVars b z hcb))
    · exact Or.inr (Or.inr ho)
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)

theorem allFreeBelow_foldBinR {N : Nat} (k : Nat) (isLt negPol : Bool) {a b out : Term}
    (ha : TermBelow N a) (hb : TermBelow N b) (ho : TermBelow N out) : AllFreeBelow N (FoldBinR k isLt negPol a b out) :=
  fun z hz => by rcases foldBinR_freeVars k isLt negPol a b out z hz with h | h | h; exact ha z h; exact hb z h; exact ho z h

theorem valid_pure_foldBinR {bound : List Nat} (k : Nat) (isLt negPol : Bool) {a b out : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) (ho : ∀ x ∈ out.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (FoldBinR k isLt negPol a b out)) :=
  ⟨foldBinR_boundIn k isLt negPol a b out, fun z hz => by
    rcases foldBinR_freeVars k isLt negPol a b out z hz with h | h | h; exact ha z h; exact hb z h; exact ho z h⟩

theorem foldBinR_const_pos {Γ : List Form} (k : Nat) (isLt negPol : Bool) {m n : Term}
    (hm : TermBelow 800 m) (hn : TermBelow 800 n) (hr : Prov Γ (relForm isLt m n)) :
    Prov Γ (FoldBinR k isLt negPol (constF m) (constF n) (polTrue negPol)) := by
  refine orIL (exI_b fb0 m _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))) hm ?_)
  simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, form_subst_or, Form.subst, tagT_subst,
    relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte, show fb1 ≠ fb0 by omega,
    term_subst_of_not_free m fb0 m (termBelow_not_mem hm (by omega)), term_subst_of_not_free n fb0 m (termBelow_not_mem hn (by omega))]
  refine exI_b fb1 n _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _))))) hn ?_
  simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free m fb1 n (termBelow_not_mem hm (by omega)), term_subst_of_not_free n fb1 n (termBelow_not_mem hn (by omega))]
  exact andI (eqRefl _) (andI (eqRefl _) (orIL (andI hr (eqRefl _))))

theorem foldBinR_const_neg {Γ : List Form} (k : Nat) (isLt negPol : Bool) {m n : Term}
    (hm : TermBelow 800 m) (hn : TermBelow 800 n) (hr : Prov Γ (.neg (relForm isLt m n))) :
    Prov Γ (FoldBinR k isLt negPol (constF m) (constF n) (polFalse negPol)) := by
  refine orIL (exI_b fb0 m _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
        (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))) hm ?_)
  simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, form_subst_or, Form.subst, tagT_subst,
    relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte, show fb1 ≠ fb0 by omega,
    term_subst_of_not_free m fb0 m (termBelow_not_mem hm (by omega)), term_subst_of_not_free n fb0 m (termBelow_not_mem hn (by omega))]
  refine exI_b fb1 n _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _))))) hn ?_
  simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free m fb1 n (termBelow_not_mem hm (by omega)), term_subst_of_not_free n fb1 n (termBelow_not_mem hn (by omega))]
  exact andI (eqRefl _) (andI (eqRefl _) (orIR (andI hr (eqRefl _))))

theorem foldBinR_nonconst {Γ : List Form} (k : Nat) (isLt negPol : Bool) {a b : Term}
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) :
    Prov Γ (FoldBinR k isLt negPol a b (tagT k (pairT a b))) :=
  orIR (andI hnc (eqRefl _))

theorem foldBinR_const_pos_inv {Γ : List Form} (k : Nat) (isLt negPol : Bool) {m n out : Term}
    (hm : TermBelow 800 m) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hr : Prov Γ (relForm isLt m n)) (hf : Prov Γ (FoldBinR k isLt negPol (constF m) (constF n) out)) :
    Prov Γ (.eq out (polTrue negPol)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (relForm isLt (.var 0) (.var 1))
      (.imp (FoldBinR k isLt negPol (constF (.var 0)) (constF (.var 1)) (.var 2)) (.eq (.var 2) (polTrue negPol))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 800 _ := ctxFreeBelow_cons
      (fun z hz => by rcases (relForm_freeVars isLt (.var 0) (.var 1) z).mp hz with h | h <;> (simp [Term.vars] at h; omega))
      (ctxFreeBelow_nil 800)
    refine orE2_head ?_ ?_
    · refine exE2_high_head fb0 fb1 (by omega) (by omega) hΓ3 (allFreeBelow_eq (tbV8 2) (termBelow_polTrue 800 negPol)) ?_
      refine orE (andER (andER assumeHead)) (andER assumeHead) ?_
      exact botE (negE (andEL assumeHead)
        (relForm_congr isLt (tag_inj (andEL (weakHead assumeHead))) (tag_inj (andEL (andER (weakHead assumeHead)))) (weakHead (weakHead assumeHead))))
    · exact botE (negE (andEL assumeHead) (andI (isConstF_of_constF (tbV8 0)) (isConstF_of_constF (tbV8 1))))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (relForm_boundIn _ _ _ _ _) (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_eq _ _ _ _))) hm hn ho
  simp only [Form.subst, relForm_subst, polTrue_subst, tagT_subst,
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free m 907 n (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 908 out (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free n 908 out (termBelow_not_mem hn (by omega))] at hi
  exact impE (impE hi hr) hf

theorem foldBinR_const_neg_inv {Γ : List Form} (k : Nat) (isLt negPol : Bool) {m n out : Term}
    (hm : TermBelow 800 m) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hr : Prov Γ (.neg (relForm isLt m n))) (hf : Prov Γ (FoldBinR k isLt negPol (constF m) (constF n) out)) :
    Prov Γ (.eq out (polFalse negPol)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (.neg (relForm isLt (.var 0) (.var 1)))
      (.imp (FoldBinR k isLt negPol (constF (.var 0)) (constF (.var 1)) (.var 2)) (.eq (.var 2) (polFalse negPol))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 800 _ := ctxFreeBelow_cons
      (allFreeBelow_neg (fun z hz => by rcases (relForm_freeVars isLt (.var 0) (.var 1) z).mp hz with h | h <;> (simp [Term.vars] at h; omega)))
      (ctxFreeBelow_nil 800)
    refine orE2_head ?_ ?_
    · refine exE2_high_head fb0 fb1 (by omega) (by omega) hΓ3 (allFreeBelow_eq (tbV8 2) (termBelow_polFalse 800 negPol)) ?_
      refine orE (andER (andER assumeHead)) ?_ (andER assumeHead)
      exact botE (negE (weakHead (weakHead assumeHead))
        (relForm_congr isLt (eqSymm (tag_inj (andEL (weakHead assumeHead)))) (eqSymm (tag_inj (andEL (andER (weakHead assumeHead))))) (andEL assumeHead)))
    · exact botE (negE (andEL assumeHead) (andI (isConstF_of_constF (tbV8 0)) (isConstF_of_constF (tbV8 1))))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_eq _ _ _ _))) hm hn ho
  simp only [Form.subst, relForm_subst, polFalse_subst, tagT_subst,
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free m 907 n (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 908 out (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free n 908 out (termBelow_not_mem hn (by omega))] at hi
  exact impE (impE hi hr) hf

theorem foldBinR_nonconst_inv {Γ : List Form} (k : Nat) (isLt negPol : Bool) {a b out : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (hf : Prov Γ (FoldBinR k isLt negPol a b out)) :
    Prov Γ (.eq out (tagT k (pairT a b))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (.neg (.and (IsConstF (.var 0)) (IsConstF (.var 1))))
      (.imp (FoldBinR k isLt negPol (.var 0) (.var 1) (.var 2)) (.eq (.var 2) (tagT k (pairT (.var 0) (.var 1))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_and
      (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 3)
    refine orE2_head ?_ (andER assumeHead)
    refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
          (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))
      hΓ3 (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))))
      (allFreeBelow_or_left (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) ?_
    simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
      show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega,
      show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
    exact botE (negE (weakHead assumeHead) (andI
      (isConstF_congr (termBelow_constF (tbV8 10)) (tbV8 0) (eqSymm (andEL assumeHead)) (isConstF_of_constF (tbV8 10)))
      (isConstF_congr (termBelow_constF (tbV8 11)) (tbV8 1) (eqSymm (andEL (andER assumeHead))) (isConstF_of_constF (tbV8 11)))))
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
      (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_eq _ _ _ _))) ha hb ho
  simp only [Form.subst, form_subst_and,
    isConstF_subst (z := 0) (by omega), isConstF_subst (z := 1) (by omega), isConstF_subst (z := 2) (by omega),
    isConstF_subst (z := 906) (by omega), isConstF_subst (z := 907) (by omega), isConstF_subst (z := 908) (by omega),
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega),
    tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 out (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE hi hnc) hf

theorem foldBinR_congr {Γ : List Form} (k : Nat) (isLt negPol : Bool) {a1 b1 o1 a2 b2 o2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ho1 : TermBelow 800 o1)
    (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2) (ho2 : TermBelow 800 o2)
    (hea : Prov Γ (.eq a1 a2)) (heb : Prov Γ (.eq b1 b2)) (heo : Prov Γ (.eq o1 o2))
    (hf : Prov Γ (FoldBinR k isLt negPol a1 b1 o1)) : Prov Γ (FoldBinR k isLt negPol a2 b2 o2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (.eq (.var 0) (.var 3)) (.imp (.eq (.var 1) (.var 4)) (.imp (.eq (.var 2) (.var 5))
        (.imp (FoldBinR k isLt negPol (.var 0) (.var 1) (.var 2)) (FoldBinR k isLt negPol (.var 3) (.var 4) (.var 5)))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
      (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))))
    have hΓ6 : CtxFreeBelow 6 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 5) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 4) (by omega)))
        (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 6)))
    refine orE2_head ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
          (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
            (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))
        hΓ6 (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega)))
        (allFreeBelow_or_left (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) ?_
      simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
        show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      refine orIL (exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
          (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
            (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))) (tbV8 10) ?_)
      simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
        show fb1 ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega, show (4 : Nat) ≠ fb0 by omega, show (5 : Nat) ≠ fb0 by omega]
      refine exI_b fb1 (.var 11) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
        (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
          (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _))))) (tbV8 11) ?_
      simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ fb1 by omega, show (4 : Nat) ≠ fb1 by omega, show (5 : Nat) ≠ fb1 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact andI (eqTrans (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andEL assumeHead))
        (andI (eqTrans (eqSymm (weakHead (weakHead assumeHead))) (andEL (andER assumeHead)))
          (orE (andER (andER assumeHead))
            (orIL (andI (andEL assumeHead) (eqTrans (eqSymm (weakHead (weakHead assumeHead))) (andER assumeHead))))
            (orIR (andI (andEL assumeHead) (eqTrans (eqSymm (weakHead (weakHead assumeHead))) (andER assumeHead))))))
    · refine orIR (andI (negI (negE (andEL (weakHead assumeHead)) (andI
          (isConstF_congr (tbV8 3) (tbV8 0) (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
          (isConstF_congr (tbV8 4) (tbV8 1) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead)))))
        (eqTrans (eqSymm (weakHead assumeHead))
          (eqTrans (andER assumeHead) (tag_congr k (pair_congr (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)))))))
  have hi := inst012345 (Γ := Γ) hClosed
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _)
      (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))))) ha1 hb1 ho1 ha2 hb2 ho2
  simp only [Form.subst,
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega),
    foldBinR_subst (z := 3) (by omega) (by omega), foldBinR_subst (z := 4) (by omega) (by omega), foldBinR_subst (z := 5) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega),
    foldBinR_subst (z := 909) (by omega) (by omega), foldBinR_subst (z := 910) (by omega) (by omega), foldBinR_subst (z := 911) (by omega) (by omega),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
    term_subst_of_not_free a1 907 b1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a1 908 o1 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free a1 909 a2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a1 910 b2 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free a1 911 o2 (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free b1 908 o1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b1 909 a2 (termBelow_not_mem hb1 (by omega)),
    term_subst_of_not_free b1 910 b2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b1 911 o2 (termBelow_not_mem hb1 (by omega)),
    term_subst_of_not_free o1 909 a2 (termBelow_not_mem ho1 (by omega)), term_subst_of_not_free o1 910 b2 (termBelow_not_mem ho1 (by omega)),
    term_subst_of_not_free o1 911 o2 (termBelow_not_mem ho1 (by omega)),
    term_subst_of_not_free a2 910 b2 (termBelow_not_mem ha2 (by omega)), term_subst_of_not_free a2 911 o2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b2 911 o2 (termBelow_not_mem hb2 (by omega))] at hi
  exact impE (impE (impE (impE hi hea) heb) heo) hf

theorem foldBinR_total {Γ : List Form} (k : Nat) (isLt negPol : Bool) {a b : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (.ex fb2 (FoldBinR k isLt negPol a b (.var fb2))) := by
  have hClosed : Derives (.all 0 (.all 1 (.ex fb2 (FoldBinR k isLt negPol (.var 0) (.var 1) (.var fb2))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (orE (em (.and (IsConstF (.var 0)) (IsConstF (.var 1)))) ?_ ?_))
    · have hGoal : AllFreeBelow 2 (.ex fb2 (FoldBinR k isLt negPol (.var 0) (.var 1) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          rcases foldBinR_freeVars k isLt negPol (.var 0) (.var 1) (.var fb2) z hz with h | h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h
      refine exE1_low fb0 10 (andEL assumeHead) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 2))
        hGoal (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega] at hCtx11 ⊢
      refine exE1_low fb0 11 (andER (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        hCtx11 (allFreeBelow_mono (by omega) hGoal) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))) fun _ => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
      refine orE (em (relForm isLt (.var 10) (.var 11))) ?_ ?_
      · refine exI_b fb2 (polTrue negPol) _ (foldBinR_boundIn k isLt negPol _ _ _) (termBelow_polTrue 800 negPol) ?_
        simp only [foldBinR_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega]
        exact foldBinR_congr k isLt negPol (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (termBelow_polTrue 800 negPol)
          (tbV8 0) (tbV8 1) (termBelow_polTrue 800 negPol) (eqSymm (weakHead (weakHead assumeHead))) (eqSymm (weakHead assumeHead)) (eqRefl _)
          (foldBinR_const_pos k isLt negPol (tbV8 10) (tbV8 11) assumeHead)
      · refine exI_b fb2 (polFalse negPol) _ (foldBinR_boundIn k isLt negPol _ _ _) (termBelow_polFalse 800 negPol) ?_
        simp only [foldBinR_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega]
        exact foldBinR_congr k isLt negPol (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (termBelow_polFalse 800 negPol)
          (tbV8 0) (tbV8 1) (termBelow_polFalse 800 negPol) (eqSymm (weakHead (weakHead assumeHead))) (eqSymm (weakHead assumeHead)) (eqRefl _)
          (foldBinR_const_neg k isLt negPol (tbV8 10) (tbV8 11) assumeHead)
    · refine exI_b fb2 (tagT k (pairT (.var 0) (.var 1))) _ (foldBinR_boundIn k isLt negPol _ _ _)
        (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) ?_
      simp only [foldBinR_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega]
      exact foldBinR_nonconst k isLt negPol assumeHead
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_ex (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _)) ha hb
  simp only [form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega),
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega),
    Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega))] at hi
  exact hi

theorem foldBinR_unique {Γ : List Form} (k : Nat) (isLt negPol : Bool) {a b o1 o2 : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (FoldBinR k isLt negPol a b o1)) (h2 : Prov Γ (FoldBinR k isLt negPol a b o2)) : Prov Γ (.eq o1 o2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (FoldBinR k isLt negPol (.var 0) (.var 1) (.var 2))
      (.imp (FoldBinR k isLt negPol (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 4))
    refine orE (em (.and (IsConstF (.var 0)) (IsConstF (.var 1)))) ?_ ?_
    · refine exE1_low fb0 10 (andEL assumeHead) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega)))) hΓ4)
        (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))
        (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega] at hCtx11 ⊢
      refine exE1_low fb0 11 (andER (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        hCtx11 (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))
        (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))) fun _ => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
      refine orE (em (relForm isLt (.var 10) (.var 11))) ?_ ?_
      · exact eqTrans
          (foldBinR_const_pos_inv k isLt negPol (tbV8 10) (tbV8 11) (tbV8 2) assumeHead
            (foldBinR_congr k isLt negPol (tbV8 0) (tbV8 1) (tbV8 2) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 2)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (eqSymm (foldBinR_const_pos_inv k isLt negPol (tbV8 10) (tbV8 11) (tbV8 3) assumeHead
            (foldBinR_congr k isLt negPol (tbV8 0) (tbV8 1) (tbV8 3) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 3)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      · exact eqTrans
          (foldBinR_const_neg_inv k isLt negPol (tbV8 10) (tbV8 11) (tbV8 2) assumeHead
            (foldBinR_congr k isLt negPol (tbV8 0) (tbV8 1) (tbV8 2) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 2)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (eqSymm (foldBinR_const_neg_inv k isLt negPol (tbV8 10) (tbV8 11) (tbV8 3) assumeHead
            (foldBinR_congr k isLt negPol (tbV8 0) (tbV8 1) (tbV8 3) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 3)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    · exact eqTrans (foldBinR_nonconst_inv k isLt negPol (tbV8 0) (tbV8 1) (tbV8 2) assumeHead (weakHead (weakHead assumeHead)))
        (eqSymm (foldBinR_nonconst_inv k isLt negPol (tbV8 0) (tbV8 1) (tbV8 3) assumeHead (weakHead assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_eq _ _ _ _))) ha hb ho1 ho2
  simp only [Form.subst,
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega),
    foldBinR_subst (z := 2) (by omega) (by omega), foldBinR_subst (z := 3) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega),
    foldBinR_subst (z := 908) (by omega) (by omega), foldBinR_subst (z := 909) (by omega) (by omega), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 o1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 o2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 908 o1 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 o2 (termBelow_not_mem hb (by omega)), term_subst_of_not_free o1 909 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ## 2. Well-Formedness (`TermOk`, `FormOk`) and Closed Inversion -/

/-- `TermOk vs t`: `t` is a folded `TermF` whose free variables all lie in `vs`. -/
def termOkBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (.var hv0) (constF (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (varF (.var hv1)))))
        (.pure (MemL (.var hv1) (.var hv0))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (succF (.var hv1)))))
        (.and (.pure (.neg (IsConstF (.var hv1)))) (.req (pairT (.var hv0) (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (addF (.var hv1) (.var hv2)))))
        (.and (.pure (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))))
        (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2)))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (mulF (.var hv1) (.var hv2)))))
        (.and (.pure (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))))
        (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2))))))))))))

theorem termOkBody_valid : termOkBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))))⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 (valid_term_var (Or.inr (by simp))))),
       valid_pure_horn memLBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 2 (valid_term_var (Or.inr (by simp))))),
       ⟨valid_pure_neg (valid_pure_isConstF (valid_term_var (Or.inr (by simp)))),
        valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 3 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_pure_neg (valid_pure_and (valid_pure_isConstF (valid_term_var (Or.inr (by simp)))) (valid_pure_isConstF (valid_term_var (Or.inr (by simp))))),
        ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
         valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_pure_neg (valid_pure_and (valid_pure_isConstF (valid_term_var (Or.inr (by simp)))) (valid_pure_isConstF (valid_term_var (Or.inr (by simp))))),
        ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
         valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def TermOk (vs t : Term) : Form := hornDerivable termOkBody (pairT vs t)

theorem termOk_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (vs t s : Term) :
    (TermOk vs t).subst z s = TermOk (vs.subst z s) (t.subst z s) := by
  simp only [TermOk, horn_subst termOkBody_valid hz, Code.pairT_subst]
theorem termOk_boundIn (vs t : Term) : AllBoundIn 800 906 (TermOk vs t) := hornDerivable_boundIn termOkBody_valid _
theorem termOk_congr {Γ : List Form} {v1 t1 v2 t2 : Term}
    (hu1 : TermBelow 800 v1) (ht1 : TermBelow 800 t1) (hu2 : TermBelow 800 v2) (ht2 : TermBelow 800 t2)
    (h1 : Prov Γ (.eq v1 v2)) (h2 : Prov Γ (.eq t1 t2)) (h : Prov Γ (TermOk v1 t1)) : Prov Γ (TermOk v2 t2) :=
  hornDerivable_congr termOkBody_valid (termBelow_pairT hu1 ht1) (termBelow_pairT hu2 ht2) (pair_congr h1 h2) h

theorem termOk_eval_subst (u : Term) :
    (termOkBody.eval (hornDerivable termOkBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.eq u (pairT (.var hv0) (constF (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq u (pairT (.var hv0) (varF (.var hv1)))) (MemL (.var hv1) (.var hv0)))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq u (pairT (.var hv0) (succF (.var hv1)))) (.and (.neg (IsConstF (.var hv1))) (TermOk (.var hv0) (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (addF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (mulF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold termOkBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hornV) (Or.inl (by omega)), isConstF_subst (z := hornV) (by omega),
    horn_subst termOkBody_valid (x := hornV) (Or.inl (by omega)), TermOk, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]

theorem termOk_const {Γ : List Form} {vs n : Term} (hvs : TermBelow 800 vs) (hn : TermBelow 800 n) :
    Prov Γ (TermOk vs (constF n)) := by
  refine horn_intro termOkBody_valid (termBelow_pairT hvs (termBelow_constF hn)) ?_
  rw [termOk_eval_subst]; refine orIL ?_
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)), term_subst_of_not_free n hv0 vs (termBelow_not_mem hn (by omega))]
  refine exI_b hv1 n _ (allBoundIn_eq _ _ _ _) hn ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv1 n (termBelow_not_mem hvs (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega))]
  exact eqRefl _

theorem termOk_var {Γ : List Form} {vs x : Term} (hvs : TermBelow 800 vs) (hx : TermBelow 800 x)
    (hm : Prov Γ (MemL x vs)) : Prov Γ (TermOk vs (varF x)) := by
  refine horn_intro termOkBody_valid (termBelow_pairT hvs (termBelow_varF hx)) ?_
  rw [termOk_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (memL_boundIn _ _))) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    memL_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)), term_subst_of_not_free x hv0 vs (termBelow_not_mem hx (by omega))]
  refine exI_b hv1 x _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (memL_boundIn _ _)) hx ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv1 x (termBelow_not_mem hvs (by omega)), term_subst_of_not_free x hv1 x (termBelow_not_mem hx (by omega))]
  exact andI (eqRefl _) hm

theorem termOk_succ {Γ : List Form} {vs a : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a)
    (hnc : Prov Γ (.neg (IsConstF a))) (hok : Prov Γ (TermOk vs a)) : Prov Γ (TermOk vs (succF a)) := by
  refine horn_intro termOkBody_valid (termBelow_pairT hvs (termBelow_succF ha)) ?_
  rw [termOk_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_neg (isConstF_boundIn _)) (termOk_boundIn _ _)))) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isConstF_subst (z := hv0) (by omega), termOk_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv0 vs (termBelow_not_mem ha (by omega))]
  refine exI_b hv1 a _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (isConstF_boundIn _)) (termOk_boundIn _ _))) ha ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isConstF_subst (z := hv1) (by omega),
    termOk_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv1 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) (andI hnc hok)

theorem termOk_add {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) :
    Prov Γ (TermOk vs (addF a b)) := by
  refine horn_intro termOkBody_valid (termBelow_pairT hvs (termBelow_addF ha hb)) ?_
  rw [termOk_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
      (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _)))))) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, isConstF_subst (z := hv0) (by omega), termOk_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free a hv0 vs (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 vs (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _))) (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _))))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isConstF_subst (z := hv1) (by omega), termOk_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free vs hv1 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv2 b _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
    (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _)))) hb ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isConstF_subst (z := hv2) (by omega),
    termOk_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv2 b (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI hnc (andI h1 h2))

theorem termOk_mul {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) :
    Prov Γ (TermOk vs (mulF a b)) := by
  refine horn_intro termOkBody_valid (termBelow_pairT hvs (termBelow_mulF ha hb)) ?_
  rw [termOk_eval_subst]; refine orIR (orIR (orIR (orIR ?_)))
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
      (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _)))))) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, isConstF_subst (z := hv0) (by omega), termOk_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free a hv0 vs (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 vs (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _))) (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _))))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isConstF_subst (z := hv1) (by omega), termOk_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free vs hv1 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv2 b _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
    (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _)))) hb ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isConstF_subst (z := hv2) (by omega),
    termOk_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv2 b (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI hnc (andI h1 h2))

theorem foldSucc_termOk {Γ : List Form} {vs a out : Term}
    (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (hok : Prov Γ (TermOk vs a)) (hf : Prov Γ (FoldSucc a out)) : Prov Γ (TermOk vs out) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (TermOk (.var 0) (.var 1)) (.imp (FoldSucc (.var 1) (.var 2)) (TermOk (.var 0) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons
      (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 3)
    refine orE2_head ?_ ?_
    · refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))
        hΓ3 (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))))
        (allFreeBelow_or_left (allFreeBelow_foldSucc (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega]
      exact termOk_congr (tbV8 0) (termBelow_constF (termBelow_succ (tbV8 10))) (tbV8 0) (tbV8 2)
        (eqRefl _) (eqSymm (andER assumeHead)) (termOk_const (tbV8 0) (termBelow_succ (tbV8 10)))
    · exact termOk_congr (tbV8 0) (termBelow_succF (tbV8 1)) (tbV8 0) (tbV8 2)
        (eqRefl _) (eqSymm (andER assumeHead)) (termOk_succ (tbV8 0) (tbV8 1) (andEL assumeHead) (weakHead assumeHead))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (foldSucc_boundIn _ _) (termOk_boundIn _ _))) hvs ha ho
  simp only [Form.subst,
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)),
    foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega), foldSucc_subst (z := 2) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega), foldSucc_subst (z := 908) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 908 out (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free a 908 out (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hok) hf

theorem foldAdd_termOk {Γ : List Form} {vs a b out : Term}
    (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) (hf : Prov Γ (FoldAdd a b out)) : Prov Γ (TermOk vs out) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (TermOk (.var 0) (.var 1)) (.imp (TermOk (.var 0) (.var 2))
      (.imp (FoldAdd (.var 1) (.var 2) (.var 3)) (TermOk (.var 0) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 4))
    refine orE2_head ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hΓ4 (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))))
        (allFreeBelow_or_left (allFreeBelow_foldBinT 3 false (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega,
        show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact termOk_congr (tbV8 0) (termBelow_constF (termBelow_add (tbV8 10) (tbV8 11))) (tbV8 0) (tbV8 3)
        (eqRefl _) (eqSymm (andER (andER assumeHead))) (termOk_const (tbV8 0) (termBelow_add (tbV8 10) (tbV8 11)))
    · exact termOk_congr (tbV8 0) (termBelow_addF (tbV8 1) (tbV8 2)) (tbV8 0) (tbV8 3)
        (eqRefl _) (eqSymm (andER assumeHead)) (termOk_add (tbV8 0) (tbV8 1) (tbV8 2) (andEL assumeHead) (weakHead (weakHead assumeHead)) (weakHead assumeHead))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (foldBinT_boundIn 3 false _ _ _) (termOk_boundIn _ _)))) hvs ha hb ho
  simp only [Form.subst,
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)), termOk_subst (z := 3) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)), termOk_subst (z := 909) (Or.inr (by omega)),
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega), foldBinT_subst (z := 2) (by omega) (by omega), foldBinT_subst (z := 3) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega), foldBinT_subst (z := 909) (by omega) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free vs 908 b (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 909 out (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 909 out (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE hi h1) h2) hf

theorem foldMul_termOk {Γ : List Form} {vs a b out : Term}
    (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) (hf : Prov Γ (FoldMul a b out)) : Prov Γ (TermOk vs out) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (TermOk (.var 0) (.var 1)) (.imp (TermOk (.var 0) (.var 2))
      (.imp (FoldMul (.var 1) (.var 2) (.var 3)) (TermOk (.var 0) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 4))
    refine orE2_head ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hΓ4 (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))))
        (allFreeBelow_or_left (allFreeBelow_foldBinT 4 true (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega,
        show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact termOk_congr (tbV8 0) (termBelow_constF (termBelow_mul (tbV8 10) (tbV8 11))) (tbV8 0) (tbV8 3)
        (eqRefl _) (eqSymm (andER (andER assumeHead))) (termOk_const (tbV8 0) (termBelow_mul (tbV8 10) (tbV8 11)))
    · exact termOk_congr (tbV8 0) (termBelow_mulF (tbV8 1) (tbV8 2)) (tbV8 0) (tbV8 3)
        (eqRefl _) (eqSymm (andER assumeHead)) (termOk_mul (tbV8 0) (tbV8 1) (tbV8 2) (andEL assumeHead) (weakHead (weakHead assumeHead)) (weakHead assumeHead))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (foldBinT_boundIn 4 true _ _ _) (termOk_boundIn _ _)))) hvs ha hb ho
  simp only [Form.subst,
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)), termOk_subst (z := 3) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)), termOk_subst (z := 909) (Or.inr (by omega)),
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega), foldBinT_subst (z := 2) (by omega) (by omega), foldBinT_subst (z := 3) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega), foldBinT_subst (z := 909) (by omega) (by omega),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free vs 908 b (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 909 out (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 909 out (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE hi h1) h2) hf

theorem termOk_mono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (TermOk (.var 0) (.var 1)) (.imp (SubL (.var 0) (.var 2)) (TermOk (.var 2) (.var 1))))))) := by
  let Q : Form := .all 705 (.imp (SubL (.var 0) (.var 705)) (TermOk (.var 705) (.var 1)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h
    · omega
    · have := subL_boundIn (.var 0) (.var 705) 795 h; omega
    · have := termOk_boundIn (.var 705) (.var 1) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with hs | ht
    · rcases subL_freeVars (.var 0) (.var 705) z hs with h | h
      · simp [Term.vars] at h; exact Or.inr (by omega)
      · simp [Term.vars] at h; exact Or.inl h
    · have h1 := (pairT_vars (.var 705) (.var 1) z).mp (hornDerivable_freeVars termOkBody_valid _ z ht)
      simp only [Term.vars, List.mem_singleton] at h1
      rcases h1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega)
  have hQ2AtEq : ∀ v t, TermBelow 700 v → TermBelow 700 t →
      Q2At Q v t = .all 705 (.imp (SubL v (.var 705)) (TermOk (.var 705) t)) := fun v t hv ht => by
    simp only [Q2At, Q, Form.subst,
      subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
      subL_subst (z := 700) (by omega) (Or.inl (by omega)), subL_subst (z := 701) (by omega) (Or.inl (by omega)),
      termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)),
      termOk_subst (z := 700) (Or.inl (by omega)), termOk_subst (z := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free v 701 t (termBelow_not_mem hv (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.imp (TermOk (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed termOkBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval termOkBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((termOkBody.eval (fun u => .and (hornDerivable termOkBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (.var hv0) (constF (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (varF (.var hv1)))) (MemL (.var hv1) (.var hv0)))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (succF (.var hv1))))
              (.and (.neg (IsConstF (.var hv1))) (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (addF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
              (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (mulF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
              (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold termOkBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hornV) (Or.inl (by omega)), isConstF_subst (z := hornV) (by omega),
        horn_subst termOkBody_valid (x := hornV) (Or.inl (by omega)), TermOk, hPAtSub (show hornV ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_ ?_ ?_
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_constF (tbV7 11)) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_constF (tbV7 11))]
      exact allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (termOk_const (tbV8 705) (tbV8 11)))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (memL_boundIn _ _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hv0) (Or.inl (by omega)),
        memL_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_varF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      exact termOk_var (tbV8 705) (tbV8 11) (subL_mem (tbV8 11) (tbV8 10) (tbV8 705) assumeHead (andER (weakHead assumeHead)))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_succF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_succF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      exact termOk_succ (tbV8 705) (tbV8 11) (andEL (andER (weakHead assumeHead))) (impE (allE_self 705 _ (weakHead hIH)) assumeHead)
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER (andER assumeHead))))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_addF (tbV7 11) (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_addF (tbV7 11) (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact termOk_add (tbV8 705) (tbV8 11) (tbV8 12) (andEL (andER (weakHead assumeHead)))
        (impE (allE_self 705 _ (weakHead hIH1)) assumeHead) (impE (allE_self 705 _ (weakHead hIH2)) assumeHead)
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER (andER assumeHead))))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_mulF (tbV7 11) (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_mulF (tbV7 11) (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact termOk_mul (tbV8 705) (tbV8 11) (tbV8 12) (andEL (andER (weakHead assumeHead)))
        (impE (allE_self 705 _ (weakHead hIH1)) assumeHead) (impE (allE_self 705 _ (weakHead hIH2)) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [SubL (.var 0) (.var 2), TermOk (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (termOk_boundIn _ _)) (tbV8 2)) hQ
  simp only [Form.subst, subL_subst (z := 705) (by omega) (Or.inl (by omega)), termOk_subst (z := 705) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  exact impE h2 assumeHead

theorem termOk_mono {Γ : List Form} {vs1 vs2 t : Term}
    (hu1 : TermBelow 800 vs1) (hu2 : TermBelow 800 vs2) (ht : TermBelow 800 t)
    (hok : Prov Γ (TermOk vs1 t)) (hsub : Prov Γ (SubL vs1 vs2)) : Prov Γ (TermOk vs2 t) := by
  have hi := inst012 (Γ := Γ) termOk_mono_closed (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (subL_boundIn _ _) (termOk_boundIn _ _))) hu1 ht hu2
  simp only [Form.subst,
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)),
    subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)), subL_subst (z := 2) (by omega) (Or.inl (by omega)),
    subL_subst (z := 906) (by omega) (Or.inr (by omega)), subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free vs1 907 t (termBelow_not_mem hu1 (by omega)),
    term_subst_of_not_free vs1 908 vs2 (termBelow_not_mem hu1 (by omega)),
    term_subst_of_not_free t 908 vs2 (termBelow_not_mem ht (by omega))] at hi
  exact impE (impE hi hok) hsub

/-- Every closed well-formed folded term (`TermOk nilL t`) is a constant (`IsConstF t`). -/
theorem termOk_nil_isConst_closed : Derives (.all 0 (.imp (TermOk nilL (.var 0)) (IsConstF (.var 0)))) := by
  let Q : Form := .imp (.eq (.var 0) nilL) (IsConstF (.var 1))
  have hBQ : AllBoundIn 702 906 Q := allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h; exact h; have := isConstF_boundIn (.var 1) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_imp (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_zero 2))
    (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega)))
  have hQ2AtEq : ∀ v t, TermBelow 700 v → TermBelow 700 t → Q2At Q v t = .imp (.eq v nilL) (IsConstF t) := fun v t hv ht => by
    simp only [Q2At, Q, Form.subst,
      isConstF_subst (z := 0) (by omega), isConstF_subst (z := 1) (by omega),
      isConstF_subst (z := 700) (by omega), isConstF_subst (z := 701) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free v 701 t (termBelow_not_mem hv (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.imp (TermOk (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed termOkBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval termOkBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((termOkBody.eval (fun u => .and (hornDerivable termOkBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (.var hv0) (constF (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (varF (.var hv1)))) (MemL (.var hv1) (.var hv0)))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (succF (.var hv1))))
              (.and (.neg (IsConstF (.var hv1))) (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (addF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
              (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (mulF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
              (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold termOkBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hornV) (Or.inl (by omega)), isConstF_subst (z := hornV) (by omega),
        horn_subst termOkBody_valid (x := hornV) (Or.inl (by omega)), TermOk, hPAtSub (show hornV ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_ ?_ ?_
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_constF (tbV7 11)) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_constF (tbV7 11))]
      exact impI (isConstF_of_constF (tbV8 11))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (memL_boundIn _ _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hv0) (Or.inl (by omega)),
        memL_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_varF (tbV7 11))]
      exact impI (botE (negE (memL_not_nil (tbV8 11))
        (memL_congr (tbV8 11) (tbV8 10) (tbV8 11) (termBelow_zero 800) (eqRefl _) assumeHead (andER (weakHead assumeHead)))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_succF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_succF (tbV7 11))]
      exact impI (botE (negE (andEL (andER (weakHead assumeHead))) (impE (weakHead hIH) assumeHead)))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER (andER assumeHead))))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_addF (tbV7 11) (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_addF (tbV7 11) (tbV7 12))]
      exact impI (botE (negE (andEL (andER (weakHead assumeHead))) (andI (impE (weakHead hIH1) assumeHead) (impE (weakHead hIH2) assumeHead))))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER (andER assumeHead))))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_mulF (tbV7 11) (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_mulF (tbV7 11) (tbV7 12))]
      exact impI (botE (negE (andEL (andER (weakHead assumeHead))) (andI (impE (weakHead hIH1) assumeHead) (impE (weakHead hIH2) assumeHead))))
  refine allI 0 (freshInCtx_nil _) (impI ?_)
  have hi := inst01 (Γ := [TermOk nilL (.var 0)]) hInd (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (isConstF_boundIn _)))
    (termBelow_zero 800) (tbV8 0)
  simp only [Q, Form.subst, termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)),
    isConstF_subst (z := 0) (by omega), isConstF_subst (z := 1) (by omega),
    isConstF_subst (z := 906) (by omega), isConstF_subst (z := 907) (by omega), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega] at hi
  exact impE (impE hi assumeHead) (eqRefl _)

theorem termOk_nil_isConst {Γ : List Form} {t : Term} (ht : TermBelow 800 t)
    (hok : Prov Γ (TermOk nilL t)) : Prov Γ (IsConstF t) := by
  have hi := inst0 (Γ := Γ) termOk_nil_isConst_closed (allBoundIn_imp (termOk_boundIn _ _) (isConstF_boundIn _)) ht
  simp only [Form.subst, termOk_subst (z := 0) (Or.inl (by omega)), isConstF_subst (z := 0) (by omega), Term.subst, ↓reduceIte] at hi
  exact impE hi hok

/-! ### `FormOk` -/

/-- `FormOk vs A`: `A` is a folded NNF `FormF` whose free variables lie in `vs`. -/
def formOkBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pairT (.var hv0) trueF))))
  (.or (.ex hv0 (.pure (.eq (.var hornV) (pairT (.var hv0) falseF))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (eqF (.var hv1) (.var hv2)))))
        (.and (.pure (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))))
        (.and (.pure (TermOk (.var hv0) (.var hv1))) (.pure (TermOk (.var hv0) (.var hv2)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (neqF (.var hv1) (.var hv2)))))
        (.and (.pure (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))))
        (.and (.pure (TermOk (.var hv0) (.var hv1))) (.pure (TermOk (.var hv0) (.var hv2)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (ltF (.var hv1) (.var hv2)))))
        (.and (.pure (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))))
        (.and (.pure (TermOk (.var hv0) (.var hv1))) (.pure (TermOk (.var hv0) (.var hv2)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (geF (.var hv1) (.var hv2)))))
        (.and (.pure (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))))
        (.and (.pure (TermOk (.var hv0) (.var hv1))) (.pure (TermOk (.var hv0) (.var hv2)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (andF (.var hv1) (.var hv2)))))
        (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (orF (.var hv1) (.var hv2)))))
        (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (allF (.var hv1) (.var hv2)))))
        (.req (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (exF (.var hv1) (.var hv2)))))
        (.req (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))))))))))

theorem formOkBody_valid : formOkBody.Valid [] := by
  have hAtom : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))))))
      (.and (.pure (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))))
      (.and (.pure (TermOk (.var hv0) (.var hv1))) (.pure (TermOk (.var hv0) (.var hv2))))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_pure_neg (valid_pure_and (valid_pure_isConstF (valid_term_var (Or.inr (by simp)))) (valid_pure_isConstF (valid_term_var (Or.inr (by simp))))),
        ⟨valid_pure_horn termOkBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
         valid_pure_horn termOkBody_valid (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩⟩⟩⟩
  have hBin : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))))))
      (.and (.req (pairT (.var hv0) (.var hv1))) (.req (pairT (.var hv0) (.var hv2)))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩
  have hQ : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))))))
      (.req (pairT (consL (.var hv1) (.var hv0)) (.var hv2))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       valid_term_pair (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩
  exact ⟨⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 valid_term_zero))⟩,
    ⟨⟨by omega, by omega, by simp, valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 valid_term_zero))⟩,
    ⟨hAtom 2, ⟨hAtom 3, ⟨hAtom 4, ⟨hAtom 5, ⟨hBin 6, ⟨hBin 7, ⟨hQ 8, hQ 9⟩⟩⟩⟩⟩⟩⟩⟩⟩

def FormOk (vs a : Term) : Form := hornDerivable formOkBody (pairT vs a)

theorem formOk_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (vs a s : Term) :
    (FormOk vs a).subst z s = FormOk (vs.subst z s) (a.subst z s) := by
  simp only [FormOk, horn_subst formOkBody_valid hz, Code.pairT_subst]
theorem formOk_boundIn (vs a : Term) : AllBoundIn 800 906 (FormOk vs a) := hornDerivable_boundIn formOkBody_valid _
theorem formOk_congr {Γ : List Form} {v1 a1 v2 a2 : Term}
    (hu1 : TermBelow 800 v1) (ha1 : TermBelow 800 a1) (hu2 : TermBelow 800 v2) (ha2 : TermBelow 800 a2)
    (h1 : Prov Γ (.eq v1 v2)) (h2 : Prov Γ (.eq a1 a2)) (h : Prov Γ (FormOk v1 a1)) : Prov Γ (FormOk v2 a2) :=
  hornDerivable_congr formOkBody_valid (termBelow_pairT hu1 ha1) (termBelow_pairT hu2 ha2) (pair_congr h1 h2) h

theorem formOk_eval_subst (u : Term) :
    (formOkBody.eval (hornDerivable formOkBody)).subst hornV u =
    .or (.ex hv0 (.eq u (pairT (.var hv0) trueF)))
    (.or (.ex hv0 (.eq u (pairT (.var hv0) falseF)))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (eqF (.var hv1) (.var hv2))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (neqF (.var hv1) (.var hv2))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (ltF (.var hv1) (.var hv2))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (geF (.var hv1) (.var hv2))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (andF (.var hv1) (.var hv2)))) (.and (FormOk (.var hv0) (.var hv1)) (FormOk (.var hv0) (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (orF (.var hv1) (.var hv2)))) (.and (FormOk (.var hv0) (.var hv1)) (FormOk (.var hv0) (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (allF (.var hv1) (.var hv2)))) (FormOk (consL (.var hv1) (.var hv0)) (.var hv2))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (.var hv0) (exF (.var hv1) (.var hv2)))) (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold formOkBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst, consT_subst, isConstF_subst (z := hornV) (by omega),
    termOk_subst (z := hornV) (Or.inl (by omega)), horn_subst formOkBody_valid (x := hornV) (Or.inl (by omega)),
    FormOk, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]

theorem formOk_true {Γ : List Form} {vs : Term} (hvs : TermBelow 800 vs) : Prov Γ (FormOk vs trueF) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_trueF 800)) ?_
  rw [formOk_eval_subst]; refine orIL (exI_b hv0 vs _ (allBoundIn_eq _ _ _ _) hvs ?_)
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega))]
  exact eqRefl _

theorem formOk_false {Γ : List Form} {vs : Term} (hvs : TermBelow 800 vs) : Prov Γ (FormOk vs falseF) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_falseF 800)) ?_
  rw [formOk_eval_subst]; refine orIR (orIL (exI_b hv0 vs _ (allBoundIn_eq _ _ _ _) hvs ?_))
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega))]
  exact eqRefl _

private theorem formOk_atom_mk {Γ : List Form} (k : Nat) {vs a b : Term}
    (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT vs (tagT k (pairT a b))) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
      (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) := by
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
      (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _)))))) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, isConstF_subst (z := hv0) (by omega), termOk_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free a hv0 vs (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 vs (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _))) (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _))))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isConstF_subst (z := hv1) (by omega), termOk_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free vs hv1 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv2 b _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
    (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _)))) hb ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isConstF_subst (z := hv2) (by omega),
    termOk_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv2 b (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI hnc (andI h1 h2))

theorem formOk_eq {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) : Prov Γ (FormOk vs (eqF a b)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_eqF ha hb)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIL (formOk_atom_mk 2 hvs ha hb hnc h1 h2)))

theorem formOk_neq {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) : Prov Γ (FormOk vs (neqF a b)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_neqF ha hb)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIR (orIL (formOk_atom_mk 3 hvs ha hb hnc h1 h2))))

theorem formOk_lt {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) : Prov Γ (FormOk vs (ltF a b)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_ltF ha hb)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (formOk_atom_mk 4 hvs ha hb hnc h1 h2)))))

theorem formOk_ge {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hnc : Prov Γ (.neg (.and (IsConstF a) (IsConstF b)))) (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) : Prov Γ (FormOk vs (geF a b)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_geF ha hb)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIL (formOk_atom_mk 5 hvs ha hb hnc h1 h2))))))

private theorem formOk_bin_mk {Γ : List Form} (k : Nat) {vs a b : Term}
    (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (FormOk vs a)) (h2 : Prov Γ (FormOk vs b)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT vs (tagT k (pairT a b))) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
      (.and (FormOk (.var hv0) (.var hv1)) (FormOk (.var hv0) (.var hv2))))))) := by
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _))))) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, formOk_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv0 vs (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 vs (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    formOk_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free vs hv1 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv2 b _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _))) hb ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, formOk_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv2 b (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem formOk_and {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (FormOk vs a)) (h2 : Prov Γ (FormOk vs b)) : Prov Γ (FormOk vs (andF a b)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_andF ha hb)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIL (formOk_bin_mk 6 hvs ha hb h1 h2)))))))

theorem formOk_or {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (FormOk vs a)) (h2 : Prov Γ (FormOk vs b)) : Prov Γ (FormOk vs (orF a b)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_orF ha hb)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (formOk_bin_mk 7 hvs ha hb h1 h2))))))))

private theorem formOk_q_mk {Γ : List Form} (k : Nat) {vs x a : Term}
    (hvs : TermBelow 800 vs) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (h1 : Prov Γ (FormOk (consL x vs) a)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT vs (tagT k (pairT x a))) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
      (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)))))) := by
  refine exI_b hv0 vs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _)))) hvs ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, consT_subst, formOk_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free vs hv0 vs (termBelow_not_mem hvs (by omega)), term_subst_of_not_free x hv0 vs (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv0 vs (termBelow_not_mem ha (by omega))]
  refine exI_b hv1 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))) hx ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    formOk_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free vs hv1 x (termBelow_not_mem hvs (by omega)), term_subst_of_not_free x hv1 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv1 x (termBelow_not_mem ha (by omega))]
  refine exI_b hv2 a _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _)) ha ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst, formOk_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free vs hv2 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) h1

theorem formOk_all {Γ : List Form} {vs x a : Term} (hvs : TermBelow 800 vs) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (h1 : Prov Γ (FormOk (consL x vs) a)) : Prov Γ (FormOk vs (allF x a)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_allF hx ha)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (formOk_q_mk 8 hvs hx ha h1)))))))))

theorem formOk_ex {Γ : List Form} {vs x a : Term} (hvs : TermBelow 800 vs) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (h1 : Prov Γ (FormOk (consL x vs) a)) : Prov Γ (FormOk vs (exF x a)) := by
  refine horn_intro formOkBody_valid (termBelow_pairT hvs (termBelow_exF hx ha)) ?_
  rw [formOk_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (formOk_q_mk 9 hvs hx ha h1)))))))))

theorem foldBinR_formOk {Γ : List Form} (k : Nat) (isLt negPol : Bool)
    (hk : (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)) {vs a b out : Term}
    (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h1 : Prov Γ (TermOk vs a)) (h2 : Prov Γ (TermOk vs b)) (hf : Prov Γ (FoldBinR k isLt negPol a b out)) :
    Prov Γ (FormOk vs out) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (TermOk (.var 0) (.var 1)) (.imp (TermOk (.var 0) (.var 2))
      (.imp (FoldBinR k isLt negPol (.var 1) (.var 2) (.var 3)) (FormOk (.var 0) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 4))
    refine orE2_head ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
          (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
            (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))
        hΓ4 (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))))
        (allFreeBelow_or_left (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) ?_
      simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega,
        show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      refine orE (andER (andER assumeHead)) ?_ ?_
      · refine formOk_congr (tbV8 0) (termBelow_polTrue 800 negPol) (tbV8 0) (tbV8 3) (eqRefl _) (eqSymm (andER assumeHead)) ?_
        cases negPol; exact formOk_true (tbV8 0); exact formOk_false (tbV8 0)
      · refine formOk_congr (tbV8 0) (termBelow_polFalse 800 negPol) (tbV8 0) (tbV8 3) (eqRefl _) (eqSymm (andER assumeHead)) ?_
        cases negPol; exact formOk_false (tbV8 0); exact formOk_true (tbV8 0)
    · refine formOk_congr (tbV8 0) (termBelow_tagT k (termBelow_pairT (tbV8 1) (tbV8 2))) (tbV8 0) (tbV8 3) (eqRefl _) (eqSymm (andER assumeHead)) ?_
      rcases hk with rfl | rfl | rfl | rfl
      · exact formOk_eq (tbV8 0) (tbV8 1) (tbV8 2) (andEL assumeHead) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
      · exact formOk_neq (tbV8 0) (tbV8 1) (tbV8 2) (andEL assumeHead) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
      · exact formOk_lt (tbV8 0) (tbV8 1) (tbV8 2) (andEL assumeHead) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
      · exact formOk_ge (tbV8 0) (tbV8 1) (tbV8 2) (andEL assumeHead) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (formOk_boundIn _ _)))) hvs ha hb ho
  simp only [Form.subst,
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)), termOk_subst (z := 3) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)), termOk_subst (z := 909) (Or.inr (by omega)),
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega), foldBinR_subst (z := 3) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega), foldBinR_subst (z := 909) (by omega) (by omega),
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)), formOk_subst (z := 3) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)), formOk_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free vs 908 b (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 909 out (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 909 out (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE hi h1) h2) hf

theorem formOk_mono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (FormOk (.var 0) (.var 1)) (.imp (SubL (.var 0) (.var 2)) (FormOk (.var 2) (.var 1))))))) := by
  let Q : Form := .all 705 (.imp (SubL (.var 0) (.var 705)) (FormOk (.var 705) (.var 1)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h
    · omega
    · have := subL_boundIn (.var 0) (.var 705) 795 h; omega
    · have := formOk_boundIn (.var 705) (.var 1) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with hs | hf
    · rcases subL_freeVars (.var 0) (.var 705) z hs with h | h
      · simp [Term.vars] at h; exact Or.inr (by omega)
      · simp [Term.vars] at h; exact Or.inl h
    · have h1 := (pairT_vars (.var 705) (.var 1) z).mp (hornDerivable_freeVars formOkBody_valid _ z hf)
      simp only [Term.vars, List.mem_singleton] at h1
      rcases h1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega)
  have hQ2AtEq : ∀ v a, TermBelow 700 v → TermBelow 700 a →
      Q2At Q v a = .all 705 (.imp (SubL v (.var 705)) (FormOk (.var 705) a)) := fun v a hv ha => by
    simp only [Q2At, Q, Form.subst,
      subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
      subL_subst (z := 700) (by omega) (Or.inl (by omega)), subL_subst (z := 701) (by omega) (Or.inl (by omega)),
      formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
      formOk_subst (z := 700) (Or.inl (by omega)), formOk_subst (z := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free v 701 a (termBelow_not_mem hv (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.imp (FormOk (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed formOkBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval formOkBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((formOkBody.eval (fun u => .and (hornDerivable formOkBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) trueF)))
        (.or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) falseF)))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (eqF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (neqF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (ltF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (geF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (andF (.var hv1) (.var hv2))))
              (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (orF (.var hv1) (.var hv2))))
              (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (allF (.var hv1) (.var hv2))))
              (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (exF (.var hv1) (.var hv2))))
              (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold formOkBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, consT_subst, isConstF_subst (z := hornV) (by omega),
        termOk_subst (z := hornV) (Or.inl (by omega)), horn_subst formOkBody_valid (x := hornV) (Or.inl (by omega)),
        FormOk, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hAtomCase : ∀ (k : Nat) (hMk : ∀ {Δ} {vs a b}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b →
        Prov Δ (.neg (.and (IsConstF a) (IsConstF b))) → Prov Δ (TermOk vs a) → Prov Δ (TermOk vs b) → Prov Δ (FormOk vs (tagT k (pairT a b)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))]
          ((P2 Q).subst 0 (.var 1)) := fun k hMk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 11) (tbV8 12) (andEL (andER (weakHead assumeHead)))
        (termOk_mono (tbV8 10) (tbV8 705) (tbV8 11) (andEL (andER (andER (weakHead assumeHead)))) assumeHead)
        (termOk_mono (tbV8 10) (tbV8 705) (tbV8 12) (andER (andER (andER (weakHead assumeHead)))) assumeHead)
    have hBinCase : ∀ (k : Nat) (hMk : ∀ {Δ} {vs a b}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b →
        Prov Δ (FormOk vs a) → Prov Δ (FormOk vs b) → Prov Δ (FormOk vs (tagT k (pairT a b)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))]
          ((P2 Q).subst 0 (.var 1)) := fun k hMk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 11) (tbV8 12) (impE (allE_self 705 _ (weakHead hIH1)) assumeHead) (impE (allE_self 705 _ (weakHead hIH2)) assumeHead)
    have hQCase : ∀ (k : Nat) (hMk : ∀ {Δ} {vs x a}, TermBelow 800 vs → TermBelow 800 x → TermBelow 800 a →
        Prov Δ (FormOk (consL x vs) a) → Prov Δ (FormOk vs (tagT k (pairT x a)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))]
          ((P2 Q).subst 0 (.var 1)) := fun k hMk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      have hInst := allE (Γ := SubL (.var 10) (.var 705) :: _) 705 (consL (.var 11) (.var 705)) _
        (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (formOk_boundIn _ _)) (termBelow_consL (tbV8 11) (tbV8 705))) (weakHead hIH)
      simp only [Form.subst, subL_subst (z := 705) (by omega) (Or.inl (by omega)), formOk_subst (z := 705) (Or.inl (by omega)),
        consT_subst, Term.subst, ↓reduceIte, show (10 : Nat) ≠ 705 by omega, show (11 : Nat) ≠ 705 by omega, show (12 : Nat) ≠ 705 by omega] at hInst
      exact hMk (tbV8 705) (tbV8 11) (tbV8 12) (impE hInst (subL_cons_mono (tbV8 11) (tbV8 10) (tbV8 705) assumeHead))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_trueF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_trueF 700)]
      exact allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (formOk_true (tbV8 705)))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_falseF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_falseF 700)]
      exact allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (formOk_false (tbV8 705)))
    · exact hAtomCase 2 formOk_eq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
    · exact hAtomCase 3 formOk_neq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    · exact hAtomCase 4 formOk_lt (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · exact hAtomCase 5 formOk_ge (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · exact hBinCase 6 formOk_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
    · exact hBinCase 7 formOk_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
    · exact hQCase 8 formOk_all (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
    · exact hQCase 9 formOk_ex (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [SubL (.var 0) (.var 2), FormOk (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (formOk_boundIn _ _)) (tbV8 2)) hQ
  simp only [Form.subst, subL_subst (z := 705) (by omega) (Or.inl (by omega)), formOk_subst (z := 705) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  exact impE h2 assumeHead

theorem formOk_mono {Γ : List Form} {vs1 vs2 a : Term}
    (hu1 : TermBelow 800 vs1) (hu2 : TermBelow 800 vs2) (ha : TermBelow 800 a)
    (hok : Prov Γ (FormOk vs1 a)) (hsub : Prov Γ (SubL vs1 vs2)) : Prov Γ (FormOk vs2 a) := by
  have hi := inst012 (Γ := Γ) formOk_mono_closed (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (subL_boundIn _ _) (formOk_boundIn _ _))) hu1 ha hu2
  simp only [Form.subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)), subL_subst (z := 2) (by omega) (Or.inl (by omega)),
    subL_subst (z := 906) (by omega) (Or.inr (by omega)), subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free vs1 907 a (termBelow_not_mem hu1 (by omega)),
    term_subst_of_not_free vs1 908 vs2 (termBelow_not_mem hu1 (by omega)),
    term_subst_of_not_free a 908 vs2 (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hok) hsub

/-- Inversion of closed well-formed formulas (`FormOk nilL A`):
    unfolded atomic forms (`eqF/neqF/ltF/geF`) are impossible because closed terms fold to constants. -/
def ClosedFormCases (a : Term) : Form :=
  .or (.eq a trueF)
  (.or (.eq a falseF)
  (.or (.ex fb0 (.ex fb1 (.and (.eq a (andF (.var fb0) (.var fb1))) (.and (FormOk nilL (.var fb0)) (FormOk nilL (.var fb1))))))
  (.or (.ex fb0 (.ex fb1 (.and (.eq a (orF (.var fb0) (.var fb1))) (.and (FormOk nilL (.var fb0)) (FormOk nilL (.var fb1))))))
  (.or (.ex fb0 (.ex fb1 (.and (.eq a (allF (.var fb0) (.var fb1))) (FormOk (consL (.var fb0) nilL) (.var fb1)))))
       (.ex fb0 (.ex fb1 (.and (.eq a (exF (.var fb0) (.var fb1))) (FormOk (consL (.var fb0) nilL) (.var fb1)))))))))

theorem closedFormCases_boundIn (a : Term) : AllBoundIn 800 906 (ClosedFormCases a) :=
  allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_or (allBoundIn_eq _ _ _ _)
  (allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))))
  (allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))))
  (allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))))
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))))))))

theorem closedFormCases_subst {z : Nat} (hz0 : z ≠ fb0) (hz1 : z ≠ fb1) (hz2 : z < 900 ∨ 906 ≤ z) (a s : Term) :
    (ClosedFormCases a).subst z s = ClosedFormCases (a.subst z s) := by
  simp only [ClosedFormCases, form_subst_or, form_subst_and, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1),
    Form.subst, tagT_subst, Code.pairT_subst, consT_subst, formOk_subst hz2, Term.subst, Ne.symm hz0, Ne.symm hz1, ↓reduceIte]

theorem allFreeBelow_closedFormCases {N : Nat} {a : Term} (ha : TermBelow N a) : AllFreeBelow N (ClosedFormCases a) :=
  allFreeBelow_or (allFreeBelow_eq ha (termBelow_trueF N))
  (allFreeBelow_or (allFreeBelow_eq ha (termBelow_falseF N))
  (allFreeBelow_or (allFreeBelow_ex fun z hz => by
    simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
    rcases hz.1 with (h1 | h2 | h3) | (h4 | h5)
    · exact Or.inr (ha z h1)
    · exact Or.inl h2
    · exact absurd h3 hz.2
    · have h := (pairT_vars nilL (.var fb0) z).mp (hornDerivable_freeVars formOkBody_valid _ z h4)
      simp only [Term.vars, List.not_mem_nil, false_or, List.mem_singleton] at h; exact Or.inl h
    · have h := (pairT_vars nilL (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h5)
      simp only [Term.vars, List.not_mem_nil, false_or, List.mem_singleton] at h; exact absurd h hz.2)
  (allFreeBelow_or (allFreeBelow_ex fun z hz => by
    simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
    rcases hz.1 with (h1 | h2 | h3) | (h4 | h5)
    · exact Or.inr (ha z h1)
    · exact Or.inl h2
    · exact absurd h3 hz.2
    · have h := (pairT_vars nilL (.var fb0) z).mp (hornDerivable_freeVars formOkBody_valid _ z h4)
      simp only [Term.vars, List.not_mem_nil, false_or, List.mem_singleton] at h; exact Or.inl h
    · have h := (pairT_vars nilL (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h5)
      simp only [Term.vars, List.not_mem_nil, false_or, List.mem_singleton] at h; exact absurd h hz.2)
  (allFreeBelow_or (allFreeBelow_ex fun z hz => by
    simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
    rcases hz.1 with (h1 | h2 | h3) | h4
    · exact Or.inr (ha z h1)
    · exact Or.inl h2
    · exact absurd h3 hz.2
    · have h := (pairT_vars (consL (.var fb0) nilL) (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h4)
      simp only [consT, pairT_vars, Term.vars, List.not_mem_nil, or_false, List.mem_singleton] at h
      rcases h with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2)
  (allFreeBelow_ex fun z hz => by
    simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
    rcases hz.1 with (h1 | h2 | h3) | h4
    · exact Or.inr (ha z h1)
    · exact Or.inl h2
    · exact absurd h3 hz.2
    · have h := (pairT_vars (consL (.var fb0) nilL) (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h4)
      simp only [consT, pairT_vars, Term.vars, List.not_mem_nil, or_false, List.mem_singleton] at h
      rcases h with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2)))))

theorem formOk_nil_cases_closed : Derives (.all 0 (.imp (FormOk nilL (.var 0)) (ClosedFormCases (.var 0)))) := by
  refine allI 0 (freshInCtx_nil _) (impI ?_)
  have hEv : AllFreeBelow 1 ((formOkBody.eval (hornDerivable formOkBody)).subst hornV (pairT nilL (.var 0))) :=
    allFreeBelow_horn_eval formOkBody_valid (termBelow_pairT (termBelow_zero 1) (termBelow_var (x := 0) (by omega)))
  have hGoal1 : AllFreeBelow 1 (ClosedFormCases (.var 0)) := allFreeBelow_closedFormCases (termBelow_var (x := 0) (by omega))
  refine horn_elim_head formOkBody_valid (termBelow_pairT (termBelow_zero 800) (tbV8 0)) ?_
  rw [formOk_eval_subst] at hEv ⊢
  have hDeadAtom : ∀ (k : Nat), AllFreeBelow 1 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT nilL (.var 0)) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
      (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT nilL (.var 0)) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
        (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))]
        (ClosedFormCases (.var 0)) := fun k hEvk => by
    refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (isConstF_boundIn _) (isConstF_boundIn _)))
        (allBoundIn_and (termOk_boundIn _ _) (termOk_boundIn _ _)))) (ctxFreeBelow_nil 1) hGoal1 hEvk ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
      termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    exact botE (negE (andEL (andER assumeHead)) (andI
      (termOk_nil_isConst (tbV8 11) (termOk_congr (tbV8 10) (tbV8 11) (termBelow_zero 800) (tbV8 11)
        (eqSymm (pair_injL (andEL assumeHead))) (eqRefl _) (andEL (andER (andER assumeHead)))))
      (termOk_nil_isConst (tbV8 12) (termOk_congr (tbV8 10) (tbV8 12) (termBelow_zero 800) (tbV8 12)
        (eqSymm (pair_injL (andEL assumeHead))) (eqRefl _) (andER (andER (andER assumeHead)))))))
  refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine exE1_high_head hv0 (by omega) (ctxFreeBelow_nil 800) (allFreeBelow_mono (by omega) hGoal1) ?_
    exact orIL (pair_injR assumeHead)
  · refine exE1_high_head hv0 (by omega) (ctxFreeBelow_nil 800) (allFreeBelow_mono (by omega) hGoal1) ?_
    exact orIR (orIL (pair_injR assumeHead))
  · exact hDeadAtom 2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv)))
  · exact hDeadAtom 3 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))
  · exact hDeadAtom 4 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))))
  · exact hDeadAtom 5 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))
  · refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _))) (ctxFreeBelow_nil 1) hGoal1
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    refine orIR (orIR (orIL (exI_b fb0 (.var 11) _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))) (tbV8 11) ?_)))
    simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      formOk_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega]
    refine exI_b fb1 (.var 12) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _))) (tbV8 12) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega]
    exact andI (pair_injR (andEL assumeHead)) (andI
      (formOk_congr (tbV8 10) (tbV8 11) (termBelow_zero 800) (tbV8 11) (eqSymm (pair_injL (andEL assumeHead))) (eqRefl _) (andEL (andER assumeHead)))
      (formOk_congr (tbV8 10) (tbV8 12) (termBelow_zero 800) (tbV8 12) (eqSymm (pair_injL (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))))
  · refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _))) (ctxFreeBelow_nil 1) hGoal1
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))))))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    refine orIR (orIR (orIR (orIL (exI_b fb0 (.var 11) _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))) (tbV8 11) ?_))))
    simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      formOk_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega]
    refine exI_b fb1 (.var 12) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _))) (tbV8 12) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega]
    exact andI (pair_injR (andEL assumeHead)) (andI
      (formOk_congr (tbV8 10) (tbV8 11) (termBelow_zero 800) (tbV8 11) (eqSymm (pair_injL (andEL assumeHead))) (eqRefl _) (andEL (andER assumeHead)))
      (formOk_congr (tbV8 10) (tbV8 12) (termBelow_zero 800) (tbV8 12) (eqSymm (pair_injL (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))))
  · refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _)) (ctxFreeBelow_nil 1) hGoal1
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    refine orIR (orIR (orIR (orIR (orIL (exI_b fb0 (.var 11) _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))) (tbV8 11) ?_)))))
    simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      formOk_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega]
    refine exI_b fb1 (.var 12) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _)) (tbV8 12) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst, formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega]
    exact andI (pair_injR (andEL assumeHead))
      (formOk_congr (termBelow_consL (tbV8 11) (tbV8 10)) (tbV8 12) (termBelow_consL (tbV8 11) (termBelow_zero 800)) (tbV8 12)
        (cons_congr (eqRefl _) (eqSymm (pair_injL (andEL assumeHead)))) (eqRefl _) (andER assumeHead))
  · refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _)) (ctxFreeBelow_nil 1) hGoal1
      (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    refine orIR (orIR (orIR (orIR (orIR (exI_b fb0 (.var 11) _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))) (tbV8 11) ?_)))))
    simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      formOk_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega, show fb1 ≠ fb0 by omega]
    refine exI_b fb1 (.var 12) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _)) (tbV8 12) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst, formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb1 by omega, show (11 : Nat) ≠ fb1 by omega]
    exact andI (pair_injR (andEL assumeHead))
      (formOk_congr (termBelow_consL (tbV8 11) (tbV8 10)) (tbV8 12) (termBelow_consL (tbV8 11) (termBelow_zero 800)) (tbV8 12)
        (cons_congr (eqRefl _) (eqSymm (pair_injL (andEL assumeHead)))) (eqRefl _) (andER assumeHead))

theorem formOk_nil_cases {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (hok : Prov Γ (FormOk nilL a)) : Prov Γ (ClosedFormCases a) := by
  have hi := inst0 (Γ := Γ) formOk_nil_cases_closed (allBoundIn_imp (formOk_boundIn _ _) (closedFormCases_boundIn _)) ha
  simp only [Form.subst, formOk_subst (z := 0) (Or.inl (by omega)), closedFormCases_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact impE hi hok

/-! ## 3. NNF Negation (`NegF`) -/

/-- `NegF A B`: `B` is the syntactic NNF negation of `A`. -/
def negFBody : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT trueF falseF)))
  (.or (.pure (.eq (.var hornV) (pairT falseF trueF)))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (eqF (.var hv0) (.var hv1)) (neqF (.var hv0) (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (neqF (.var hv0) (.var hv1)) (eqF (.var hv0) (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (ltF (.var hv0) (.var hv1)) (geF (.var hv0) (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (geF (.var hv0) (.var hv1)) (ltF (.var hv0) (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pairT (andF (.var hv0) (.var hv1)) (orF (.var hv2) (.var hv3)))))
        (.and (.req (pairT (.var hv0) (.var hv2))) (.req (pairT (.var hv1) (.var hv3)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pairT (orF (.var hv0) (.var hv1)) (andF (.var hv2) (.var hv3)))))
        (.and (.req (pairT (.var hv0) (.var hv2))) (.req (pairT (.var hv1) (.var hv3)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (allF (.var hv0) (.var hv1)) (exF (.var hv0) (.var hv2)))))
        (.req (pairT (.var hv1) (.var hv2)))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (exF (.var hv0) (.var hv1)) (allF (.var hv0) (.var hv2)))))
        (.req (pairT (.var hv1) (.var hv2)))))))))))))))

theorem negFBody_valid : negFBody.Valid [] := by
  have hAt : ∀ k1 k2, HornBody.Valid [] (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV)
      (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1)))))))) := fun k1 k2 =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
        (valid_term_tag k1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag k2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))))⟩⟩
  have hBin : ∀ k1 k2, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV)
      (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3))))))
      (.and (.req (pairT (.var hv0) (.var hv2))) (.req (pairT (.var hv1) (.var hv3))))))))) := fun k1 k2 =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
        (valid_term_tag k1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag k2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩
  have hQ : ∀ k1 k2, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV)
      (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2))))))
      (.req (pairT (.var hv1) (.var hv2))))))) := fun k1 k2 =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair
        (valid_term_tag k1 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag k2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩
  exact ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 0 valid_term_zero) (valid_term_tag 1 valid_term_zero)),
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 1 valid_term_zero) (valid_term_tag 0 valid_term_zero)),
    ⟨hAt 2 3, ⟨hAt 3 2, ⟨hAt 4 5, ⟨hAt 5 4, ⟨hBin 6 7, ⟨hBin 7 6, ⟨hQ 8 9, hQ 9 8⟩⟩⟩⟩⟩⟩⟩⟩⟩

def NegF (a b : Term) : Form := hornDerivable negFBody (pairT a b)

theorem negF_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (a b s : Term) :
    (NegF a b).subst z s = NegF (a.subst z s) (b.subst z s) := by
  simp only [NegF, horn_subst negFBody_valid hz, Code.pairT_subst]
theorem negF_boundIn (a b : Term) : AllBoundIn 800 906 (NegF a b) := hornDerivable_boundIn negFBody_valid _
theorem negF_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (.eq a1 a2)) (h2 : Prov Γ (.eq b1 b2)) (h : Prov Γ (NegF a1 b1)) : Prov Γ (NegF a2 b2) :=
  hornDerivable_congr negFBody_valid (termBelow_pairT ha1 hb1) (termBelow_pairT ha2 hb2) (pair_congr h1 h2) h

theorem negF_eval_subst (u : Term) :
    (negFBody.eval (hornDerivable negFBody)).subst hornV u =
    .or (.eq u (pairT trueF falseF))
    (.or (.eq u (pairT falseF trueF))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (eqF (.var hv0) (.var hv1)) (neqF (.var hv0) (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (neqF (.var hv0) (.var hv1)) (eqF (.var hv0) (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (ltF (.var hv0) (.var hv1)) (geF (.var hv0) (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (geF (.var hv0) (.var hv1)) (ltF (.var hv0) (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pairT (andF (.var hv0) (.var hv1)) (orF (.var hv2) (.var hv3)))) (.and (NegF (.var hv0) (.var hv2)) (NegF (.var hv1) (.var hv3))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pairT (orF (.var hv0) (.var hv1)) (andF (.var hv2) (.var hv3)))) (.and (NegF (.var hv0) (.var hv2)) (NegF (.var hv1) (.var hv3))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (allF (.var hv0) (.var hv1)) (exF (.var hv0) (.var hv2)))) (NegF (.var hv1) (.var hv2))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (exF (.var hv0) (.var hv1)) (allF (.var hv0) (.var hv2)))) (NegF (.var hv1) (.var hv2)))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold negFBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst, horn_subst negFBody_valid (x := hornV) (Or.inl (by omega)),
    NegF, Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]

theorem negF_true {Γ : List Form} : Prov Γ (NegF trueF falseF) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_trueF 800) (termBelow_falseF 800)) ?_
  rw [negF_eval_subst]; exact orIL (eqRefl _)

theorem negF_false {Γ : List Form} : Prov Γ (NegF falseF trueF) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_falseF 800) (termBelow_trueF 800)) ?_
  rw [negF_eval_subst]; exact orIR (orIL (eqRefl _))

private theorem negF_at_mk {Γ : List Form} (k1 k2 : Nat) {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (.ex hv0 (.ex hv1 (.eq (pairT (tagT k1 (pairT a b)) (tagT k2 (pairT a b)))
      (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))) := by
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) ha ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 b _ (allBoundIn_eq _ _ _ _) hb ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem negF_eq {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (NegF (eqF a b) (neqF a b)) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_eqF ha hb) (termBelow_neqF ha hb)) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIL (negF_at_mk 2 3 ha hb)))
theorem negF_neq {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (NegF (neqF a b) (eqF a b)) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_neqF ha hb) (termBelow_eqF ha hb)) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIR (orIL (negF_at_mk 3 2 ha hb))))
theorem negF_lt {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (NegF (ltF a b) (geF a b)) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_ltF ha hb) (termBelow_geF ha hb)) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (negF_at_mk 4 5 ha hb)))))
theorem negF_ge {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (NegF (geF a b) (ltF a b)) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_geF ha hb) (termBelow_ltF ha hb)) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIL (negF_at_mk 5 4 ha hb))))))

private theorem negF_bin_mk {Γ : List Form} (k1 k2 : Nat) {a b a' b' : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (NegF a a')) (h2 : Prov Γ (NegF b b')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (pairT (tagT k1 (pairT a b)) (tagT k2 (pairT a' b')))
      (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
      (.and (NegF (.var hv0) (.var hv2)) (NegF (.var hv1) (.var hv3)))))))) := by
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))))) ha ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv0 a (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv0 a (termBelow_not_mem hb' (by omega))]
  refine exI_b hv1 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))))) hb ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, negF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv1 b (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv1 b (termBelow_not_mem hb' (by omega))]
  refine exI_b hv2 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))) ha' ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    negF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free a hv2 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv2 a' (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv2 a' (termBelow_not_mem hb' (by omega))]
  refine exI_b hv3 b' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))) hb' ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv3 b' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv3 b' (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv3 b' (termBelow_not_mem hb' (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem negF_and {Γ : List Form} {a b a' b' : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (NegF a a')) (h2 : Prov Γ (NegF b b')) : Prov Γ (NegF (andF a b) (orF a' b')) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_andF ha hb) (termBelow_orF ha' hb')) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIL (negF_bin_mk 6 7 ha hb ha' hb' h1 h2)))))))

theorem negF_or {Γ : List Form} {a b a' b' : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (NegF a a')) (h2 : Prov Γ (NegF b b')) : Prov Γ (NegF (orF a b) (andF a' b')) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_orF ha hb) (termBelow_andF ha' hb')) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (negF_bin_mk 7 6 ha hb ha' hb' h1 h2))))))))

private theorem negF_q_mk {Γ : List Form} (k1 k2 : Nat) {x a a' : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (ha' : TermBelow 800 a') (h1 : Prov Γ (NegF a a')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 (pairT x a)) (tagT k2 (pairT x a')))
      (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2))))) (NegF (.var hv1) (.var hv2)))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, negF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv0 x (termBelow_not_mem ha' (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    negF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv1 a (termBelow_not_mem ha' (by omega))]
  refine exI_b hv2 a' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)) ha' ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, negF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv2 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv2 a' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv2 a' (termBelow_not_mem ha' (by omega))]
  exact andI (eqRefl _) h1

theorem negF_all {Γ : List Form} {x a a' : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (h1 : Prov Γ (NegF a a')) : Prov Γ (NegF (allF x a) (exF x a')) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_allF hx ha) (termBelow_exF hx ha')) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (negF_q_mk 8 9 hx ha ha' h1)))))))))

theorem negF_ex {Γ : List Form} {x a a' : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (h1 : Prov Γ (NegF a a')) : Prov Γ (NegF (exF x a) (allF x a')) := by
  refine horn_intro negFBody_valid (termBelow_pairT (termBelow_exF hx ha) (termBelow_allF hx ha')) ?_
  rw [negF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (negF_q_mk 9 8 hx ha ha' h1)))))))))

/-- Dual binary-relation folds (`FoldEq`/`FoldNeq` and `FoldLt`/`FoldGe`) produce `NegF`-related outputs. -/
theorem foldBinR_dual_negF {Γ : List Form} (k1 k2 : Nat) (isLt : Bool)
    (hk : (k1 = 2 ∧ k2 = 3) ∨ (k1 = 4 ∧ k2 = 5)) {a b o1 o2 : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (FoldBinR k1 isLt false a b o1)) (h2 : Prov Γ (FoldBinR k2 isLt true a b o2)) : Prov Γ (NegF o1 o2) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (FoldBinR k1 isLt false (.var 0) (.var 1) (.var 2))
      (.imp (FoldBinR k2 isLt true (.var 0) (.var 1) (.var 3)) (NegF (.var 2) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    have hΓ4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons (allFreeBelow_foldBinR k2 isLt true (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_foldBinR k1 isLt false (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (ctxFreeBelow_nil 4))
    refine orE (em (.and (IsConstF (.var 0)) (IsConstF (.var 1)))) ?_ ?_
    · refine exE1_low fb0 10 (andEL assumeHead) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        (ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega)))) hΓ4)
        (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))))
        (allFreeBelow_isConstF (termBelow_var (x := 0) (by omega))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb0 by omega] at hCtx11 ⊢
      refine exE1_low fb0 11 (andER (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _)
        hCtx11 (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))))
        (allFreeBelow_isConstF (termBelow_var (x := 1) (by omega))) fun _ => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ fb0 by omega]
      refine orE (em (relForm isLt (.var 10) (.var 11))) ?_ ?_
      · exact negF_congr (termBelow_trueF 800) (termBelow_falseF 800) (tbV8 2) (tbV8 3)
          (eqSymm (foldBinR_const_pos_inv k1 isLt false (tbV8 10) (tbV8 11) (tbV8 2) assumeHead
            (foldBinR_congr k1 isLt false (tbV8 0) (tbV8 1) (tbV8 2) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 2)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (eqSymm (foldBinR_const_pos_inv k2 isLt true (tbV8 10) (tbV8 11) (tbV8 3) assumeHead
            (foldBinR_congr k2 isLt true (tbV8 0) (tbV8 1) (tbV8 3) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 3)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          negF_true
      · exact negF_congr (termBelow_falseF 800) (termBelow_trueF 800) (tbV8 2) (tbV8 3)
          (eqSymm (foldBinR_const_neg_inv k1 isLt false (tbV8 10) (tbV8 11) (tbV8 2) assumeHead
            (foldBinR_congr k1 isLt false (tbV8 0) (tbV8 1) (tbV8 2) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 2)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (eqSymm (foldBinR_const_neg_inv k2 isLt true (tbV8 10) (tbV8 11) (tbV8 3) assumeHead
            (foldBinR_congr k2 isLt true (tbV8 0) (tbV8 1) (tbV8 3) (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (tbV8 3)
              (weakHead (weakHead assumeHead)) (weakHead assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          negF_false
    · refine negF_congr (termBelow_tagT k1 (termBelow_pairT (tbV8 0) (tbV8 1))) (termBelow_tagT k2 (termBelow_pairT (tbV8 0) (tbV8 1))) (tbV8 2) (tbV8 3)
        (eqSymm (foldBinR_nonconst_inv k1 isLt false (tbV8 0) (tbV8 1) (tbV8 2) assumeHead (weakHead (weakHead assumeHead))))
        (eqSymm (foldBinR_nonconst_inv k2 isLt true (tbV8 0) (tbV8 1) (tbV8 3) assumeHead (weakHead assumeHead))) ?_
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact negF_eq (tbV8 0) (tbV8 1)
      · exact negF_lt (tbV8 0) (tbV8 1)
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (foldBinR_boundIn k1 isLt false _ _ _) (allBoundIn_imp (foldBinR_boundIn k2 isLt true _ _ _) (negF_boundIn _ _))) ha hb ho1 ho2
  simp only [Form.subst,
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega), foldBinR_subst (z := 3) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega), foldBinR_subst (z := 909) (by omega) (by omega),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)), negF_subst (z := 3) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)), negF_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 o1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 o2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 908 o1 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 o2 (termBelow_not_mem hb (by omega)), term_subst_of_not_free o1 909 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem negF_symm_closed : Derives (.all 0 (.all 1 (.imp (NegF (.var 0) (.var 1)) (NegF (.var 1) (.var 0))))) := by
  let Q : Form := NegF (.var 1) (.var 0)
  have hBQ : AllBoundIn 702 906 Q := allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)
  have hQ795 : 795 ∉ boundVars Q := fun hm => by have := negF_boundIn (.var 1) (.var 0) 795 hm; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 0) (by omega)))
  have hQ2AtEq : ∀ a b, TermBelow 700 a → TermBelow 700 b → Q2At Q a b = NegF b a := fun a b ha hb => by
    simp only [Q2At, Q, negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
      negF_subst (z := 700) (Or.inl (by omega)), negF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega))]
  refine horn_ind2_closed negFBody_valid Q hBQ hQ795 hQ2 ?_
  have hEv2 := allFreeBelow_horn_ind_eval negFBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
      (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
        · have := p2_freeBelow1 hQ2 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  have hEvEq : ((negFBody.eval (fun u => .and (hornDerivable negFBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.eq (.var 1) (pairT trueF falseF))
      (.or (.eq (.var 1) (pairT falseF trueF))
      (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (eqF (.var hv0) (.var hv1)) (neqF (.var hv0) (.var hv1))))))
      (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (neqF (.var hv0) (.var hv1)) (eqF (.var hv0) (.var hv1))))))
      (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (ltF (.var hv0) (.var hv1)) (geF (.var hv0) (.var hv1))))))
      (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (geF (.var hv0) (.var hv1)) (ltF (.var hv0) (.var hv1))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (andF (.var hv0) (.var hv1)) (orF (.var hv2) (.var hv3))))
            (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                  (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (orF (.var hv0) (.var hv1)) (andF (.var hv2) (.var hv3))))
            (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                  (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (allF (.var hv0) (.var hv1)) (exF (.var hv0) (.var hv2))))
            (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (exF (.var hv0) (.var hv1)) (allF (.var hv0) (.var hv2))))
            (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold negFBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
      form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
      Form.subst, tagT_subst, Code.pairT_subst, horn_subst negFBody_valid (x := hornV) (Or.inl (by omega)),
      NegF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
  have hAtCase : ∀ (k1 k2 : Nat) (hMk : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (NegF (tagT k2 (pairT a b)) (tagT k1 (pairT a b)))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))) →
      Prov [.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hMk hEvk => by
    refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
      (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11))) assumeHead ?_
    rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11)))]
    exact hMk (tbV8 10) (tbV8 11)
  have hBinCase : ∀ (k1 k2 : Nat) (hMk : ∀ {Δ} {a b a' b'}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
      Prov Δ (NegF a a') → Prov Δ (NegF b b') → Prov Δ (NegF (tagT k2 (pairT a b)) (tagT k1 (pairT a' b')))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
        (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
              (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
        (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
              (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hMk hEvk => by
    refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)),
      negF_subst (z := hv2) (Or.inl (by omega)), negF_subst (z := hv3) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
      hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
    have h1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andEL (andER assumeHead)))
    have h2 := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
    rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at h1; rw [hQ2AtEq _ _ (tbV7 11) (tbV7 13)] at h2
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
      (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13)))]
    exact hMk (tbV8 12) (tbV8 13) (tbV8 10) (tbV8 11) h1 h2
  have hQCase : ∀ (k1 k2 : Nat) (hMk : ∀ {Δ} {x a a'}, TermBelow 800 x → TermBelow 800 a → TermBelow 800 a' →
      Prov Δ (NegF a a') → Prov Δ (NegF (tagT k2 (pairT x a)) (tagT k1 (pairT x a')))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
        (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
        (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hMk hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)), negF_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have h1 := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
    rw [hQ2AtEq _ _ (tbV7 11) (tbV7 12)] at h1
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
      (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12)))]
    exact hMk (tbV8 10) (tbV8 12) (tbV8 11) h1
  rw [hEvEq] at hEv2 ⊢
  refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine p2_mk hBQ (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_trueF 700) (termBelow_falseF 700))) (ctxFreeBelow_nil 700))
      (termBelow_trueF 700) (termBelow_falseF 700) assumeHead ?_
    rw [hQ2AtEq _ _ (termBelow_trueF 700) (termBelow_falseF 700)]; exact negF_false
  · refine p2_mk hBQ (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_falseF 700) (termBelow_trueF 700))) (ctxFreeBelow_nil 700))
      (termBelow_falseF 700) (termBelow_trueF 700) assumeHead ?_
    rw [hQ2AtEq _ _ (termBelow_falseF 700) (termBelow_trueF 700)]; exact negF_true
  · exact hAtCase 2 3 negF_neq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
  · exact hAtCase 3 2 negF_eq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
  · exact hAtCase 4 5 negF_ge (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
  · exact hAtCase 5 4 negF_lt (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
  · exact hBinCase 6 7 negF_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
  · exact hBinCase 7 6 negF_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
  · exact hQCase 8 9 negF_ex (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  · exact hQCase 9 8 negF_all (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))

theorem negF_symm {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (NegF a b)) : Prov Γ (NegF b a) := by
  have hi := inst01 (Γ := Γ) negF_symm_closed (allBoundIn_imp (negF_boundIn _ _) (negF_boundIn _ _)) ha hb
  simp only [Form.subst, negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem negF_total_closed : Derives (.all 0 (.all 1 (.imp (FormOk (.var 0) (.var 1)) (.ex fb2 (NegF (.var 1) (.var fb2)))))) := by
  let Q : Form := .ex fb2 (NegF (.var 1) (.var fb2))
  have hBQ : AllBoundIn 702 906 Q := allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.ex, boundVars, List.mem_cons] at hm
    rcases hm with h | h; omega; have := negF_boundIn (.var 1) (.var fb2) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_ex fun z hz => by
    have h1 := (pairT_vars (.var 1) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
    simp only [Term.vars, List.mem_singleton] at h1
    rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
  have hQ2AtEq : ∀ v a, TermBelow 700 v → TermBelow 700 a → Q2At Q v a = .ex fb2 (NegF a (.var fb2)) := fun v a hv ha => by
    simp only [Q2At, Q, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
      form_subst_ex_ne (show fb2 ≠ 700 by omega), form_subst_ex_ne (show fb2 ≠ 701 by omega),
      negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
      negF_subst (z := 700) (Or.inl (by omega)), negF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 700 by omega, show fb2 ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 700 by omega]
  refine horn_ind2_closed formOkBody_valid Q hBQ hQ795 hQ2 ?_
  have hEv2 := allFreeBelow_horn_ind_eval formOkBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
      (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
        · have := p2_freeBelow1 hQ2 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  have hEvEq : ((formOkBody.eval (fun u => .and (hornDerivable formOkBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) trueF)))
      (.or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) falseF)))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (eqF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (neqF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (ltF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (geF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (andF (.var hv1) (.var hv2))))
            (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                  (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (orF (.var hv1) (.var hv2))))
            (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                  (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (allF (.var hv1) (.var hv2))))
            (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2))))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (exF (.var hv1) (.var hv2))))
            (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold formOkBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
      Form.subst, tagT_subst, Code.pairT_subst, consT_subst, isConstF_subst (z := hornV) (by omega),
      termOk_subst (z := hornV) (Or.inl (by omega)), horn_subst formOkBody_valid (x := hornV) (Or.inl (by omega)),
      FormOk, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
  have hAtomCase : ∀ (k1 k2 : Nat) (hMk : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (NegF (tagT k1 (pairT a b)) (tagT k2 (pairT a b)))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
        (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
        (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hMk hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
      termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12)))]
    refine exI_b fb2 (tagT k2 (pairT (.var 11) (.var 12))) _ (negF_boundIn _ _) (termBelow_tagT k2 (termBelow_pairT (tbV8 11) (tbV8 12))) ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
    exact hMk (tbV8 11) (tbV8 12)
  have hBinCase : ∀ (k1 k2 : Nat) (hMk : ∀ {Δ} {a b a' b'}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
      Prov Δ (NegF a a') → Prov Δ (NegF b b') → Prov Δ (NegF (tagT k1 (pairT a b)) (tagT k2 (pairT a' b')))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
        (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
              (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
        (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
              (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hMk hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER assumeHead)))
    have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER assumeHead)))
    rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12)))]
    have hExB : ∀ u, AllFreeBelow 13 (.ex fb2 (NegF u (.var fb2))) → TermBelow 13 u → True := fun _ _ _ => trivial
    have hG13 : AllFreeBelow 13 (.ex fb2 (NegF (tagT k1 (pairT (.var 11) (.var 12))) (.var fb2))) := allFreeBelow_ex fun z hz => by
      have h1 := (pairT_vars (tagT k1 (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
      simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    refine exE1_low fb2 13 hIH1 (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx13 hG13
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (.var 11) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx14 => ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega] at hCtx14 ⊢
    refine exE1_low fb2 14 (weakHead hIH2) (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx14 (allFreeBelow_mono (by omega) hG13)
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (.var 12) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ fb2 by omega]
    refine exI_b fb2 (tagT k2 (pairT (.var 13) (.var 14))) _ (negF_boundIn _ _) (termBelow_tagT k2 (termBelow_pairT (tbV8 13) (tbV8 14))) ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
    exact hMk (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 14) (weakHead assumeHead) assumeHead
  have hQCase : ∀ (k1 k2 : Nat) (hMk : ∀ {Δ} {x a a'}, TermBelow 800 x → TermBelow 800 a → TermBelow 800 a' →
      Prov Δ (NegF a a') → Prov Δ (NegF (tagT k1 (pairT x a)) (tagT k2 (pairT x a')))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
        (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
        (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hMk hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
    rw [hQ2AtEq _ _ (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12)] at hIH
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12)))]
    refine exE1_low fb2 13 hIH (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx13
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (tagT k1 (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
        simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
        rcases h1 with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (.var 12) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ fb2 by omega]
    refine exI_b fb2 (tagT k2 (pairT (.var 11) (.var 13))) _ (negF_boundIn _ _) (termBelow_tagT k2 (termBelow_pairT (tbV8 11) (tbV8 13))) ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
    exact hMk (tbV8 11) (tbV8 12) (tbV8 13) assumeHead
  rw [hEvEq] at hEv2 ⊢
  refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_trueF 700) assumeHead ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_trueF 700)]
    refine exI_b fb2 falseF _ (negF_boundIn _ _) (termBelow_falseF 800) ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte]; exact negF_true
  · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx11 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_falseF 700) assumeHead ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_falseF 700)]
    refine exI_b fb2 trueF _ (negF_boundIn _ _) (termBelow_trueF 800) ?_
    simp only [negF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte]; exact negF_false
  · exact hAtomCase 2 3 negF_eq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
  · exact hAtomCase 3 2 negF_neq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
  · exact hAtomCase 4 5 negF_lt (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
  · exact hAtomCase 5 4 negF_ge (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
  · exact hBinCase 6 7 negF_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
  · exact hBinCase 7 6 negF_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
  · exact hQCase 8 9 negF_all (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  · exact hQCase 9 8 negF_ex (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))

theorem negF_total {Γ : List Form} {vs a : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a)
    (hok : Prov Γ (FormOk vs a)) : Prov Γ (.ex fb2 (NegF a (.var fb2))) := by
  have hi := inst01 (Γ := Γ) negF_total_closed (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (negF_boundIn _ _))) hvs ha
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega),
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega))] at hi
  exact impE hi hok

theorem negF_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (NegF (.var 0) (.var 1)) (.imp (NegF (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
  let Q : Form := .all 705 (.imp (NegF (.var 0) (.var 705)) (.eq (.var 1) (.var 705)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h; omega; have := negF_boundIn (.var 0) (.var 705) 795 h; omega; exact h
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with hn | (rfl | rfl)
    · have h1 := (pairT_vars (.var 0) (.var 705) z).mp (hornDerivable_freeVars negFBody_valid _ z hn)
      simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ2AtEq : ∀ a b, TermBelow 700 a → TermBelow 700 b →
      Q2At Q a b = .all 705 (.imp (NegF a (.var 705)) (.eq b (.var 705))) := fun a b ha hb => by
    simp only [Q2At, Q, Form.subst,
      negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
      negF_subst (z := 700) (Or.inl (by omega)), negF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega))]
  have hUse705 : ∀ {Δ} {a b c : Term}, TermBelow 700 a → TermBelow 700 b → TermBelow 800 c →
      Prov Δ (.all 705 (.imp (NegF a (.var 705)) (.eq b (.var 705)))) → Prov Δ (NegF a c) → Prov Δ (.eq b c) := fun {Δ a b c} ha hb hc hall hn => by
    have hi := allE 705 c _ (safe_of_boundIn_below (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_eq _ _ _ _)) hc) hall
    simp only [Form.subst, negF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free a 705 c (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 705 c (termBelow_not_mem hb (by omega))] at hi
    exact impE hi hn
  have hInd : Derives (.all 0 (.all 1 (.imp (NegF (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed negFBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval negFBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((negFBody.eval (fun u => .and (hornDerivable negFBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.eq (.var 1) (pairT trueF falseF))
        (.or (.eq (.var 1) (pairT falseF trueF))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (eqF (.var hv0) (.var hv1)) (neqF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (neqF (.var hv0) (.var hv1)) (eqF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (ltF (.var hv0) (.var hv1)) (geF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (geF (.var hv0) (.var hv1)) (ltF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (andF (.var hv0) (.var hv1)) (orF (.var hv2) (.var hv3))))
              (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                    (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (orF (.var hv0) (.var hv1)) (andF (.var hv2) (.var hv3))))
              (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                    (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (allF (.var hv0) (.var hv1)) (exF (.var hv0) (.var hv2))))
              (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (exF (.var hv0) (.var hv1)) (allF (.var hv0) (.var hv2))))
              (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold negFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, horn_subst negFBody_valid (x := hornV) (Or.inl (by omega)),
        NegF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hDead2 : ∀ {Δ} {k1 k2 : Nat} {u v w : Term} {g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) w))) :: Δ) g := fun hne hΔ hg =>
      exE2_high_head hv0 hv1 (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL assumeHead))
    have hDead3 : ∀ {Δ} {k1 k2 : Nat} {u v w : Term} {r g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) w)) r))) :: Δ) g := fun hne hΔ hg =>
      exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL (andEL assumeHead)))
    have hDead4 : ∀ {Δ} {k1 k2 : Nat} {u v w : Term} {r g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) w)) r)))) :: Δ) g := fun hne hΔ hg =>
      exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL (andEL assumeHead)))
    have hAtStep : ∀ (k1 k2 : Nat) (hk : (k1 = 2 ∧ k2 = 3) ∨ (k1 = 3 ∧ k2 = 2) ∨ (k1 = 4 ∧ k2 = 5) ∨ (k1 = 5 ∧ k2 = 4)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))) →
        Prov [.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hk hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
        (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11))) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx12
      have hG800 : AllFreeBelow 800 (.eq (tagT k2 (pairT (.var 10) (.var 11))) (.var 705)) :=
        allFreeBelow_eq (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)
      refine horn_elim_head negFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [negF_eval_subst]
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead)) ?_
          (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800)
          (hDead4 (by omega) hCtx800 hG800) (hDead4 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800)
        refine exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hG800 ?_
        exact eqTrans (tag_congr 3 (tag_inj (pair_injL assumeHead))) (eqSymm (pair_injR assumeHead))
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hCtx800 hG800) ?_ (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800)
          (hDead4 (by omega) hCtx800 hG800) (hDead4 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800)
        refine exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hG800 ?_
        exact eqTrans (tag_congr 2 (tag_inj (pair_injL assumeHead))) (eqSymm (pair_injR assumeHead))
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) ?_ (hDead2 (by omega) hCtx800 hG800)
          (hDead4 (by omega) hCtx800 hG800) (hDead4 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800)
        refine exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hG800 ?_
        exact eqTrans (tag_congr 5 (tag_inj (pair_injL assumeHead))) (eqSymm (pair_injR assumeHead))
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) ?_
          (hDead4 (by omega) hCtx800 hG800) (hDead4 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800)
        refine exE2_high_head hv0 hv1 (by omega) (by omega) hCtx800 hG800 ?_
        exact eqTrans (tag_congr 4 (tag_inj (pair_injL assumeHead))) (eqSymm (pair_injR assumeHead))
    have hBinStep : ∀ (k1 k2 : Nat) (hk : (k1 = 6 ∧ k2 = 7) ∨ (k1 = 7 ∧ k2 = 6)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
          (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
          (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hk hEvk => by
      refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)),
        negF_subst (z := hv2) (Or.inl (by omega)), negF_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH1; rw [hQ2AtEq _ _ (tbV7 11) (tbV7 13)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
        (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx14
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hG706 : AllFreeBelow 706 (.eq (tagT k2 (pairT (.var 12) (.var 13))) (.var 705)) :=
        allFreeBelow_eq (termBelow_tagT k2 (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega))
      have hG800 : AllFreeBelow 800 (.eq (tagT k2 (pairT (.var 12) (.var 13))) (.var 705)) := allFreeBelow_mono (by omega) hG706
      have hEv' : AllFreeBelow 706 ((negFBody.eval (hornDerivable negFBody)).subst hornV (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))) :=
        allFreeBelow_horn_eval negFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 705) (by omega)))
      refine horn_elim_head negFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [negF_eval_subst] at hEv' ⊢
      have hLive : AllFreeBelow 706 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
          (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3))))) (.and (NegF (.var hv0) (.var hv2)) (NegF (.var hv1) (.var hv3)))))))) →
          Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3))))) (.and (NegF (.var hv0) (.var hv2)) (NegF (.var hv1) (.var hv3))))))),
            (Form.eq (.var 1) (pairT (tagT k1 (pairT (.var 10) (.var 11))) (tagT k2 (pairT (.var 12) (.var 13))))).and
              (((NegF (.var 10) (.var 12)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 10) (.var 12)))).and
                ((NegF (.var 11) (.var 13)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 11) (.var 13)))))]
          (.eq (tagT k2 (pairT (.var 12) (.var 13))) (.var 705)) := fun hEvLive => by
        refine exE4_low_head hv0 hv1 hv2 hv3 710 711 712 713 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _))) hCtx706 hG706 hEvLive ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
          negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)),
          negF_subst (z := hv2) (Or.inl (by omega)), negF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega, show (705 : Nat) ≠ hv3 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
          show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (710 : Nat) ≠ hv3 by omega,
          show (711 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv3 by omega, show (712 : Nat) ≠ hv3 by omega]
        exact eqTrans (tag_congr k2 (pair_congr
          (hUse705 (tbV7 10) (tbV7 12) (tbV8 712) (weakHead hIH1)
            (negF_congr (tbV8 710) (tbV8 712) (tbV8 10) (tbV8 712) (eqSymm (pair_injL (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andEL (andER assumeHead))))
          (hUse705 (tbV7 11) (tbV7 13) (tbV8 713) (weakHead hIH2)
            (negF_congr (tbV8 711) (tbV8 713) (tbV8 11) (tbV8 713) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER (andER assumeHead))))))
          (eqSymm (pair_injR (andEL assumeHead)))
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800)
          (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))
          (hDead4 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800)
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800)
          (hDead4 (by omega) hCtx800 hG800)
          (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv')))))))))
          (hDead3 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800)
    have hQStep : ∀ (k1 k2 : Nat) (hk : (k1 = 8 ∧ k2 = 9) ∨ (k1 = 9 ∧ k2 = 8)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
          (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
          (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)), negF_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 11) (tbV7 12)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
        (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx13
      have hCtx800 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hG706 : AllFreeBelow 706 (.eq (tagT k2 (pairT (.var 10) (.var 12))) (.var 705)) :=
        allFreeBelow_eq (termBelow_tagT k2 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 705) (by omega))
      have hG800 : AllFreeBelow 800 (.eq (tagT k2 (pairT (.var 10) (.var 12))) (.var 705)) := allFreeBelow_mono (by omega) hG706
      have hEv' : AllFreeBelow 706 ((negFBody.eval (hornDerivable negFBody)).subst hornV (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))) :=
        allFreeBelow_horn_eval negFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 705) (by omega)))
      refine horn_elim_head negFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [negF_eval_subst] at hEv' ⊢
      have hLive : AllFreeBelow 706 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
          (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2))))) (NegF (.var hv1) (.var hv2)))))) →
          Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2))))) (NegF (.var hv1) (.var hv2))))),
            (Form.eq (.var 1) (pairT (tagT k1 (pairT (.var 10) (.var 11))) (tagT k2 (pairT (.var 10) (.var 12))))).and
              ((NegF (.var 11) (.var 12)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 11) (.var 12))))]
          (.eq (tagT k2 (pairT (.var 10) (.var 12))) (.var 705)) := fun hEvLive => by
        refine exE3_low_head hv0 hv1 hv2 710 711 712 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _)) hCtx706 hG706 hEvLive ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
          negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)), negF_subst (z := hv2) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv2 by omega]
        exact eqTrans (tag_congr k2 (pair_congr (pair_injL (tag_inj (pair_injL (andEL assumeHead))))
          (hUse705 (tbV7 11) (tbV7 12) (tbV8 712) (weakHead hIH)
            (negF_congr (tbV8 711) (tbV8 712) (tbV8 11) (tbV8 712) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER assumeHead)))))
          (eqSymm (pair_injR (andEL assumeHead)))
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800)
          (hDead4 (by omega) hCtx800 hG800) (hDead4 (by omega) hCtx800 hG800)
          (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))))
          (hDead3 (by omega) hCtx800 hG800)
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800) (hDead2 (by omega) hCtx800 hG800)
          (hDead4 (by omega) hCtx800 hG800) (hDead4 (by omega) hCtx800 hG800) (hDead3 (by omega) hCtx800 hG800)
          (hLive (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_trueF 700) (termBelow_falseF 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_trueF 700) (termBelow_falseF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_trueF 700) (termBelow_falseF 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hC
      have hG8 : AllFreeBelow 800 (.eq falseF (.var 705)) := allFreeBelow_eq (termBelow_falseF 800) (tbV8 705)
      refine horn_elim_head negFBody_valid (termBelow_pairT (termBelow_trueF 800) (tbV8 705)) ?_
      rw [negF_eval_subst]
      exact orE10_head (eqSymm (pair_injR assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
        (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
        (hDead4 (by omega) hC8 hG8) (hDead4 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_falseF 700) (termBelow_trueF 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_falseF 700) (termBelow_trueF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_falseF 700) (termBelow_trueF 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hC
      have hG8 : AllFreeBelow 800 (.eq trueF (.var 705)) := allFreeBelow_eq (termBelow_trueF 800) (tbV8 705)
      refine horn_elim_head negFBody_valid (termBelow_pairT (termBelow_falseF 800) (tbV8 705)) ?_
      rw [negF_eval_subst]
      exact orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (eqSymm (pair_injR assumeHead))
        (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
        (hDead4 (by omega) hC8 hG8) (hDead4 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
    · exact hAtStep 2 3 (Or.inl ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
    · exact hAtStep 3 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    · exact hAtStep 4 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · exact hAtStep 5 4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · exact hBinStep 6 7 (Or.inl ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
    · exact hBinStep 7 6 (Or.inr ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
    · exact hQStep 8 9 (Or.inl ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
    · exact hQStep 9 8 (Or.inr ⟨rfl, rfl⟩) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [NegF (.var 0) (.var 2), NegF (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_eq _ _ _ _)) (tbV8 2)) hQ
  simp only [Form.subst, negF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  exact impE h2 assumeHead

theorem negF_unique {Γ : List Form} {a b1 b2 : Term}
    (ha : TermBelow 800 a) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (NegF a b1)) (h2 : Prov Γ (NegF a b2)) : Prov Γ (.eq b1 b2) := by
  have hi := inst012 (Γ := Γ) negF_unique_closed (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_eq _ _ _ _))) ha hb1 hb2
  simp only [Form.subst, negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
    negF_subst (z := 2) (Or.inl (by omega)), negF_subst (z := 906) (Or.inr (by omega)),
    negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 b1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 b2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b1 908 b2 (termBelow_not_mem hb1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem negF_formOk_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (FormOk (.var 0) (.var 1)) (.imp (NegF (.var 1) (.var 2)) (FormOk (.var 0) (.var 2))))))) := by
  let Q : Form := .all 705 (.imp (NegF (.var 1) (.var 705)) (FormOk (.var 0) (.var 705)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h; omega
    · have := negF_boundIn (.var 1) (.var 705) 795 h; omega
    · have := formOk_boundIn (.var 0) (.var 705) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with hn | hf
    · have h1 := (pairT_vars (.var 1) (.var 705) z).mp (hornDerivable_freeVars negFBody_valid _ z hn)
      simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    · have h1 := (pairT_vars (.var 0) (.var 705) z).mp (hornDerivable_freeVars formOkBody_valid _ z hf)
      simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
  have hQ2AtEq : ∀ v a, TermBelow 700 v → TermBelow 700 a →
      Q2At Q v a = .all 705 (.imp (NegF a (.var 705)) (FormOk v (.var 705))) := fun v a hv ha => by
    simp only [Q2At, Q, Form.subst,
      negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
      negF_subst (z := 700) (Or.inl (by omega)), negF_subst (z := 701) (Or.inl (by omega)),
      formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
      formOk_subst (z := 700) (Or.inl (by omega)), formOk_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free v 701 a (termBelow_not_mem hv (by omega))]
  have hUse : ∀ {Δ} {v a b : Term}, TermBelow 700 v → TermBelow 700 a → TermBelow 800 b →
      Prov Δ (.all 705 (.imp (NegF a (.var 705)) (FormOk v (.var 705)))) → Prov Δ (NegF a b) → Prov Δ (FormOk v b) := fun {Δ v a b} hv ha hb hall hn => by
    have hi := allE 705 b _ (safe_of_boundIn_below (allBoundIn_imp (negF_boundIn _ _) (formOk_boundIn _ _)) hb) hall
    simp only [Form.subst, negF_subst (z := 705) (Or.inl (by omega)), formOk_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free v 705 b (termBelow_not_mem hv (by omega)), term_subst_of_not_free a 705 b (termBelow_not_mem ha (by omega))] at hi
    exact impE hi hn
  have hInd : Derives (.all 0 (.all 1 (.imp (FormOk (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed formOkBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval formOkBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((formOkBody.eval (fun u => .and (hornDerivable formOkBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) trueF)))
        (.or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) falseF)))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (eqF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (neqF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (ltF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (geF (.var hv1) (.var hv2))))
              (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (andF (.var hv1) (.var hv2))))
              (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (orF (.var hv1) (.var hv2))))
              (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (allF (.var hv1) (.var hv2))))
              (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (exF (.var hv1) (.var hv2))))
              (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold formOkBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, consT_subst, isConstF_subst (z := hornV) (by omega),
        termOk_subst (z := hornV) (Or.inl (by omega)), horn_subst formOkBody_valid (x := hornV) (Or.inl (by omega)),
        FormOk, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hAtomCase : ∀ (k1 k2 : Nat)
        (hN : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (NegF (tagT k1 (pairT a b)) (tagT k2 (pairT a b))))
        (hOk : ∀ {Δ} {vs a b}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b →
          Prov Δ (.neg (.and (IsConstF a) (IsConstF b))) → Prov Δ (TermOk vs a) → Prov Δ (TermOk vs b) → Prov Δ (FormOk vs (tagT k2 (pairT a b)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hN hOk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
        termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact formOk_congr (tbV8 10) (termBelow_tagT k2 (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 10) (tbV8 705) (eqRefl _)
        (negF_unique (termBelow_tagT k1 (termBelow_pairT (tbV8 11) (tbV8 12))) (termBelow_tagT k2 (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 705) (hN (tbV8 11) (tbV8 12)) assumeHead)
        (hOk (tbV8 10) (tbV8 11) (tbV8 12) (andEL (andER (weakHead assumeHead))) (andEL (andER (andER (weakHead assumeHead)))) (andER (andER (andER (weakHead assumeHead)))))
    have hBinCase : ∀ (k1 k2 : Nat)
        (hN : ∀ {Δ} {a b a' b'}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → Prov Δ (NegF a a') → Prov Δ (NegF b b') → Prov Δ (NegF (tagT k1 (pairT a b)) (tagT k2 (pairT a' b'))))
        (hOk : ∀ {Δ} {vs a b}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b → Prov Δ (FormOk vs a) → Prov Δ (FormOk vs b) → Prov Δ (FormOk vs (tagT k2 (pairT a b)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
          (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
          (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hN hOk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
        (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 705) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx13)
      have hG706 : AllFreeBelow 706 (FormOk (.var 10) (.var 705)) :=
        allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega)))
      refine exE1_low fb2 710 (negF_total (tbV8 10) (tbV8 11) (andEL (andEL (andER (weakHead assumeHead))))) (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _)
        hCtx706 hG706 (allFreeBelow_ex fun z hz => by
          have h1 := (pairT_vars (.var 11) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
      simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (negF_total (tbV8 10) (tbV8 12) (andEL (andER (andER (weakHead (weakHead assumeHead)))))) (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _)
        hCtx711 (allFreeBelow_mono (by omega) hG706) (allFreeBelow_ex fun z hz => by
          have h1 := (pairT_vars (.var 12) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ fb2 by omega]
      exact formOk_congr (tbV8 10) (termBelow_tagT k2 (termBelow_pairT (tbV8 710) (tbV8 711))) (tbV8 10) (tbV8 705) (eqRefl _)
        (negF_unique (termBelow_tagT k1 (termBelow_pairT (tbV8 11) (tbV8 12))) (termBelow_tagT k2 (termBelow_pairT (tbV8 710) (tbV8 711))) (tbV8 705)
          (hN (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 711) (weakHead assumeHead) assumeHead) (weakHead (weakHead assumeHead)))
        (hOk (tbV8 10) (tbV8 710) (tbV8 711)
          (hUse (tbV7 10) (tbV7 11) (tbV8 710) (weakHead (weakHead (weakHead hIH1))) (weakHead assumeHead))
          (hUse (tbV7 10) (tbV7 12) (tbV8 711) (weakHead (weakHead (weakHead hIH2))) assumeHead))
    have hQCase : ∀ (k1 k2 : Nat)
        (hN : ∀ {Δ} {x a a'}, TermBelow 800 x → TermBelow 800 a → TermBelow 800 a' → Prov Δ (NegF a a') → Prov Δ (NegF (tagT k1 (pairT x a)) (tagT k2 (pairT x a'))))
        (hOk : ∀ {Δ} {vs x a}, TermBelow 800 vs → TermBelow 800 x → TermBelow 800 a → Prov Δ (FormOk (consL x vs) a) → Prov Δ (FormOk vs (tagT k2 (pairT x a)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k1 (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hN hOk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k1 (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
        (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 705) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx13)
      have hG706 : AllFreeBelow 706 (FormOk (.var 10) (.var 705)) :=
        allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega)))
      refine exE1_low fb2 710 (negF_total (termBelow_consL (tbV8 11) (tbV8 10)) (tbV8 12) (andEL (andER (weakHead assumeHead))))
        (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx706 hG706
        (allFreeBelow_ex fun z hz => by
          have h1 := (pairT_vars (.var 12) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ fb2 by omega]
      exact formOk_congr (tbV8 10) (termBelow_tagT k2 (termBelow_pairT (tbV8 11) (tbV8 710))) (tbV8 10) (tbV8 705) (eqRefl _)
        (negF_unique (termBelow_tagT k1 (termBelow_pairT (tbV8 11) (tbV8 12))) (termBelow_tagT k2 (termBelow_pairT (tbV8 11) (tbV8 710))) (tbV8 705)
          (hN (tbV8 11) (tbV8 12) (tbV8 710) assumeHead) (weakHead assumeHead))
        (hOk (tbV8 10) (tbV8 11) (tbV8 710)
          (hUse (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12) (tbV8 710) (weakHead (weakHead hIH)) assumeHead))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_trueF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_trueF 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_)
      exact formOk_congr (tbV8 10) (termBelow_falseF 800) (tbV8 10) (tbV8 705) (eqRefl _)
        (negF_unique (termBelow_trueF 800) (termBelow_falseF 800) (tbV8 705) negF_true assumeHead) (formOk_false (tbV8 10))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_falseF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_falseF 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_)
      exact formOk_congr (tbV8 10) (termBelow_trueF 800) (tbV8 10) (tbV8 705) (eqRefl _)
        (negF_unique (termBelow_falseF 800) (termBelow_trueF 800) (tbV8 705) negF_false assumeHead) (formOk_true (tbV8 10))
    · exact hAtomCase 2 3 negF_eq formOk_neq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
    · exact hAtomCase 3 2 negF_neq formOk_eq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    · exact hAtomCase 4 5 negF_lt formOk_ge (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · exact hAtomCase 5 4 negF_ge formOk_lt (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · exact hBinCase 6 7 negF_and formOk_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
    · exact hBinCase 7 6 negF_or formOk_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
    · exact hQCase 8 9 negF_all formOk_ex (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
    · exact hQCase 9 8 negF_ex formOk_all (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [NegF (.var 1) (.var 2), FormOk (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  exact hUse (tbV7 0) (tbV7 1) (tbV8 2) hQ assumeHead

theorem negF_formOk {Γ : List Form} {vs a b : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hok : Prov Γ (FormOk vs a)) (hn : Prov Γ (NegF a b)) : Prov Γ (FormOk vs b) := by
  have hi := inst012 (Γ := Γ) negF_formOk_closed (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (negF_boundIn _ _) (formOk_boundIn _ _))) hvs ha hb
  simp only [Form.subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 908 b (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hok) hn

/-! ## 4. Logical Rank (`RankF`) -/

/-- `RankF A r`: logical rank of NNF formula `A` (0 on atoms/constants, `S (max r1 r2)` on `andF/orF`, `S r1` on `allF/exF`). -/
def rankFBody : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT trueF .zero)))
  (.or (.pure (.eq (.var hornV) (pairT falseF .zero)))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (eqF (.var hv0) (.var hv1)) .zero)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (neqF (.var hv0) (.var hv1)) .zero)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (ltF (.var hv0) (.var hv1)) .zero)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (geF (.var hv0) (.var hv1)) .zero)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pairT (andF (.var hv0) (.var hv1)) (.succ (.var hv4)))))
        (.and (.pure (MaxN (.var hv2) (.var hv3) (.var hv4))) (.and (.req (pairT (.var hv0) (.var hv2))) (.req (pairT (.var hv1) (.var hv3)))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pairT (orF (.var hv0) (.var hv1)) (.succ (.var hv4)))))
        (.and (.pure (MaxN (.var hv2) (.var hv3) (.var hv4))) (.and (.req (pairT (.var hv0) (.var hv2))) (.req (pairT (.var hv1) (.var hv3)))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (allF (.var hv0) (.var hv1)) (.succ (.var hv2)))))
        (.req (pairT (.var hv1) (.var hv2)))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (exF (.var hv0) (.var hv1)) (.succ (.var hv2)))))
        (.req (pairT (.var hv1) (.var hv2)))))))))))))))

theorem rankFBody_valid : rankFBody.Valid [] := by
  have hAt : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pairT (tagT k (pairT (.var hv0) (.var hv1))) .zero))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) valid_term_zero)⟩⟩
  have hBin : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4)))))
      (.and (.pure (MaxN (.var hv2) (.var hv3) (.var hv4))) (.and (.req (pairT (.var hv0) (.var hv2))) (.req (pairT (.var hv1) (.var hv3))))))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_succ (valid_term_var (Or.inr (by simp))))),
       ⟨maxN_valid (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        ⟨valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
         valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩
  have hQ : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))))
      (.req (pairT (.var hv1) (.var hv2))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_succ (valid_term_var (Or.inr (by simp))))),
       valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩
  exact ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 0 valid_term_zero) valid_term_zero),
    ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair (valid_term_tag 1 valid_term_zero) valid_term_zero),
    ⟨hAt 2, ⟨hAt 3, ⟨hAt 4, ⟨hAt 5, ⟨hBin 6, ⟨hBin 7, ⟨hQ 8, hQ 9⟩⟩⟩⟩⟩⟩⟩⟩⟩

def RankF (a r : Term) : Form := hornDerivable rankFBody (pairT a r)

theorem rankF_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (a r s : Term) :
    (RankF a r).subst z s = RankF (a.subst z s) (r.subst z s) := by
  simp only [RankF, horn_subst rankFBody_valid hz, Code.pairT_subst]
theorem rankF_boundIn (a r : Term) : AllBoundIn 800 906 (RankF a r) := hornDerivable_boundIn rankFBody_valid _
theorem rankF_congr {Γ : List Form} {a1 r1 a2 r2 : Term}
    (ha1 : TermBelow 800 a1) (hr1 : TermBelow 800 r1) (ha2 : TermBelow 800 a2) (hr2 : TermBelow 800 r2)
    (h1 : Prov Γ (.eq a1 a2)) (h2 : Prov Γ (.eq r1 r2)) (h : Prov Γ (RankF a1 r1)) : Prov Γ (RankF a2 r2) :=
  hornDerivable_congr rankFBody_valid (termBelow_pairT ha1 hr1) (termBelow_pairT ha2 hr2) (pair_congr h1 h2) h

theorem rankF_eval_subst (u : Term) :
    (rankFBody.eval (hornDerivable rankFBody)).subst hornV u =
    .or (.eq u (pairT trueF .zero))
    (.or (.eq u (pairT falseF .zero))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (eqF (.var hv0) (.var hv1)) .zero))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (neqF (.var hv0) (.var hv1)) .zero))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (ltF (.var hv0) (.var hv1)) .zero))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pairT (geF (.var hv0) (.var hv1)) .zero))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pairT (andF (.var hv0) (.var hv1)) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pairT (orF (.var hv0) (.var hv1)) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (allF (.var hv0) (.var hv1)) (.succ (.var hv2)))) (RankF (.var hv1) (.var hv2))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pairT (exF (.var hv0) (.var hv1)) (.succ (.var hv2)))) (RankF (.var hv1) (.var hv2)))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold rankFBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
    horn_subst rankFBody_valid (x := hornV) (Or.inl (by omega)), RankF, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]

theorem rankF_true {Γ : List Form} : Prov Γ (RankF trueF .zero) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_trueF 800) (termBelow_zero 800)) ?_
  rw [rankF_eval_subst]; exact orIL (eqRefl _)
theorem rankF_false {Γ : List Form} : Prov Γ (RankF falseF .zero) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_falseF 800) (termBelow_zero 800)) ?_
  rw [rankF_eval_subst]; exact orIR (orIL (eqRefl _))

private theorem rankF_at_mk {Γ : List Form} (k : Nat) {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (.ex hv0 (.ex hv1 (.eq (pairT (tagT k (pairT a b)) .zero) (pairT (tagT k (pairT (.var hv0) (.var hv1))) .zero)))) := by
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) ha ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 b _ (allBoundIn_eq _ _ _ _) hb ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem rankF_eq {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (RankF (eqF a b) .zero) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_eqF ha hb) (termBelow_zero 800)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIL (rankF_at_mk 2 ha hb)))
theorem rankF_neq {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (RankF (neqF a b) .zero) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_neqF ha hb) (termBelow_zero 800)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIR (orIL (rankF_at_mk 3 ha hb))))
theorem rankF_lt {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (RankF (ltF a b) .zero) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_ltF ha hb) (termBelow_zero 800)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (rankF_at_mk 4 ha hb)))))
theorem rankF_ge {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b) : Prov Γ (RankF (geF a b) .zero) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_geF ha hb) (termBelow_zero 800)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIL (rankF_at_mk 5 ha hb))))))

private theorem rankF_bin_mk {Γ : List Form} (k : Nat) {a b r1 r2 m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2) (hm : TermBelow 800 m)
    (hmax : Prov Γ (MaxN r1 r2 m)) (h1 : Prov Γ (RankF a r1)) (h2 : Prov Γ (RankF b r2)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k (pairT a b)) (.succ m))
      (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
      (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3)))))))))) := by
  refine exI_b hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _)))))))) ha ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst, rankF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv0 a (termBelow_not_mem hm (by omega))]
  refine exI_b hv1 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _))))))) hb ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst, rankF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free a hv1 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv1 b (termBelow_not_mem hm (by omega))]
  refine exI_b hv2 r1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _)))))) hr1 ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst, rankF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free a hv2 r1 (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 r1 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv2 r1 (termBelow_not_mem hm (by omega))]
  refine exI_b hv3 r2 _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _))))) hr2 ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
    rankF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free a hv3 r2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 r2 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv3 r2 (termBelow_not_mem hm (by omega)), term_subst_of_not_free r1 hv3 r2 (termBelow_not_mem hr1 (by omega))]
  refine exI_b hv4 m _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _)))) hm ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst, rankF_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv4 m (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv4 m (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv4 m (termBelow_not_mem hm (by omega)), term_subst_of_not_free r1 hv4 m (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free r2 hv4 m (termBelow_not_mem hr2 (by omega))]
  exact andI (eqRefl _) (andI hmax (andI h1 h2))

theorem rankF_and {Γ : List Form} {a b r1 r2 m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2) (hm : TermBelow 800 m)
    (hmax : Prov Γ (MaxN r1 r2 m)) (h1 : Prov Γ (RankF a r1)) (h2 : Prov Γ (RankF b r2)) : Prov Γ (RankF (andF a b) (.succ m)) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_andF ha hb) (termBelow_succ hm)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIL (rankF_bin_mk 6 ha hb hr1 hr2 hm hmax h1 h2)))))))

theorem rankF_or {Γ : List Form} {a b r1 r2 m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2) (hm : TermBelow 800 m)
    (hmax : Prov Γ (MaxN r1 r2 m)) (h1 : Prov Γ (RankF a r1)) (h2 : Prov Γ (RankF b r2)) : Prov Γ (RankF (orF a b) (.succ m)) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_orF ha hb) (termBelow_succ hm)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (rankF_bin_mk 7 ha hb hr1 hr2 hm hmax h1 h2))))))))

private theorem rankF_q_mk {Γ : List Form} (k : Nat) {x a r : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hr : TermBelow 800 r) (h1 : Prov Γ (RankF a r)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k (pairT x a)) (.succ r))
      (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))) (RankF (.var hv1) (.var hv2)))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (rankF_boundIn _ _)))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, rankF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r hv0 x (termBelow_not_mem hr (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (rankF_boundIn _ _))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    rankF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r hv1 a (termBelow_not_mem hr (by omega))]
  refine exI_b hv2 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (rankF_boundIn _ _)) hr ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, rankF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv2 r (termBelow_not_mem hx (by omega)), term_subst_of_not_free a hv2 r (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r hv2 r (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h1

theorem rankF_all {Γ : List Form} {x a r : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hr : TermBelow 800 r)
    (h1 : Prov Γ (RankF a r)) : Prov Γ (RankF (allF x a) (.succ r)) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_allF hx ha) (termBelow_succ hr)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (rankF_q_mk 8 hx ha hr h1)))))))))

theorem rankF_ex {Γ : List Form} {x a r : Term} (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hr : TermBelow 800 r)
    (h1 : Prov Γ (RankF a r)) : Prov Γ (RankF (exF x a) (.succ r)) := by
  refine horn_intro rankFBody_valid (termBelow_pairT (termBelow_exF hx ha) (termBelow_succ hr)) ?_
  rw [rankF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (rankF_q_mk 9 hx ha hr h1)))))))))

theorem foldBinR_rankF_zero {Γ : List Form} (k : Nat) (isLt negPol : Bool)
    (hk : (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)) {a b out : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldBinR k isLt negPol a b out)) : Prov Γ (RankF out .zero) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FoldBinR k isLt negPol (.var 0) (.var 1) (.var 2)) (RankF (.var 2) .zero))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    refine orE2_head ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
          (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
            (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))
        (ctxFreeBelow_nil 3) (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_zero 3)))
        (allFreeBelow_or_left (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) ?_
      simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega,
        show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      refine orE (andER (andER assumeHead)) ?_ ?_
      · refine rankF_congr (termBelow_polTrue 800 negPol) (termBelow_zero 800) (tbV8 2) (termBelow_zero 800) (eqSymm (andER assumeHead)) (eqRefl _) ?_
        cases negPol; exact rankF_true; exact rankF_false
      · refine rankF_congr (termBelow_polFalse 800 negPol) (termBelow_zero 800) (tbV8 2) (termBelow_zero 800) (eqSymm (andER assumeHead)) (eqRefl _) ?_
        cases negPol; exact rankF_false; exact rankF_true
    · refine rankF_congr (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) (termBelow_zero 800) (tbV8 2) (termBelow_zero 800) (eqSymm (andER assumeHead)) (eqRefl _) ?_
      rcases hk with rfl | rfl | rfl | rfl
      · exact rankF_eq (tbV8 0) (tbV8 1)
      · exact rankF_neq (tbV8 0) (tbV8 1)
      · exact rankF_lt (tbV8 0) (tbV8 1)
      · exact rankF_ge (tbV8 0) (tbV8 1)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (rankF_boundIn _ _)) ha hb ho
  simp only [Form.subst,
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega),
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)), rankF_subst (z := 2) (Or.inl (by omega)),
    rankF_subst (z := 906) (Or.inr (by omega)), rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 out (termBelow_not_mem hb (by omega))] at hi
  exact impE hi hf

theorem rankF_total_closed : Derives (.all 0 (.all 1 (.imp (FormOk (.var 0) (.var 1)) (.ex fb2 (RankF (.var 1) (.var fb2)))))) := by
  let Q : Form := .ex fb2 (RankF (.var 1) (.var fb2))
  have hBQ : AllBoundIn 702 906 Q := allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.ex, boundVars, List.mem_cons] at hm
    rcases hm with h | h; omega; have := rankF_boundIn (.var 1) (.var fb2) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_ex fun z hz => by
    have h1 := (pairT_vars (.var 1) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
    simp only [Term.vars, List.mem_singleton] at h1
    rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
  have hQ2AtEq : ∀ v a, TermBelow 700 v → TermBelow 700 a → Q2At Q v a = .ex fb2 (RankF a (.var fb2)) := fun v a hv ha => by
    simp only [Q2At, Q, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
      form_subst_ex_ne (show fb2 ≠ 700 by omega), form_subst_ex_ne (show fb2 ≠ 701 by omega),
      rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)),
      rankF_subst (z := 700) (Or.inl (by omega)), rankF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 700 by omega, show fb2 ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 700 by omega]
  refine horn_ind2_closed formOkBody_valid Q hBQ hQ795 hQ2 ?_
  have hEv2 := allFreeBelow_horn_ind_eval formOkBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
      (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
        rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
        · have := p2_freeBelow1 hQ2 z ha.1; omega
        · simp [Term.vars] at hb; omega)]
  have hEvEq : ((formOkBody.eval (fun u => .and (hornDerivable formOkBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) trueF)))
      (.or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) falseF)))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (eqF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (neqF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (ltF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (geF (.var hv1) (.var hv2))))
            (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (andF (.var hv1) (.var hv2))))
            (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                  (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (orF (.var hv1) (.var hv2))))
            (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                  (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (allF (.var hv1) (.var hv2))))
            (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2))))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (exF (.var hv1) (.var hv2))))
            (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold formOkBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
      Form.subst, tagT_subst, Code.pairT_subst, consT_subst, isConstF_subst (z := hornV) (by omega),
      termOk_subst (z := hornV) (Or.inl (by omega)), horn_subst formOkBody_valid (x := hornV) (Or.inl (by omega)),
      FormOk, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
    allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
  have hAtomCase : ∀ (k : Nat) (hMk : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (RankF (tagT k (pairT a b)) .zero)),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
        (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
        (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k hMk hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      isConstF_subst (z := hv0) (by omega), isConstF_subst (z := hv1) (by omega), isConstF_subst (z := hv2) (by omega),
      termOk_subst (z := hv0) (Or.inl (by omega)), termOk_subst (z := hv1) (Or.inl (by omega)), termOk_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
    refine exI_b fb2 .zero _ (rankF_boundIn _ _) (termBelow_zero 800) ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
    exact hMk (tbV8 11) (tbV8 12)
  have hBinCase : ∀ (k : Nat) (hMk : ∀ {Δ} {a b r1 r2 m}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 r1 → TermBelow 800 r2 → TermBelow 800 m →
      Prov Δ (MaxN r1 r2 m) → Prov Δ (RankF a r1) → Prov Δ (RankF b r2) → Prov Δ (RankF (tagT k (pairT a b)) (.succ m))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
        (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
              (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
        (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
              (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))] ((P2 Q).subst 0 (.var 1)) := fun k hMk hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER assumeHead)))
    have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER assumeHead)))
    rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
    have hG13 : AllFreeBelow 13 (.ex fb2 (RankF (tagT k (pairT (.var 11) (.var 12))) (.var fb2))) := allFreeBelow_ex fun z hz => by
      have h1 := (pairT_vars (tagT k (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
      simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    refine exE1_low fb2 13 hIH1 (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx13 hG13
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (.var 11) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx14 => ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega] at hCtx14 ⊢
    refine exE1_low fb2 14 (weakHead hIH2) (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx14 (allFreeBelow_mono (by omega) hG13)
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (.var 12) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx15 => ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ fb2 by omega] at hCtx15 ⊢
    refine exE1_low hv0 15 (maxN_total (tbV8 13) (tbV8 14)) (by omega) ⟨by omega, by omega⟩ (maxN_boundIn _ _ _)
      hCtx15 (allFreeBelow_mono (by omega) hG13)
      (allFreeBelow_ex fun z hz => by
        simp only [MaxN, Form.or, Form.and, Form.le, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
        rcases hz with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> try exact Or.inr (by omega)
        all_goals exact Or.inl rfl) fun _ => ?_
    simp only [maxN_subst, Term.subst, ↓reduceIte, show (13 : Nat) ≠ hv0 by omega, show (14 : Nat) ≠ hv0 by omega]
    refine exI_b fb2 (.succ (.var 15)) _ (rankF_boundIn _ _) (termBelow_succ (tbV8 15)) ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
    exact hMk (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 14) (tbV8 15) assumeHead (weakHead (weakHead assumeHead)) (weakHead assumeHead)
  have hQCase : ∀ (k : Nat) (hMk : ∀ {Δ} {x a r}, TermBelow 800 x → TermBelow 800 a → TermBelow 800 r →
      Prov Δ (RankF a r) → Prov Δ (RankF (tagT k (pairT x a)) (.succ r))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
        (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
        (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k hMk hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      formOk_subst (z := hv0) (Or.inl (by omega)), formOk_subst (z := hv1) (Or.inl (by omega)), formOk_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have hIH := pAt2_use hBQ hQ795 hQ2 (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
    rw [hQ2AtEq _ _ (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12)] at hIH
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
    refine exE1_low fb2 13 hIH (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx13
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (tagT k (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
        simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
        rcases h1 with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
      (allFreeBelow_ex fun z hz => by
        have h1 := (pairT_vars (.var 12) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ fb2 by omega]
    refine exI_b fb2 (.succ (.var 13)) _ (rankF_boundIn _ _) (termBelow_succ (tbV8 13)) ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
    exact hMk (tbV8 11) (tbV8 12) (tbV8 13) assumeHead
  rw [hEvEq] at hEv2 ⊢
  refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_trueF 700) assumeHead ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_trueF 700)]
    refine exI_b fb2 .zero _ (rankF_boundIn _ _) (termBelow_zero 800) ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte]; exact rankF_true
  · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx11 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_falseF 700) assumeHead ?_
    rw [hQ2AtEq _ _ (tbV7 10) (termBelow_falseF 700)]
    refine exI_b fb2 .zero _ (rankF_boundIn _ _) (termBelow_zero 800) ?_
    simp only [rankF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte]; exact rankF_false
  · exact hAtomCase 2 rankF_eq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
  · exact hAtomCase 3 rankF_neq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
  · exact hAtomCase 4 rankF_lt (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
  · exact hAtomCase 5 rankF_ge (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
  · exact hBinCase 6 rankF_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
  · exact hBinCase 7 rankF_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
  · exact hQCase 8 rankF_all (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  · exact hQCase 9 rankF_ex (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))

theorem rankF_total {Γ : List Form} {vs a : Term} (hvs : TermBelow 800 vs) (ha : TermBelow 800 a)
    (hok : Prov Γ (FormOk vs a)) : Prov Γ (.ex fb2 (RankF a (.var fb2))) := by
  have hi := inst01 (Γ := Γ) rankF_total_closed (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (rankF_boundIn _ _))) hvs ha
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega),
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)),
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)),
    rankF_subst (z := 906) (Or.inr (by omega)), rankF_subst (z := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega))] at hi
  exact impE hi hok

theorem rankF_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (RankF (.var 0) (.var 1)) (.imp (RankF (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
  let Q : Form := .all 705 (.imp (RankF (.var 0) (.var 705)) (.eq (.var 1) (.var 705)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h; omega; have := rankF_boundIn (.var 0) (.var 705) 795 h; omega; exact h
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with hr | (rfl | rfl)
    · have h1 := (pairT_vars (.var 0) (.var 705) z).mp (hornDerivable_freeVars rankFBody_valid _ z hr)
      simp only [Term.vars, List.mem_singleton] at h1; rcases h1 with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ2AtEq : ∀ a r, TermBelow 700 a → TermBelow 700 r →
      Q2At Q a r = .all 705 (.imp (RankF a (.var 705)) (.eq r (.var 705))) := fun a r ha hr => by
    simp only [Q2At, Q, Form.subst,
      rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)),
      rankF_subst (z := 700) (Or.inl (by omega)), rankF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 r (termBelow_not_mem ha (by omega))]
  have hUse705 : ∀ {Δ} {a r1 r2 : Term}, TermBelow 700 a → TermBelow 700 r1 → TermBelow 800 r2 →
      Prov Δ (.all 705 (.imp (RankF a (.var 705)) (.eq r1 (.var 705)))) → Prov Δ (RankF a r2) → Prov Δ (.eq r1 r2) := fun {Δ a r1 r2} ha hr1 hr2 hall hr => by
    have hi := allE 705 r2 _ (safe_of_boundIn_below (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_eq _ _ _ _)) hr2) hall
    simp only [Form.subst, rankF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free a 705 r2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free r1 705 r2 (termBelow_not_mem hr1 (by omega))] at hi
    exact impE hi hr
  have hInd : Derives (.all 0 (.all 1 (.imp (RankF (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed rankFBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval rankFBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((rankFBody.eval (fun u => .and (hornDerivable rankFBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.eq (.var 1) (pairT trueF .zero))
        (.or (.eq (.var 1) (pairT falseF .zero))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (eqF (.var hv0) (.var hv1)) .zero))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (neqF (.var hv0) (.var hv1)) .zero))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (ltF (.var hv0) (.var hv1)) .zero))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (geF (.var hv0) (.var hv1)) .zero))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (andF (.var hv0) (.var hv1)) (.succ (.var hv4))))
              (.and (MaxN (.var hv2) (.var hv3) (.var hv4))
              (.and (.and (RankF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                    (.and (RankF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (orF (.var hv0) (.var hv1)) (.succ (.var hv4))))
              (.and (MaxN (.var hv2) (.var hv3) (.var hv4))
              (.and (.and (RankF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                    (.and (RankF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (allF (.var hv0) (.var hv1)) (.succ (.var hv2))))
              (.and (RankF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (exF (.var hv0) (.var hv1)) (.succ (.var hv2))))
              (.and (RankF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold rankFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
        horn_subst rankFBody_valid (x := hornV) (Or.inl (by omega)), RankF, hPAtSub (show hornV ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hDead2 : ∀ {Δ} {k1 k2 : Nat} {u v : Term} {g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) .zero))) :: Δ) g := fun hne hΔ hg =>
      exE2_high_head hv0 hv1 (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL assumeHead))
    have hDead3 : ∀ {Δ} {k1 k2 : Nat} {u v : Term} {r g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))) r))) :: Δ) g := fun hne hΔ hg =>
      exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL (andEL assumeHead)))
    have hDead5 : ∀ {Δ} {k1 k2 : Nat} {u v : Term} {r g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) (.succ (.var hv4)))) r))))) :: Δ) g := fun hne hΔ hg =>
      exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL (andEL assumeHead)))
    have hAtStep : ∀ (k : Nat) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) .zero)))) →
        Prov [.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) .zero)))] ((P2 Q).subst 0 (.var 1)) := fun k hk hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx12
      have hG8 : AllFreeBelow 800 (.eq .zero (.var 705)) := allFreeBelow_eq (termBelow_zero 800) (tbV8 705)
      refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [rankF_eval_subst]
      have hLive : Prov [.ex hv0 (.ex hv1 (.eq (pairT (tagT k (pairT (.var 10) (.var 11))) (.var 705)) (pairT (tagT k (pairT (.var hv0) (.var hv1))) .zero))),
          .eq (.var 1) (pairT (tagT k (pairT (.var 10) (.var 11))) .zero)] (.eq .zero (.var 705)) :=
        exE2_high_head hv0 hv1 (by omega) (by omega) hC8 hG8 (eqSymm (pair_injR assumeHead))
      rcases hk with rfl | rfl | rfl | rfl
      · exact orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead)) hLive
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
      · exact orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) hLive (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
      · exact orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) hLive (hDead2 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
      · exact orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) hLive (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
    have hBinStep : ∀ (k : Nat) (hk : k = 6 ∨ k = 7),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4))
          (.and (.and (RankF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (RankF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4))
          (.and (.and (RankF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (RankF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))))] ((P2 Q).subst 0 (.var 1)) := fun k hk hEvk => by
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (maxN_boundIn _ _ _)) (allBoundIn_and
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
        rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)),
        rankF_subst (z := hv2) (Or.inl (by omega)), rankF_subst (z := hv3) (Or.inl (by omega)), rankF_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER (andER assumeHead))))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH1; rw [hQ2AtEq _ _ (tbV7 11) (tbV7 13)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15)
        (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 14)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 14))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx15
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hG706 : AllFreeBelow 706 (.eq (.succ (.var 14)) (.var 705)) :=
        allFreeBelow_eq (termBelow_succ (termBelow_var (x := 14) (by omega))) (termBelow_var (x := 705) (by omega))
      have hG8 : AllFreeBelow 800 (.eq (.succ (.var 14)) (.var 705)) := allFreeBelow_mono (by omega) hG706
      have hEv' : AllFreeBelow 706 ((rankFBody.eval (hornDerivable rankFBody)).subst hornV (pairT (tagT k (pairT (.var 10) (.var 11))) (.var 705))) :=
        allFreeBelow_horn_eval rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 705) (by omega)))
      refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [rankF_eval_subst] at hEv' ⊢
      have hLive : AllFreeBelow 706 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k (pairT (.var 10) (.var 11))) (.var 705))
          (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3)))))))))) →
          Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
            (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3))))))))),
            (Form.eq (.var 1) (pairT (tagT k (pairT (.var 10) (.var 11))) (.succ (.var 14)))).and
              ((MaxN (.var 12) (.var 13) (.var 14)).and
                (((RankF (.var 10) (.var 12)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 10) (.var 12)))).and
                  ((RankF (.var 11) (.var 13)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 11) (.var 13))))))]
          (.eq (.succ (.var 14)) (.var 705)) := fun hEvLive => by
        refine exE5_low_head hv0 hv1 hv2 hv3 hv4 710 711 712 713 714 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _))))
          hCtx706 hG706 hEvLive ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
          rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)),
          rankF_subst (z := hv2) (Or.inl (by omega)), rankF_subst (z := hv3) (Or.inl (by omega)), rankF_subst (z := hv4) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega, show (705 : Nat) ≠ hv3 by omega, show (705 : Nat) ≠ hv4 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
          show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
          show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (710 : Nat) ≠ hv3 by omega, show (710 : Nat) ≠ hv4 by omega,
          show (711 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv3 by omega, show (711 : Nat) ≠ hv4 by omega,
          show (712 : Nat) ≠ hv3 by omega, show (712 : Nat) ≠ hv4 by omega, show (713 : Nat) ≠ hv4 by omega]
        exact eqTrans (congrSucc (maxN_unique (andEL (andER (weakHead assumeHead)))
          (maxN_congr
            (eqSymm (hUse705 (tbV7 10) (tbV7 12) (tbV8 712) (weakHead hIH1)
              (rankF_congr (tbV8 710) (tbV8 712) (tbV8 10) (tbV8 712) (eqSymm (pair_injL (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andEL (andER (andER assumeHead))))))
            (eqSymm (hUse705 (tbV7 11) (tbV7 13) (tbV8 713) (weakHead hIH2)
              (rankF_congr (tbV8 711) (tbV8 713) (tbV8 11) (tbV8 713) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER (andER (andER assumeHead))))))
            (eqRefl _) (andEL (andER assumeHead)))))
          (eqSymm (pair_injR (andEL assumeHead)))
      rcases hk with rfl | rfl
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))
          (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hDead5 (by omega) hC8 hG8)
          (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv')))))))))
          (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
    have hQStep : ∀ (k : Nat) (hk : k = 8 ∨ k = 9),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2))))
          (.and (RankF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2))))
          (.and (RankF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k hk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)), rankF_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 11) (tbV7 12)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
        (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx13
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hG706 : AllFreeBelow 706 (.eq (.succ (.var 12)) (.var 705)) :=
        allFreeBelow_eq (termBelow_succ (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 705) (by omega))
      have hG8 : AllFreeBelow 800 (.eq (.succ (.var 12)) (.var 705)) := allFreeBelow_mono (by omega) hG706
      have hEv' : AllFreeBelow 706 ((rankFBody.eval (hornDerivable rankFBody)).subst hornV (pairT (tagT k (pairT (.var 10) (.var 11))) (.var 705))) :=
        allFreeBelow_horn_eval rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 705) (by omega)))
      refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [rankF_eval_subst] at hEv' ⊢
      have hLive : AllFreeBelow 706 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k (pairT (.var 10) (.var 11))) (.var 705))
          (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))) (RankF (.var hv1) (.var hv2)))))) →
          Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))) (RankF (.var hv1) (.var hv2))))),
            (Form.eq (.var 1) (pairT (tagT k (pairT (.var 10) (.var 11))) (.succ (.var 12)))).and
              ((RankF (.var 11) (.var 12)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 11) (.var 12))))]
          (.eq (.succ (.var 12)) (.var 705)) := fun hEvLive => by
        refine exE3_low_head hv0 hv1 hv2 710 711 712 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (rankF_boundIn _ _)) hCtx706 hG706 hEvLive ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
          rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)), rankF_subst (z := hv2) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv2 by omega]
        exact eqTrans (congrSucc (hUse705 (tbV7 11) (tbV7 12) (tbV8 712) (weakHead hIH)
          (rankF_congr (tbV8 711) (tbV8 712) (tbV8 11) (tbV8 712) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER assumeHead))))
          (eqSymm (pair_injR (andEL assumeHead)))
      rcases hk with rfl | rfl
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8)
          (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))))
          (hDead3 (by omega) hC8 hG8)
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
          (hLive (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_trueF 700) (termBelow_zero 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_trueF 700) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_trueF 700) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hC
      have hG8 : AllFreeBelow 800 (.eq .zero (.var 705)) := allFreeBelow_eq (termBelow_zero 800) (tbV8 705)
      refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_trueF 800) (tbV8 705)) ?_
      rw [rankF_eval_subst]
      exact orE10_head (eqSymm (pair_injR assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
        (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
        (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_falseF 700) (termBelow_zero 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_falseF 700) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_falseF 700) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hC
      have hG8 : AllFreeBelow 800 (.eq .zero (.var 705)) := allFreeBelow_eq (termBelow_zero 800) (tbV8 705)
      refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_falseF 800) (tbV8 705)) ?_
      rw [rankF_eval_subst]
      exact orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (eqSymm (pair_injR assumeHead))
        (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
        (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
    · exact hAtStep 2 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
    · exact hAtStep 3 (Or.inr (Or.inl rfl)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    · exact hAtStep 4 (Or.inr (Or.inr (Or.inl rfl))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · exact hAtStep 5 (Or.inr (Or.inr (Or.inr rfl))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · exact hBinStep 6 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
    · exact hBinStep 7 (Or.inr rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
    · exact hQStep 8 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
    · exact hQStep 9 (Or.inr rfl) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [RankF (.var 0) (.var 2), RankF (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  exact hUse705 (tbV7 0) (tbV7 1) (tbV8 2) hQ assumeHead

theorem rankF_unique {Γ : List Form} {a r1 r2 : Term}
    (ha : TermBelow 800 a) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (h1 : Prov Γ (RankF a r1)) (h2 : Prov Γ (RankF a r2)) : Prov Γ (.eq r1 r2) := by
  have hi := inst012 (Γ := Γ) rankF_unique_closed (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_eq _ _ _ _))) ha hr1 hr2
  simp only [Form.subst, rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)),
    rankF_subst (z := 2) (Or.inl (by omega)), rankF_subst (z := 906) (Or.inr (by omega)),
    rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 r1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 r2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r1 908 r2 (termBelow_not_mem hr1 (by omega))] at hi
  exact impE (impE hi h1) h2

/-- `NegF` preserves `RankF` identically. -/
theorem rankF_negF_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (NegF (.var 0) (.var 1)) (.imp (RankF (.var 0) (.var 2)) (RankF (.var 1) (.var 2))))))) := by
  let Q : Form := .all 705 (.imp (RankF (.var 0) (.var 705)) (RankF (.var 1) (.var 705)))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h; omega
    · have := rankF_boundIn (.var 0) (.var 705) 795 h; omega
    · have := rankF_boundIn (.var 1) (.var 705) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · have h := (pairT_vars (.var 0) (.var 705) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    · have h := (pairT_vars (.var 1) (.var 705) z).mp (hornDerivable_freeVars rankFBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
  have hQ2AtEq : ∀ a b, TermBelow 700 a → TermBelow 700 b →
      Q2At Q a b = .all 705 (.imp (RankF a (.var 705)) (RankF b (.var 705))) := fun a b ha hb => by
    simp only [Q2At, Q, Form.subst,
      rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)),
      rankF_subst (z := 700) (Or.inl (by omega)), rankF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega))]
  have hUse : ∀ {Δ} {a b r : Term}, TermBelow 700 a → TermBelow 700 b → TermBelow 800 r →
      Prov Δ (.all 705 (.imp (RankF a (.var 705)) (RankF b (.var 705)))) → Prov Δ (RankF a r) → Prov Δ (RankF b r) := fun {Δ a b r} ha hb hr hall h => by
    have hi := allE 705 r _ (safe_of_boundIn_below (allBoundIn_imp (rankF_boundIn _ _) (rankF_boundIn _ _)) hr) hall
    simp only [Form.subst, rankF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free a 705 r (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 705 r (termBelow_not_mem hb (by omega))] at hi
    exact impE hi h
  have hInd : Derives (.all 0 (.all 1 (.imp (NegF (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed negFBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval negFBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb
          · have := p2_freeBelow1 hQ2 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((negFBody.eval (fun u => .and (hornDerivable negFBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.eq (.var 1) (pairT trueF falseF))
        (.or (.eq (.var 1) (pairT falseF trueF))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (eqF (.var hv0) (.var hv1)) (neqF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (neqF (.var hv0) (.var hv1)) (eqF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (ltF (.var hv0) (.var hv1)) (geF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (geF (.var hv0) (.var hv1)) (ltF (.var hv0) (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (andF (.var hv0) (.var hv1)) (orF (.var hv2) (.var hv3))))
              (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                    (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (orF (.var hv0) (.var hv1)) (andF (.var hv2) (.var hv3))))
              (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                    (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (allF (.var hv0) (.var hv1)) (exF (.var hv0) (.var hv2))))
              (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (exF (.var hv0) (.var hv1)) (allF (.var hv0) (.var hv2))))
              (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold negFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, horn_subst negFBody_valid (x := hornV) (Or.inl (by omega)),
        NegF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hDead2 : ∀ {Δ} {k1 k2 : Nat} {u v : Term} {g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) .zero))) :: Δ) g := fun hne hΔ hg =>
      exE2_high_head hv0 hv1 (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL assumeHead))
    have hDead3 : ∀ {Δ} {k1 k2 : Nat} {u v : Term} {r g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))) r))) :: Δ) g := fun hne hΔ hg =>
      exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL (andEL assumeHead)))
    have hDead5 : ∀ {Δ} {k1 k2 : Nat} {u v : Term} {r g : Form}, k1 ≠ k2 → CtxFreeBelow 800 Δ → AllFreeBelow 800 g →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k1 u) v) (pairT (tagT k2 (pairT (.var hv0) (.var hv1))) (.succ (.var hv4)))) r))))) :: Δ) g := fun hne hΔ hg =>
      exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hΔ hg (tag_contra hne (pair_injL (andEL assumeHead)))
    have hAtStep : ∀ (k1 k2 : Nat)
        (hR1 : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (RankF (tagT k1 (pairT a b)) .zero))
        (hR2 : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (RankF (tagT k2 (pairT a b)) .zero)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))) →
        Prov [.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hR1 hR2 hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12)
        (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11))) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      exact rankF_congr (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 11))) (termBelow_zero 800)
        (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705) (eqRefl _)
        (rankF_unique (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (termBelow_zero 800) (tbV8 705) (hR1 (tbV8 10) (tbV8 11)) assumeHead)
        (hR2 (tbV8 10) (tbV8 11))
    have hBinStep : ∀ (k1 k2 : Nat) (hk : (k1 = 6 ∧ k2 = 7) ∨ (k1 = 7 ∧ k2 = 6)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
          (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
          (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hk hEvk => by
      refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)),
        negF_subst (z := hv2) (Or.inl (by omega)), negF_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega),
        hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH1; rw [hQ2AtEq _ _ (tbV7 11) (tbV7 13)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14)
        (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx14
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hG706 : AllFreeBelow 706 (RankF (tagT k2 (pairT (.var 12) (.var 13))) (.var 705)) :=
        allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_tagT k2 (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega)))
      have hG8 : AllFreeBelow 800 (RankF (tagT k2 (pairT (.var 12) (.var 13))) (.var 705)) := allFreeBelow_mono (by omega) hG706
      have hEv' : AllFreeBelow 706 ((rankFBody.eval (hornDerivable rankFBody)).subst hornV (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))) :=
        allFreeBelow_horn_eval rankFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 705) (by omega)))
      refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [rankF_eval_subst] at hEv' ⊢
      have hLive : (∀ {Δ} {a b r1 r2 m}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 r1 → TermBelow 800 r2 → TermBelow 800 m →
          Prov Δ (MaxN r1 r2 m) → Prov Δ (RankF a r1) → Prov Δ (RankF b r2) → Prov Δ (RankF (tagT k2 (pairT a b)) (.succ m))) →
          AllFreeBelow 706 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
            (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3)))))))))) →
          Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
            (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3))))))))),
            (Form.eq (.var 1) (pairT (tagT k1 (pairT (.var 10) (.var 11))) (tagT k2 (pairT (.var 12) (.var 13))))).and
              (((NegF (.var 10) (.var 12)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 10) (.var 12)))).and
                ((NegF (.var 11) (.var 13)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 11) (.var 13)))))]
          (RankF (tagT k2 (pairT (.var 12) (.var 13))) (.var 705)) := fun hMk hEvLive => by
        refine exE5_low_head hv0 hv1 hv2 hv3 hv4 710 711 712 713 714 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _))))
          hCtx706 hG706 hEvLive ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
          rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)),
          rankF_subst (z := hv2) (Or.inl (by omega)), rankF_subst (z := hv3) (Or.inl (by omega)), rankF_subst (z := hv4) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega, show (705 : Nat) ≠ hv3 by omega, show (705 : Nat) ≠ hv4 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
          show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
          show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (710 : Nat) ≠ hv3 by omega, show (710 : Nat) ≠ hv4 by omega,
          show (711 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv3 by omega, show (711 : Nat) ≠ hv4 by omega,
          show (712 : Nat) ≠ hv3 by omega, show (712 : Nat) ≠ hv4 by omega, show (713 : Nat) ≠ hv4 by omega]
        exact rankF_congr (termBelow_tagT k2 (termBelow_pairT (tbV8 12) (tbV8 13))) (termBelow_succ (tbV8 714))
          (termBelow_tagT k2 (termBelow_pairT (tbV8 12) (tbV8 13))) (tbV8 705) (eqRefl _) (eqSymm (pair_injR (andEL assumeHead)))
          (hMk (tbV8 12) (tbV8 13) (tbV8 712) (tbV8 713) (tbV8 714) (andEL (andER assumeHead))
            (hUse (tbV7 10) (tbV7 12) (tbV8 712) (weakHead hIH1)
              (rankF_congr (tbV8 710) (tbV8 712) (tbV8 10) (tbV8 712) (eqSymm (pair_injL (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andEL (andER (andER assumeHead)))))
            (hUse (tbV7 11) (tbV7 13) (tbV8 713) (weakHead hIH2)
              (rankF_congr (tbV8 711) (tbV8 713) (tbV8 11) (tbV8 713) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER (andER (andER assumeHead))))))
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hLive rankF_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))
          (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hDead5 (by omega) hC8 hG8)
          (hLive rankF_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv')))))))))
          (hDead3 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
    have hQStep : ∀ (k1 k2 : Nat) (hk : (k1 = 8 ∧ k2 = 9) ∨ (k1 = 9 ∧ k2 = 8)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
          (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
          (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        negF_subst (z := hv0) (Or.inl (by omega)), negF_subst (z := hv1) (Or.inl (by omega)), negF_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 11) (tbV7 12)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13)
        (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_mono (by omega) hCtx13
      have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hCtx706
      have hG706 : AllFreeBelow 706 (RankF (tagT k2 (pairT (.var 10) (.var 12))) (.var 705)) :=
        allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_tagT k2 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 705) (by omega)))
      have hG8 : AllFreeBelow 800 (RankF (tagT k2 (pairT (.var 10) (.var 12))) (.var 705)) := allFreeBelow_mono (by omega) hG706
      have hEv' : AllFreeBelow 706 ((rankFBody.eval (hornDerivable rankFBody)).subst hornV (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))) :=
        allFreeBelow_horn_eval rankFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 705) (by omega)))
      refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 705)) ?_
      rw [rankF_eval_subst] at hEv' ⊢
      have hLive : (∀ {Δ} {x a r}, TermBelow 800 x → TermBelow 800 a → TermBelow 800 r → Prov Δ (RankF a r) → Prov Δ (RankF (tagT k2 (pairT x a)) (.succ r))) →
          AllFreeBelow 706 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))) (RankF (.var hv1) (.var hv2)))))) →
          Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k1 (pairT (.var 10) (.var 11))) (.var 705))
            (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (.succ (.var hv2)))) (RankF (.var hv1) (.var hv2))))),
            (Form.eq (.var 1) (pairT (tagT k1 (pairT (.var 10) (.var 11))) (tagT k2 (pairT (.var 10) (.var 12))))).and
              ((NegF (.var 11) (.var 12)).and (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var 11) (.var 12))))]
          (RankF (tagT k2 (pairT (.var 10) (.var 12))) (.var 705)) := fun hMk hEvLive => by
        refine exE3_low_head hv0 hv1 hv2 710 711 712 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (rankF_boundIn _ _)) hCtx706 hG706 hEvLive ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
          rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)), rankF_subst (z := hv2) (Or.inl (by omega)),
          Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega,
          show (11 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv2 by omega,
          show (705 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv2 by omega,
          show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
          show (710 : Nat) ≠ hv1 by omega, show (710 : Nat) ≠ hv2 by omega, show (711 : Nat) ≠ hv2 by omega]
        exact rankF_congr (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 12))) (termBelow_succ (tbV8 712))
          (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 12))) (tbV8 705) (eqRefl _) (eqSymm (pair_injR (andEL assumeHead)))
          (hMk (tbV8 10) (tbV8 12) (tbV8 712)
            (hUse (tbV7 11) (tbV7 12) (tbV8 712) (weakHead hIH)
              (rankF_congr (tbV8 711) (tbV8 712) (tbV8 11) (tbV8 712) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER assumeHead))))
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8)
          (hLive rankF_ex (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))))
          (hDead3 (by omega) hC8 hG8)
      · refine orE10_head (tag_contra (by omega) (pair_injL assumeHead)) (tag_contra (by omega) (pair_injL assumeHead))
          (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8) (hDead2 (by omega) hC8 hG8)
          (hDead5 (by omega) hC8 hG8) (hDead5 (by omega) hC8 hG8) (hDead3 (by omega) hC8 hG8)
          (hLive rankF_all (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv'))))))))))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_trueF 700) (termBelow_falseF 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_trueF 700) (termBelow_falseF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_trueF 700) (termBelow_falseF 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)
      exact rankF_congr (termBelow_falseF 800) (termBelow_zero 800) (termBelow_falseF 800) (tbV8 705) (eqRefl _)
        (rankF_unique (termBelow_trueF 800) (termBelow_zero 800) (tbV8 705) rankF_true assumeHead) rankF_false
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_falseF 700) (termBelow_trueF 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_falseF 700) (termBelow_trueF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_falseF 700) (termBelow_trueF 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)
      exact rankF_congr (termBelow_trueF 800) (termBelow_zero 800) (termBelow_trueF 800) (tbV8 705) (eqRefl _)
        (rankF_unique (termBelow_falseF 800) (termBelow_zero 800) (tbV8 705) rankF_false assumeHead) rankF_true
    · exact hAtStep 2 3 rankF_eq rankF_neq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))
    · exact hAtStep 3 2 rankF_neq rankF_eq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    · exact hAtStep 4 5 rankF_lt rankF_ge (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · exact hAtStep 5 4 rankF_ge rankF_lt (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · exact hBinStep 6 7 (Or.inl ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
    · exact hBinStep 7 6 (Or.inr ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
    · exact hQStep 8 9 (Or.inl ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
    · exact hQStep 9 8 (Or.inr ⟨rfl, rfl⟩) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [RankF (.var 0) (.var 2), NegF (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 (weakHead assumeHead)
  exact hUse (tbV7 0) (tbV7 1) (tbV8 2) hQ assumeHead

theorem rankF_negF {Γ : List Form} {a b r : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r)
    (hn : Prov Γ (NegF a b)) (h : Prov Γ (RankF a r)) : Prov Γ (RankF b r) := by
  have hi := inst012 (Γ := Γ) rankF_negF_closed (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_imp (rankF_boundIn _ _) (rankF_boundIn _ _))) ha hb hr
  simp only [Form.subst, negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
    negF_subst (z := 2) (Or.inl (by omega)), negF_subst (z := 906) (Or.inr (by omega)),
    negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)),
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)),
    rankF_subst (z := 2) (Or.inl (by omega)), rankF_subst (z := 906) (Or.inr (by omega)),
    rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 r (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 r (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE hi hn) h

/-- Inversion lemmas for `RankF` on compound formulas (`andF`/`orF`/`allF`/`exF`) giving strict rank decrease. -/
theorem rankF_bin_lt_closed (k : Nat) (hk : k = 6 ∨ k = 7) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (RankF (tagT k (pairT (.var 0) (.var 1))) (.var 2))
      (.imp (RankF (.var 0) (.var 3)) (.imp (RankF (.var 1) (.var 4)) (.and (.lt (.var 3) (.var 2)) (.lt (.var 4) (.var 2))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI (impI ?_)))))))
  have hΓ5 : CtxFreeBelow 5 _ := ctxFreeBelow_cons (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 4) (by omega))))
    (ctxFreeBelow_cons (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (termBelow_var (x := 2) (by omega)))) (ctxFreeBelow_nil 5)))
  refine exE1_low hv0 10 (maxN_total (tbV8 3) (tbV8 4)) (by omega) ⟨by omega, by omega⟩ (maxN_boundIn _ _ _)
    hΓ5 (allFreeBelow_and (allFreeBelow_lt (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 2) (by omega))) (allFreeBelow_lt (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 2) (by omega))))
    (allFreeBelow_ex fun z hz => by
      simp only [MaxN, Form.or, Form.and, Form.le, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
      rcases hz with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> try exact Or.inr (by omega)
      all_goals exact Or.inl rfl) fun _ => ?_
  simp only [maxN_subst, Term.subst, ↓reduceIte, show (3 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega]
  have hRk : Prov [MaxN (.var 3) (.var 4) (.var 10), RankF (.var 1) (.var 4), RankF (.var 0) (.var 3), RankF (tagT k (pairT (.var 0) (.var 1))) (.var 2)]
      (RankF (tagT k (pairT (.var 0) (.var 1))) (.succ (.var 10))) := by
    rcases hk with rfl | rfl
    · exact rankF_and (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 4) (tbV8 10) assumeHead (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    · exact rankF_or (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 4) (tbV8 10) assumeHead (weakHead (weakHead assumeHead)) (weakHead assumeHead)
  have hEq : Prov [MaxN (.var 3) (.var 4) (.var 10), RankF (.var 1) (.var 4), RankF (.var 0) (.var 3), RankF (tagT k (pairT (.var 0) (.var 1))) (.var 2)]
      (.eq (.succ (.var 10)) (.var 2)) :=
    rankF_unique (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) (termBelow_succ (tbV8 10)) (tbV8 2) hRk (weakHead (weakHead (weakHead assumeHead)))
  exact andI (ltRwR (.var 3) hEq (maxN_le_left assumeHead)) (ltRwR (.var 4) hEq (maxN_le_right assumeHead))

theorem rankF_bin_lt {Γ : List Form} (k : Nat) (hk : k = 6 ∨ k = 7) {a b r r1 r2 : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (h : Prov Γ (RankF (tagT k (pairT a b)) r)) (h1 : Prov Γ (RankF a r1)) (h2 : Prov Γ (RankF b r2)) :
    Prov Γ (.and (.lt r1 r) (.lt r2 r)) := by
  have hi := inst01234 (Γ := Γ) (rankF_bin_lt_closed k hk)
    (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))))
    ha hb hr hr1 hr2
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)), rankF_subst (z := 2) (Or.inl (by omega)),
    rankF_subst (z := 3) (Or.inl (by omega)), rankF_subst (z := 4) (Or.inl (by omega)),
    rankF_subst (z := 906) (Or.inr (by omega)), rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)),
    rankF_subst (z := 909) (Or.inr (by omega)), rankF_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 r (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 r1 (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 910 r2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 r (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 909 r1 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 910 r2 (termBelow_not_mem hb (by omega)), term_subst_of_not_free r 909 r1 (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 910 r2 (termBelow_not_mem hr (by omega)), term_subst_of_not_free r1 910 r2 (termBelow_not_mem hr1 (by omega))] at hi
  exact impE (impE (impE hi h) h1) h2

theorem rankF_q_lt {Γ : List Form} (k : Nat) (hk : k = 8 ∨ k = 9) {x a r r1 : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hr : TermBelow 800 r) (hr1 : TermBelow 800 r1)
    (h : Prov Γ (RankF (tagT k (pairT x a)) r)) (h1 : Prov Γ (RankF a r1)) : Prov Γ (.lt r1 r) := by
  have hRk : Prov Γ (RankF (tagT k (pairT x a)) (.succ r1)) := by
    rcases hk with rfl | rfl; exact rankF_all hx ha hr1 h1; exact rankF_ex hx ha hr1 h1
  exact ltRwR r1 (rankF_unique (termBelow_tagT k (termBelow_pairT hx ha)) (termBelow_succ hr1) hr hRk h) (ltSuccSelf r1)

end PAKit.Buchholz
