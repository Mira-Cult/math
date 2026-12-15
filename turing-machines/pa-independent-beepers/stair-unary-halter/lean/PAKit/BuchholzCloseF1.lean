import PAKit.BuchholzCloseT

/-!
# Formula Substitution (`SubstFO`) and Formula Closing (`CloseF`) — Part 1

Defines:
- `SubstFO x w a b` (Horn encoding of `ObjectCon`'s `gSF` formula substitution),
- `CloseF pol env f out` (closing `ObjectCon` formulas under environment `env` at polarity `pol ∈ {0, 1}`
  with eager constant folding at atoms),
and proves:
- `SubstFO` substitution, boundIn, congruence, eval_subst, and all 6 constructors,
- `CloseF` substitution, boundIn, congruence, eval_subst, all 10 constructors,
- `closeF_pol_cases` and per-constructor inversions (`closeF_atom_inv`, `closeF_imp_inv`, `closeF_neg_inv`, `closeF_all_inv`, plus named pos/neg aliases),
- `closeF_isFormO`, `closeF_unique`, `closeF_total` (`closeF_total_pos`, `closeF_total_neg`).
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Peel

set_option autoImplicit false

private theorem consL_vars (a b : Term) (z : Nat) : z ∈ (consL a b).vars ↔ z ∈ a.vars ∨ z ∈ b.vars := by
  simp [consL, consT, pairT_vars, Term.vars]

/-! ## 0. Polarity & Tuple Helpers -/

def polTerm (negPol : Bool) : Term := if negPol then .succ .zero else .zero

theorem termBelow_polTerm (N : Nat) (negPol : Bool) : TermBelow N (polTerm negPol) := by
  cases negPol
  · exact termBelow_zero N
  · exact termBelow_succ (termBelow_zero N)

theorem polTerm_subst (negPol : Bool) (z : Nat) (s : Term) : (polTerm negPol).subst z s = polTerm negPol := by
  cases negPol <;> simp [polTerm, Term.subst]

theorem polTerm_vars (negPol : Bool) (z : Nat) : z ∈ (polTerm negPol).vars ↔ False := by
  cases negPol <;> simp [polTerm, Term.vars]

theorem valid_term_polTerm {bound : List Nat} (negPol : Bool) :
    ∀ z ∈ (polTerm negPol).vars, z = hornV ∨ z ∈ bound := fun z hz => by
  rw [polTerm_vars] at hz; exact False.elim hz

theorem pol_contra {Γ : List Form} {b1 b2 : Bool} (hne : b1 ≠ b2) {q : Form}
    (h : Prov Γ (.eq (polTerm b1) (polTerm b2))) : Prov Γ q := by
  cases b1 <;> cases b2
  · exact absurd rfl hne
  · exact botE (negE (succNeZero .zero) (eqSymm h))
  · exact botE (negE (succNeZero .zero) h)
  · exact absurd rfl hne

theorem pair4_1 {Γ : List Form} {a1 b1 c1 d1 a2 b2 c2 d2 : Term}
    (h : Prov Γ (.eq (pair4T a1 b1 c1 d1) (pair4T a2 b2 c2 d2))) : Prov Γ (.eq a1 a2) :=
  pair_injL (pair_injL (pair_injL h))

theorem pair4_2 {Γ : List Form} {a1 b1 c1 d1 a2 b2 c2 d2 : Term}
    (h : Prov Γ (.eq (pair4T a1 b1 c1 d1) (pair4T a2 b2 c2 d2))) : Prov Γ (.eq b1 b2) :=
  pair_injR (pair_injL (pair_injL h))

theorem pair4_3 {Γ : List Form} {a1 b1 c1 d1 a2 b2 c2 d2 : Term}
    (h : Prov Γ (.eq (pair4T a1 b1 c1 d1) (pair4T a2 b2 c2 d2))) : Prov Γ (.eq c1 c2) :=
  pair_injR (pair_injL h)

theorem pair4_4 {Γ : List Form} {a1 b1 c1 d1 a2 b2 c2 d2 : Term}
    (h : Prov Γ (.eq (pair4T a1 b1 c1 d1) (pair4T a2 b2 c2 d2))) : Prov Γ (.eq d1 d2) :=
  pair_injR h

theorem exE6_low_head {Γ : List Form} {N : Nat} (y1 y2 y3 y4 y5 y6 v1 v2 v3 v4 v5 v6 : Nat) {p q : Form}
    (hy1 : 800 ≤ y1) (hy2 : 800 ≤ y2 ∧ y2 < 906) (hy3 : 800 ≤ y3 ∧ y3 < 906)
    (hy4 : 800 ≤ y4 ∧ y4 < 906) (hy5 : 800 ≤ y5 ∧ y5 < 906) (hy6 : 800 ≤ y6 ∧ y6 < 906)
    (hylt : y1 < y2 ∧ y2 < y3 ∧ y3 < y4 ∧ y4 < y5 ∧ y5 < y6)
    (hv : N ≤ v1 ∧ v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < v5 ∧ v5 < v6 ∧ v6 < 800)
    (hBp : AllBoundIn 800 906 p) (hΓ : CtxFreeBelow N Γ) (hq : AllFreeBelow N q)
    (hp : AllFreeBelow N (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p)))))))
    (hbody : Prov ((((((p.subst y1 (.var v1)).subst y2 (.var v2)).subst y3 (.var v3)).subst y4 (.var v4)).subst y5 (.var v5)).subst y6 (.var v6) :: Γ) q) :
    Prov (.ex y1 (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 p))))) :: Γ) q := by
  refine exE1_low_head y1 v1 hy1 ⟨hv.1, by omega⟩
    (allBoundIn_ex hy2.1 hy2.2 (allBoundIn_ex hy3.1 hy3.2 (allBoundIn_ex hy4.1 hy4.2 (allBoundIn_ex hy5.1 hy5.2 (allBoundIn_ex hy6.1 hy6.2 hBp))))) hΓ hq hp ?_
  rw [form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega), form_subst_ex_ne (by omega)]
  have hp2 : AllFreeBelow (v1 + 1) (.ex y2 (.ex y3 (.ex y4 (.ex y5 (.ex y6 (p.subst y1 (.var v1))))))) := by
    rw [← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega), ← form_subst_ex_ne (by omega)]
    exact allFreeBelow_ex_subst hp hv.1
  exact exE5_low_head y2 y3 y4 y5 y6 v2 v3 v4 v5 v6 hy2.1 hy3 hy4 hy5 hy6 ⟨hylt.2.1, hylt.2.2.1, hylt.2.2.2.1, hylt.2.2.2.2⟩ ⟨by omega, hv.2.2⟩
    (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
    (ctxFreeBelow_mono (by omega) hΓ) (allFreeBelow_mono (by omega) hq) hp2 hbody

/-! ## 1. `SubstFO`: Object-Level Formula Substitution (`gSF`) -/

/-- `SubstFO x w a b`: substituting term `w` for variable `x` in `ObjectCon` formula `a` produces `b`. -/
def substFOBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (eqnO (.var hv2) (.var hv3)) (eqnO (.var hv4) (.var hv5)))))
          (.and (.pure (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)))
                (.pure (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (ltnO (.var hv2) (.var hv3)) (ltnO (.var hv4) (.var hv5)))))
          (.and (.pure (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)))
                (.pure (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (impO (.var hv2) (.var hv3)) (impO (.var hv4) (.var hv5)))))
          (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4)))
                (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (negO (.var hv2)) (negO (.var hv3)))))
          (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv3))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (allO (.var hv0) (.var hv2)) (allO (.var hv0) (.var hv2)))))
          (.and (.pure (IsTermO (.var hv1))) (.pure (IsFormO (.var hv2))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
        (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (allO (.var hv2) (.var hv3)) (allO (.var hv2) (.var hv4)))))
          (.and (.pure (.neg (.eq (.var hv2) (.var hv0))))
                (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))))))

theorem substFOBody_valid : substFOBody.Valid [] := by
  have hAtom : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5))))))
        (.and (.pure (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)))
              (.pure (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_pure_horn substTOBody_valid (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
        valid_pure_horn substTOBody_valid (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨hAtom 0, ⟨hAtom 1,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag 2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 3 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 3 (valid_term_var (Or.inr (by simp))))),
       valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))), valid_pure_horn isFormOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩,
     ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
        valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def SubstFO (x w a b : Term) : Form := hornDerivable substFOBody (pair4T x w a b)

theorem substFO_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (x w a b s : Term) :
    (SubstFO x w a b).subst z s = SubstFO (x.subst z s) (w.subst z s) (a.subst z s) (b.subst z s) := by
  simp only [SubstFO, horn_subst substFOBody_valid hz, Code.pairT_subst]

theorem substFO_boundIn (x w a b : Term) : AllBoundIn 800 906 (SubstFO x w a b) := hornDerivable_boundIn substFOBody_valid _

theorem substFO_congr {Γ : List Form} {x1 w1 a1 b1 x2 w2 a2 b2 : Term}
    (hx1 : TermBelow 800 x1) (hw1 : TermBelow 800 w1) (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1)
    (hx2 : TermBelow 800 x2) (hw2 : TermBelow 800 w2) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (.eq x1 x2)) (h2 : Prov Γ (.eq w1 w2)) (h3 : Prov Γ (.eq a1 a2)) (h4 : Prov Γ (.eq b1 b2))
    (h : Prov Γ (SubstFO x1 w1 a1 b1)) : Prov Γ (SubstFO x2 w2 a2 b2) :=
  hornDerivable_congr substFOBody_valid (termBelow_pair4T hx1 hw1 ha1 hb1) (termBelow_pair4T hx2 hw2 ha2 hb2) (pair4_congr h1 h2 h3 h4) h

theorem substFO_eval_subst (u : Term) :
    (substFOBody.eval (hornDerivable substFOBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.var hv0) (.var hv1) (eqnO (.var hv2) (.var hv3)) (eqnO (.var hv4) (.var hv5))))
          (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.var hv0) (.var hv1) (ltnO (.var hv2) (.var hv3)) (ltnO (.var hv4) (.var hv5))))
          (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.var hv0) (.var hv1) (impO (.var hv2) (.var hv3)) (impO (.var hv4) (.var hv5))))
          (.and (SubstFO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstFO (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair4T (.var hv0) (.var hv1) (negO (.var hv2)) (negO (.var hv3))))
          (SubstFO (.var hv0) (.var hv1) (.var hv2) (.var hv3)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair4T (.var hv0) (.var hv1) (allO (.var hv0) (.var hv2)) (allO (.var hv0) (.var hv2))))
          (.and (IsTermO (.var hv1)) (IsFormO (.var hv2)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pair4T (.var hv0) (.var hv1) (allO (.var hv2) (.var hv3)) (allO (.var hv2) (.var hv4))))
          (.and (.neg (.eq (.var hv2) (.var hv0))) (SubstFO (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold substFOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hornV) (Or.inl (by omega)), isTermO_subst (x := hornV) (Or.inl (by omega)), isFormO_subst (x := hornV) (Or.inl (by omega)),
    horn_subst substFOBody_valid (x := hornV) (Or.inl (by omega)), SubstFO, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]

private theorem substFO_atom_aux {Γ : List Form} (k : Nat) {x w a1 a2 b1 b2 : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (SubstTO x w a1 b1)) (h2 : Prov Γ (SubstTO x w a2 b2)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.eq (pair4T x w (tagT k (pairT a1 a2)) (tagT k (pairT b1 b2))) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
        (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _)))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv0 x (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv0 x (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv0 x (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv0 x (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _))))))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substTO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv1 w (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv1 w (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv1 w (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv1 w (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv2 a1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _)))))) ha1 ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substTO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 a1 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv2 a1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv2 a1 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv2 a1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv2 a1 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv3 a2 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _))))) ha2 ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 a2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv3 a2 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv3 a2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv3 a2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv3 a2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv3 a2 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv4 b1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _)))) hb1 ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv5 ≠ hv4 by omega,
    term_subst_of_not_free x hv4 b1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv4 b1 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv4 b1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv4 b1 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv4 b1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv4 b1 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv5 b2 _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _))) hb2 ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substTO_subst (z := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv5 b2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv5 b2 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv5 b2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv5 b2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv5 b2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv5 b2 (termBelow_not_mem hb2 (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem substFO_eqn {Γ : List Form} {x w a1 a2 b1 b2 : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (SubstTO x w a1 b1)) (h2 : Prov Γ (SubstTO x w a2 b2)) :
    Prov Γ (SubstFO x w (eqnO a1 a2) (eqnO b1 b2)) := by
  refine horn_intro substFOBody_valid (termBelow_pair4T hx hw (termBelow_eqnO ha1 ha2) (termBelow_eqnO hb1 hb2)) ?_
  rw [substFO_eval_subst]; exact orIL (substFO_atom_aux 0 hx hw ha1 ha2 hb1 hb2 h1 h2)

theorem substFO_ltn {Γ : List Form} {x w a1 a2 b1 b2 : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (SubstTO x w a1 b1)) (h2 : Prov Γ (SubstTO x w a2 b2)) :
    Prov Γ (SubstFO x w (ltnO a1 a2) (ltnO b1 b2)) := by
  refine horn_intro substFOBody_valid (termBelow_pair4T hx hw (termBelow_ltnO ha1 ha2) (termBelow_ltnO hb1 hb2)) ?_
  rw [substFO_eval_subst]; exact orIR (orIL (substFO_atom_aux 1 hx hw ha1 ha2 hb1 hb2 h1 h2))

theorem substFO_imp {Γ : List Form} {x w a1 a2 b1 b2 : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (SubstFO x w a1 b1)) (h2 : Prov Γ (SubstFO x w a2 b2)) :
    Prov Γ (SubstFO x w (impO a1 a2) (impO b1 b2)) := by
  refine horn_intro substFOBody_valid (termBelow_pair4T hx hw (termBelow_impO ha1 ha2) (termBelow_impO hb1 hb2)) ?_
  rw [substFO_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (substFO_boundIn _ _ _ _)))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substFO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv0 x (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv0 x (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv0 x (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv0 x (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (substFO_boundIn _ _ _ _))))))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv1 w (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv1 w (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv1 w (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv1 w (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv2 a1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (substFO_boundIn _ _ _ _)))))) ha1 ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 a1 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv2 a1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv2 a1 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv2 a1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv2 a1 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv3 a2 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (substFO_boundIn _ _ _ _))))) ha2 ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substFO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 a2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv3 a2 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv3 a2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv3 a2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv3 a2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv3 a2 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv4 b1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (substFO_boundIn _ _ _ _)))) hb1 ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substFO_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv5 ≠ hv4 by omega,
    term_subst_of_not_free x hv4 b1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv4 b1 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv4 b1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv4 b1 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv4 b1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv4 b1 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv5 b2 _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (substFO_boundIn _ _ _ _))) hb2 ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv5 b2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv5 b2 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv5 b2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv5 b2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv5 b2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv5 b2 (termBelow_not_mem hb2 (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem substFO_neg {Γ : List Form} {x w a b : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (SubstFO x w a b)) : Prov Γ (SubstFO x w (negO a) (negO b)) := by
  refine horn_intro substFOBody_valid (termBelow_pair4T hx hw (termBelow_negO ha) (termBelow_negO hb)) ?_
  rw [substFO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (substFO_boundIn _ _ _ _))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (substFO_boundIn _ _ _ _)))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv1 w (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 w (termBelow_not_mem hb (by omega))]
  refine exI_b hv2 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (substFO_boundIn _ _ _ _))) ha ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substFO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 a (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv3 b _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (substFO_boundIn _ _ _ _)) hb ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv3 b (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) h

theorem substFO_all_eq {Γ : List Form} {x w a : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha : TermBelow 800 a)
    (htw : Prov Γ (IsTermO w)) (hfa : Prov Γ (IsFormO a)) :
    Prov Γ (SubstFO x w (allO x a) (allO x a)) := by
  refine horn_intro substFOBody_valid (termBelow_pair4T hx hw (termBelow_allO hx ha) (termBelow_allO hx ha)) ?_
  rw [substFO_eval_subst]; refine orIR (orIR (orIR (orIR (orIL ?_))))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isFormO_boundIn _))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isFormO_boundIn _)))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv1) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv1 w (termBelow_not_mem ha (by omega))]
  refine exI_b hv2 a _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (isFormO_boundIn _))) ha ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv2) (Or.inl (by omega)), isFormO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 a (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega))]
  exact andI (eqRefl _) (andI htw hfa)

theorem substFO_all_ne {Γ : List Form} {x w y a b : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (hy : TermBelow 800 y) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hne : Prov Γ (.neg (.eq y x))) (h : Prov Γ (SubstFO x w a b)) :
    Prov Γ (SubstFO x w (allO y a) (allO y b)) := by
  refine horn_intro substFOBody_valid (termBelow_pair4T hx hw (termBelow_allO hy ha) (termBelow_allO hy hb)) ?_
  rw [substFO_eval_subst]; refine orIR (orIR (orIR (orIR (orIR ?_))))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (substFO_boundIn _ _ _ _))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substFO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free y hv0 x (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (substFO_boundIn _ _ _ _)))))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free y hv1 w (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv1 w (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 w (termBelow_not_mem hb (by omega))]
  refine exI_b hv2 y _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (substFO_boundIn _ _ _ _))))) hy ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 y (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 y (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free y hv2 y (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv2 y (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 y (termBelow_not_mem hb (by omega))]
  refine exI_b hv3 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (substFO_boundIn _ _ _ _)))) ha ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substFO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv3 a (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free y hv3 a (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv3 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv3 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv4 b _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (substFO_boundIn _ _ _ _))) hb ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substFO_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv4 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv4 b (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free y hv4 b (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv4 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv4 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI hne h)

/-! ## 2. `CloseF`: Polarity-Indexed Formula Closing to Constant-Folded NNF -/

/-- `CloseF pol env f out`: closing `ObjectCon` formula `f` under `env` at polarity `pol ∈ {0, 1}`
    yields NNF formula `out`. `0` is positive, `1` is negative (negated NNF). -/
def closeFBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T .zero (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5))))
          (.and (.pure (CloseT (.var hv0) (.var hv1) (.var hv3)))
            (.and (.pure (CloseT (.var hv0) (.var hv2) (.var hv4)))
                  (.pure (FoldEq (.var hv3) (.var hv4) (.var hv5))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T (.succ .zero) (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5))))
          (.and (.pure (CloseT (.var hv0) (.var hv1) (.var hv3)))
            (.and (.pure (CloseT (.var hv0) (.var hv2) (.var hv4)))
                  (.pure (FoldNeq (.var hv3) (.var hv4) (.var hv5))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T .zero (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5))))
          (.and (.pure (CloseT (.var hv0) (.var hv1) (.var hv3)))
            (.and (.pure (CloseT (.var hv0) (.var hv2) (.var hv4)))
                  (.pure (FoldLt (.var hv3) (.var hv4) (.var hv5))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T (.succ .zero) (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5))))
          (.and (.pure (CloseT (.var hv0) (.var hv1) (.var hv3)))
            (.and (.pure (CloseT (.var hv0) (.var hv2) (.var hv4)))
                  (.pure (FoldGe (.var hv3) (.var hv4) (.var hv5))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
        (.and (.pure (.eq (.var hornV) (pair4T .zero (.var hv0) (impO (.var hv1) (.var hv2)) (orF (.var hv3) (.var hv4)))))
          (.and (.req (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv3)))
                (.req (pair4T .zero (.var hv0) (.var hv2) (.var hv4))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
        (.and (.pure (.eq (.var hornV) (pair4T (.succ .zero) (.var hv0) (impO (.var hv1) (.var hv2)) (andF (.var hv3) (.var hv4)))))
          (.and (.req (pair4T .zero (.var hv0) (.var hv1) (.var hv3)))
                (.req (pair4T (.succ .zero) (.var hv0) (.var hv2) (.var hv4))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (pair4T .zero (.var hv0) (negO (.var hv1)) (.var hv2))))
          (.req (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv2)))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (pair4T (.succ .zero) (.var hv0) (negO (.var hv1)) (.var hv2))))
          (.req (pair4T .zero (.var hv0) (.var hv1) (.var hv2)))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pair4T .zero (.var hv0) (allO (.var hv1) (.var hv2)) (allF (.var hv1) (.var hv3)))))
          (.req (pair4T .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pair4T (.succ .zero) (.var hv0) (allO (.var hv1) (.var hv2)) (exF (.var hv1) (.var hv3)))))
          (.req (pair4T (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))))))))))

theorem closeFBody_valid : closeFBody.Valid [] := by
  have hAtom : ∀ (tagO k : Nat) (isLt negPol : Bool), HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5))))
          (.and (.pure (CloseT (.var hv0) (.var hv1) (.var hv3)))
            (.and (.pure (CloseT (.var hv0) (.var hv2) (.var hv4)))
                  (.pure (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5)))))))))))) := fun tagO k isLt negPol =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_polTerm negPol) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag tagO (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_horn closeTBody_valid (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
        ⟨valid_pure_horn closeTBody_valid (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
         valid_pure_foldBinR k isLt negPol (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hImp : ∀ (negPol : Bool) (outK : Nat), HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
        (.and (.pure (.eq (.var hornV) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4))))))
          (.and (.req (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)))
                (.req (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)))))))))) := fun negPol outK =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_polTerm negPol) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 2 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag outK (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_term_pair4 (valid_term_polTerm (!negPol)) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair4 (valid_term_polTerm negPol) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩
  have hNeg : ∀ (negPol : Bool), HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2))))
          (.req (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2))))))) := fun negPol =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_polTerm negPol) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 3 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
       valid_term_pair4 (valid_term_polTerm (!negPol)) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩
  have hAll : ∀ (negPol : Bool) (outK : Nat), HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3))))))
          (.req (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)))))))) := fun negPol outK =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_polTerm negPol) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 4 (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag outK (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       valid_term_pair4 (valid_term_polTerm negPol)
         (valid_term_cons (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp))))
         (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩
  exact ⟨hAtom 0 2 false false, ⟨hAtom 0 3 false true, ⟨hAtom 1 4 true false, ⟨hAtom 1 5 true true,
    ⟨hImp false 7, ⟨hImp true 6, ⟨hNeg false, ⟨hNeg true, ⟨hAll false 8, hAll true 9⟩⟩⟩⟩⟩⟩⟩⟩⟩

def CloseF (pol env f out : Term) : Form := hornDerivable closeFBody (pair4T pol env f out)

theorem closeF_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (pol env f out s : Term) :
    (CloseF pol env f out).subst z s = CloseF (pol.subst z s) (env.subst z s) (f.subst z s) (out.subst z s) := by
  simp only [CloseF, horn_subst closeFBody_valid hz, Code.pairT_subst]

theorem closeF_boundIn (pol env f out : Term) : AllBoundIn 800 906 (CloseF pol env f out) := hornDerivable_boundIn closeFBody_valid _

theorem closeF_congr {Γ : List Form} {p1 e1 f1 o1 p2 e2 f2 o2 : Term}
    (hp1 : TermBelow 800 p1) (he1 : TermBelow 800 e1) (hf1 : TermBelow 800 f1) (ho1 : TermBelow 800 o1)
    (hp2 : TermBelow 800 p2) (he2 : TermBelow 800 e2) (hf2 : TermBelow 800 f2) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (.eq p1 p2)) (h2 : Prov Γ (.eq e1 e2)) (h3 : Prov Γ (.eq f1 f2)) (h4 : Prov Γ (.eq o1 o2))
    (h : Prov Γ (CloseF p1 e1 f1 o1)) : Prov Γ (CloseF p2 e2 f2 o2) :=
  hornDerivable_congr closeFBody_valid (termBelow_pair4T hp1 he1 hf1 ho1) (termBelow_pair4T hp2 he2 hf2 ho2) (pair4_congr h1 h2 h3 h4) h

theorem closeF_eval_subst (u : Term) :
    (closeFBody.eval (hornDerivable closeFBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T .zero (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldEq (.var hv3) (.var hv4) (.var hv5)))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.succ .zero) (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldNeq (.var hv3) (.var hv4) (.var hv5)))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T .zero (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldLt (.var hv3) (.var hv4) (.var hv5)))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.succ .zero) (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldGe (.var hv3) (.var hv4) (.var hv5)))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pair4T .zero (.var hv0) (impO (.var hv1) (.var hv2)) (orF (.var hv3) (.var hv4))))
          (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv3)) (CloseF .zero (.var hv0) (.var hv2) (.var hv4)))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pair4T (.succ .zero) (.var hv0) (impO (.var hv1) (.var hv2)) (andF (.var hv3) (.var hv4))))
          (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv3)) (CloseF (.succ .zero) (.var hv0) (.var hv2) (.var hv4)))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair4T .zero (.var hv0) (negO (.var hv1)) (.var hv2)))
          (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv2))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair4T (.succ .zero) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (CloseF .zero (.var hv0) (.var hv1) (.var hv2))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair4T .zero (.var hv0) (allO (.var hv1) (.var hv2)) (allF (.var hv1) (.var hv3))))
          (CloseF .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair4T (.succ .zero) (.var hv0) (allO (.var hv1) (.var hv2)) (exF (.var hv1) (.var hv3))))
          (CloseF (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold closeFBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    closeT_subst (z := hornV) (Or.inl (by omega)), foldBinR_subst (z := hornV) (by omega) (by omega),
    horn_subst closeFBody_valid (x := hornV) (Or.inl (by omega)), CloseF, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]

/-! ### `CloseF` Constructors (all 10 clauses) -/

private theorem closeF_atom_aux {Γ : List Form} (tagO k : Nat) (isLt negPol : Bool) {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) (hf : Prov Γ (FoldBinR k isLt negPol a' b' out)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.eq (pair4T (polTerm negPol) env (tagT tagO (pairT a b)) out) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
        (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))) := by
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))))))))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeT_subst (z := hv0) (Or.inl (by omega)), foldBinR_subst (z := hv0) (by omega) (by omega), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv0 env (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 env (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv0 env (termBelow_not_mem ho (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))))))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeT_subst (z := hv1) (Or.inl (by omega)), foldBinR_subst (z := hv1) (by omega) (by omega), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    term_subst_of_not_free env hv1 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv1 a (termBelow_not_mem ho (by omega))]
  refine exI_b hv2 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))))))) hb ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega),
    form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeT_subst (z := hv2) (Or.inl (by omega)), foldBinR_subst (z := hv2) (by omega) (by omega), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    term_subst_of_not_free env hv2 b (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv2 b (termBelow_not_mem ho (by omega))]
  refine exI_b hv3 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))))) ha' ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega),
    form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeT_subst (z := hv3) (Or.inl (by omega)), foldBinR_subst (z := hv3) (by omega) (by omega), Term.subst, ↓reduceIte,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega,
    term_subst_of_not_free env hv3 a' (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv3 a' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv3 a' (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv3 a' (termBelow_not_mem ho (by omega))]
  refine exI_b hv4 b' _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))))) hb' ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeT_subst (z := hv4) (Or.inl (by omega)), foldBinR_subst (z := hv4) (by omega) (by omega), Term.subst, ↓reduceIte, show hv5 ≠ hv4 by omega,
    term_subst_of_not_free env hv4 b' (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv4 b' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv4 b' (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv4 b' (termBelow_not_mem ho (by omega)),
    term_subst_of_not_free a' hv4 b' (termBelow_not_mem ha' (by omega))]
  refine exI_b hv5 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))) ho ?_
  simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeT_subst (z := hv5) (Or.inl (by omega)), foldBinR_subst (z := hv5) (by omega) (by omega), Term.subst, ↓reduceIte,
    term_subst_of_not_free env hv5 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv5 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv5 out (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv5 out (termBelow_not_mem ho (by omega)),
    term_subst_of_not_free a' hv5 out (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv5 out (termBelow_not_mem hb' (by omega))]
  exact andI (eqRefl _) (andI h1 (andI h2 hf))

theorem closeF_eqn_pos {Γ : List Form} {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) (hf : Prov Γ (FoldEq a' b' out)) :
    Prov Γ (CloseF .zero env (eqnO a b) out) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_zero 800) henv (termBelow_eqnO ha hb) ho) ?_
  rw [closeF_eval_subst]; exact orIL (closeF_atom_aux 0 2 false false henv ha hb ha' hb' ho h1 h2 hf)

theorem closeF_eqn_neg {Γ : List Form} {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) (hf : Prov Γ (FoldNeq a' b' out)) :
    Prov Γ (CloseF (.succ .zero) env (eqnO a b) out) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 800)) henv (termBelow_eqnO ha hb) ho) ?_
  rw [closeF_eval_subst]; exact orIR (orIL (closeF_atom_aux 0 3 false true henv ha hb ha' hb' ho h1 h2 hf))

theorem closeF_ltn_pos {Γ : List Form} {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) (hf : Prov Γ (FoldLt a' b' out)) :
    Prov Γ (CloseF .zero env (ltnO a b) out) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_zero 800) henv (termBelow_ltnO ha hb) ho) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIL (closeF_atom_aux 1 4 true false henv ha hb ha' hb' ho h1 h2 hf)))

theorem closeF_ltn_neg {Γ : List Form} {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) (hf : Prov Γ (FoldGe a' b' out)) :
    Prov Γ (CloseF (.succ .zero) env (ltnO a b) out) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 800)) henv (termBelow_ltnO ha hb) ho) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIR (orIL (closeF_atom_aux 1 5 true true henv ha hb ha' hb' ho h1 h2 hf))))

private theorem closeF_imp_aux {Γ : List Form} (negPol : Bool) (outK : Nat) {env a b a' b' : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (CloseF (polTerm (!negPol)) env a a')) (h2 : Prov Γ (CloseF (polTerm negPol) env b b')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
      (.and (.eq (pair4T (polTerm negPol) env (impO a b) (tagT outK (pairT a' b')))
                 (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
        (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))) := by
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))))))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv0 env (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 env (termBelow_not_mem hb (by omega)), term_subst_of_not_free a' hv0 env (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free b' hv0 env (termBelow_not_mem hb' (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)))))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
    form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free env hv1 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega)), term_subst_of_not_free a' hv1 a (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free b' hv1 a (termBelow_not_mem hb' (by omega))]
  refine exI_b hv2 b _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))))) hb ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
    form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free env hv2 b (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega)), term_subst_of_not_free a' hv2 b (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free b' hv2 b (termBelow_not_mem hb' (by omega))]
  refine exI_b hv3 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)))) ha' ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free env hv3 a' (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv3 a' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv3 a' (termBelow_not_mem hb (by omega)), term_subst_of_not_free a' hv3 a' (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free b' hv3 a' (termBelow_not_mem hb' (by omega))]
  refine exI_b hv4 b' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))) hb' ?_
  simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free env hv4 b' (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv4 b' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv4 b' (termBelow_not_mem hb (by omega)), term_subst_of_not_free a' hv4 b' (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free b' hv4 b' (termBelow_not_mem hb' (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem closeF_imp_pos {Γ : List Form} {env a b a' b' : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (CloseF (.succ .zero) env a a')) (h2 : Prov Γ (CloseF .zero env b b')) :
    Prov Γ (CloseF .zero env (impO a b) (orF a' b')) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_zero 800) henv (termBelow_impO ha hb) (termBelow_orF ha' hb')) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (closeF_imp_aux false 7 henv ha hb ha' hb' h1 h2)))))

theorem closeF_imp_neg {Γ : List Form} {env a b a' b' : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (CloseF .zero env a a')) (h2 : Prov Γ (CloseF (.succ .zero) env b b')) :
    Prov Γ (CloseF (.succ .zero) env (impO a b) (andF a' b')) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 800)) henv (termBelow_impO ha hb) (termBelow_andF ha' hb')) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIL (closeF_imp_aux true 6 henv ha hb ha' hb' h1 h2))))))

private theorem closeF_neg_aux {Γ : List Form} (negPol : Bool) {env a out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (polTerm (!negPol)) env a out)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2
      (.and (.eq (pair4T (polTerm negPol) env (negO a) out) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
        (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))) := by
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _)))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv0 env (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv0 env (termBelow_not_mem ho (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free env hv1 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv1 a (termBelow_not_mem ho (by omega))]
  refine exI_b hv2 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _)) ho ?_
  simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free env hv2 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv2 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv2 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) h

theorem closeF_neg_pos {Γ : List Form} {env a out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (.succ .zero) env a out)) : Prov Γ (CloseF .zero env (negO a) out) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_zero 800) henv (termBelow_negO ha) ho) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIL (closeF_neg_aux false henv ha ho h)))))))

theorem closeF_neg_neg {Γ : List Form} {env a out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF .zero env a out)) : Prov Γ (CloseF (.succ .zero) env (negO a) out) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 800)) henv (termBelow_negO ha) ho) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (closeF_neg_aux true henv ha ho h))))))))

private theorem closeF_all_aux {Γ : List Form} (negPol : Bool) (outK : Nat) {env v a a' : Term}
    (henv : TermBelow 800 env) (hv : TermBelow 800 v) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (h : Prov Γ (CloseF (polTerm negPol) (consL (bindVar v) env) a a')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.eq (pair4T (polTerm negPol) env (allO v a) (tagT outK (pairT v a')))
                 (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
        (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))) := by
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _))))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv0 env (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free a hv0 env (termBelow_not_mem ha (by omega)), term_subst_of_not_free a' hv0 env (termBelow_not_mem ha' (by omega))]
  refine exI_b hv1 v _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _)))) hv ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free env hv1 v (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv1 v (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free a hv1 v (termBelow_not_mem ha (by omega)), term_subst_of_not_free a' hv1 v (termBelow_not_mem ha' (by omega))]
  refine exI_b hv2 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _))) ha ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free env hv2 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv2 a (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free a' hv2 a (termBelow_not_mem ha' (by omega))]
  refine exI_b hv3 a' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _)) ha' ?_
  simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free env hv3 a' (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv3 a' (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free a hv3 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free a' hv3 a' (termBelow_not_mem ha' (by omega))]
  exact andI (eqRefl _) h

theorem closeF_all_pos {Γ : List Form} {env v a a' : Term}
    (henv : TermBelow 800 env) (hv : TermBelow 800 v) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (h : Prov Γ (CloseF .zero (consL (bindVar v) env) a a')) :
    Prov Γ (CloseF .zero env (allO v a) (allF v a')) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_zero 800) henv (termBelow_allO hv ha) (termBelow_allF hv ha')) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (closeF_all_aux false 8 henv hv ha ha' h)))))))))

theorem closeF_all_neg {Γ : List Form} {env v a a' : Term}
    (henv : TermBelow 800 env) (hv : TermBelow 800 v) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (h : Prov Γ (CloseF (.succ .zero) (consL (bindVar v) env) a a')) :
    Prov Γ (CloseF (.succ .zero) env (allO v a) (exF v a')) := by
  refine horn_intro closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 800)) henv (termBelow_allO hv ha) (termBelow_exF hv ha')) ?_
  rw [closeF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (closeF_all_aux true 9 henv hv ha ha' h)))))))))

/-! ### `CloseF` Polarity Cases & Per-Constructor Inversions -/

theorem closeF_pol_cases {Γ : List Form} {pol env f out : Term}
    (hpol : TermBelow 800 pol) (henv : TermBelow 800 env) (hf : TermBelow 800 f) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF pol env f out)) : Prov Γ (.or (.eq pol .zero) (.eq pol (.succ .zero))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3))
      (.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hQ : AllFreeBelow 800 (.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero))) :=
      allFreeBelow_or (allFreeBelow_eq (tbV8 0) (termBelow_zero 800)) (allFreeBelow_eq (tbV8 0) (termBelow_succ (termBelow_zero 800)))
    refine horn_elim_head closeFBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 3)) ?_
    rw [closeF_eval_subst]
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIL (pair4_1 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIR (pair4_1 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIL (pair4_1 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIR (pair4_1 (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIL (pair4_1 (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIR (pair4_1 (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIL (pair4_1 (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIR (pair4_1 (andEL assumeHead)))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIL (pair4_1 (andEL assumeHead)))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ (orIR (pair4_1 (andEL assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_or (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))) hpol henv hf ho
  simp only [Form.subst, form_subst_or,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free pol 907 env (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 908 f (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 909 out (termBelow_not_mem hpol (by omega)), term_subst_of_not_free env 908 f (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free f 909 out (termBelow_not_mem hf (by omega))] at hi
  exact impE hi h

theorem closeF_atom_inv {Γ : List Form} (tagO k : Nat) (isLt negPol : Bool)
    (hk : (tagO = 0 ∧ k = 2 ∧ isLt = false ∧ negPol = false) ∨
          (tagO = 0 ∧ k = 3 ∧ isLt = false ∧ negPol = true) ∨
          (tagO = 1 ∧ k = 4 ∧ isLt = true ∧ negPol = false) ∨
          (tagO = 1 ∧ k = 5 ∧ isLt = true ∧ negPol = true))
    {env a b out : Term} (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (polTerm negPol) env (tagT tagO (pairT a b)) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseT env a (.var fb2)) (.and (CloseT env b (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) out))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (polTerm negPol) (.var 0) (tagT tagO (pairT (.var 1) (.var 2))) (.var 3))
      (.ex fb2 (.ex fb3 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (.and (CloseT (.var 0) (.var 2) (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) (.var 3))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hQ4 : AllFreeBelow 4 (.ex fb2 (.ex fb3 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (.and (CloseT (.var 0) (.var 2) (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) (.var 3)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
        rcases hz.1 with h1 | h2 | h3
        · have h := (pair3T_vars (.var 0) (.var 1) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair3T_vars (.var 0) (.var 2) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
        · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 3) z h3 with h | h | h <;> simp [Term.vars] at h
          · exact Or.inl h
          · exact absurd h hz.2
          · exact Or.inr (by omega)
    have hQ8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hQ4
    have hEv4 := allFreeBelow_horn_eval closeFBody_valid (termBelow_pair4T (termBelow_polTerm 4 negPol) (termBelow_var (x := 0) (by omega))
      (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) (termBelow_var (x := 3) (by omega)))
    refine horn_elim_head closeFBody_valid (termBelow_pair4T (termBelow_polTerm 800 negPol) (tbV8 0) (termBelow_tagT tagO (termBelow_pairT (tbV8 1) (tbV8 2))) (tbV8 3)) ?_
    rw [closeF_eval_subst] at hEv4 ⊢
    have hMatch : AllFreeBelow 4 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.eq (pair4T (polTerm negPol) (.var 0) (tagT tagO (pairT (.var 1) (.var 2))) (.var 3))
                   (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
          (.and (.eq (pair4T (polTerm negPol) (.var 0) (tagT tagO (pairT (.var 1) (.var 2))) (.var 3))
                     (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
            (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))]
          (.ex fb2 (.ex fb3 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (.and (CloseT (.var 0) (.var 2) (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) (.var 3)))))) := fun hEvk => by
      refine exE6_low_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))))
        (ctxFreeBelow_nil 4) hQ4 hEvk ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
        foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega),
        Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega, show (0 : Nat) ≠ hv5 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega, show (2 : Nat) ≠ hv5 by omega,
        show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv4 by omega, show (3 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega]
      refine exI_b fb2 (.var 13) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))) (tbV8 13) ?_
      simp only [form_subst_ex_ne (show fb3 ≠ fb2 by omega), form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldBinR_subst (z := fb2) (by omega) (by omega),
        Term.subst, ↓reduceIte, show fb3 ≠ fb2 by omega, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega]
      refine exI_b fb3 (.var 14) _ (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))) (tbV8 14) ?_
      simp only [form_subst_and, closeT_subst (z := fb3) (Or.inl (by omega)), foldBinR_subst (z := fb3) (by omega) (by omega),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega]
      exact andI (closeT_congr (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 0) (tbV8 1) (tbV8 13) (eqSymm (pair4_2 (andEL assumeHead))) (eqSymm (pair_injL (tag_inj (pair4_3 (andEL assumeHead))))) (eqRefl _) (andEL (andER assumeHead)))
        (andI (closeT_congr (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 0) (tbV8 2) (tbV8 14) (eqSymm (pair4_2 (andEL assumeHead))) (eqSymm (pair_injR (tag_inj (pair4_3 (andEL assumeHead))))) (eqRefl _) (andEL (andER (andER assumeHead))))
          (foldBinR_congr k isLt negPol (tbV8 13) (tbV8 14) (tbV8 15) (tbV8 13) (tbV8 14) (tbV8 3) (eqRefl _) (eqRefl _) (eqSymm (pair4_4 (andEL assumeHead))) (andER (andER (andER assumeHead)))))
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact hMatch (allFreeBelow_or_left hEv4)
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := true) (b2 := false) (by decide) (pair4_1 (andEL assumeHead)))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := false) (b2 := true) (by decide) (pair4_1 (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right hEv4))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv4)))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := true) (b2 := false) (by decide) (pair4_1 (andEL assumeHead)))
    · rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
      · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := false) (b2 := true) (by decide) (pair4_1 (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv4))))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8
        (tag_contra (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (pair4_3 (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8
        (tag_contra (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (pair4_3 (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8
        (tag_contra (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (pair4_3 (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8
        (tag_contra (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (pair4_3 (andEL assumeHead)))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8
        (tag_contra (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (pair4_3 (andEL assumeHead)))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8
        (tag_contra (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (pair4_3 (andEL assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (closeF_boundIn _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))))) henv ha hb ho
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega),
    form_subst_ex_ne (show fb3 ≠ 0 by omega), form_subst_ex_ne (show fb3 ≠ 1 by omega), form_subst_ex_ne (show fb3 ≠ 2 by omega), form_subst_ex_ne (show fb3 ≠ 3 by omega),
    form_subst_ex_ne (show fb3 ≠ 906 by omega), form_subst_ex_ne (show fb3 ≠ 907 by omega), form_subst_ex_ne (show fb3 ≠ 908 by omega), form_subst_ex_ne (show fb3 ≠ 909 by omega),
    form_subst_and, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)),
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega), foldBinR_subst (z := 3) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega), foldBinR_subst (z := 909) (by omega) (by omega),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega,
    show fb3 ≠ 0 by omega, show fb3 ≠ 1 by omega, show fb3 ≠ 2 by omega, show fb3 ≠ 3 by omega,
    show fb3 ≠ 906 by omega, show fb3 ≠ 907 by omega, show fb3 ≠ 908 by omega, show fb3 ≠ 909 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 b (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 909 out (termBelow_not_mem hb (by omega))] at hi
  exact impE hi h

theorem closeF_eqn_pos_inv {Γ : List Form} {env a b out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF .zero env (eqnO a b) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseT env a (.var fb2)) (.and (CloseT env b (.var fb3)) (FoldEq (.var fb2) (.var fb3) out))))) :=
  closeF_atom_inv 0 2 false false (Or.inl ⟨rfl, rfl, rfl, rfl⟩) henv ha hb ho h

theorem closeF_eqn_neg_inv {Γ : List Form} {env a b out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (.succ .zero) env (eqnO a b) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseT env a (.var fb2)) (.and (CloseT env b (.var fb3)) (FoldNeq (.var fb2) (.var fb3) out))))) :=
  closeF_atom_inv 0 3 false true (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) henv ha hb ho h

theorem closeF_ltn_pos_inv {Γ : List Form} {env a b out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF .zero env (ltnO a b) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseT env a (.var fb2)) (.and (CloseT env b (.var fb3)) (FoldLt (.var fb2) (.var fb3) out))))) :=
  closeF_atom_inv 1 4 true false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) henv ha hb ho h

theorem closeF_ltn_neg_inv {Γ : List Form} {env a b out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (.succ .zero) env (ltnO a b) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseT env a (.var fb2)) (.and (CloseT env b (.var fb3)) (FoldGe (.var fb2) (.var fb3) out))))) :=
  closeF_atom_inv 1 5 true true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) henv ha hb ho h

theorem closeF_imp_inv {Γ : List Form} (negPol : Bool) {env a b out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (polTerm negPol) env (impO a b) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseF (polTerm (!negPol)) env a (.var fb2))
      (.and (CloseF (polTerm negPol) env b (.var fb3)) (.eq out (tagT (if negPol then 6 else 7) (pairT (.var fb2) (.var fb3)))))))) := by
  let outK : Nat := if negPol then 6 else 7
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (polTerm negPol) (.var 0) (impO (.var 1) (.var 2)) (.var 3))
      (.ex fb2 (.ex fb3 (.and (CloseF (polTerm (!negPol)) (.var 0) (.var 1) (.var fb2))
        (.and (CloseF (polTerm negPol) (.var 0) (.var 2) (.var fb3)) (.eq (.var 3) (tagT outK (pairT (.var fb2) (.var fb3))))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hQ4 : AllFreeBelow 4 (.ex fb2 (.ex fb3 (.and (CloseF (polTerm (!negPol)) (.var 0) (.var 1) (.var fb2))
        (.and (CloseF (polTerm negPol) (.var 0) (.var 2) (.var fb3)) (.eq (.var 3) (tagT outK (pairT (.var fb2) (.var fb3)))))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz.1 with h1 | h2 | rfl | rfl | rfl
        · have h := (pair4T_vars (polTerm (!negPol)) (.var 0) (.var 1) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
          simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h
          rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair4T_vars (polTerm negPol) (.var 0) (.var 2) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
          simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h
          rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
        · exact Or.inr (by omega)
        · exact Or.inl rfl
        · exact absurd rfl hz.2
    have hQ8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hQ4
    have hEv4 := allFreeBelow_horn_eval closeFBody_valid (termBelow_pair4T (termBelow_polTerm 4 negPol) (termBelow_var (x := 0) (by omega))
      (termBelow_impO (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 3) (by omega)))
    refine horn_elim_head closeFBody_valid (termBelow_pair4T (termBelow_polTerm 800 negPol) (tbV8 0) (termBelow_impO (tbV8 1) (tbV8 2)) (tbV8 3)) ?_
    rw [closeF_eval_subst] at hEv4 ⊢
    have hMatch : AllFreeBelow 4 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
        (.and (.eq (pair4T (polTerm negPol) (.var 0) (impO (.var 1) (.var 2)) (.var 3))
                   (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
          (.and (.eq (pair4T (polTerm negPol) (.var 0) (impO (.var 1) (.var 2)) (.var 3))
                     (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
            (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))]
          (.ex fb2 (.ex fb3 (.and (CloseF (polTerm (!negPol)) (.var 0) (.var 1) (.var fb2))
            (.and (CloseF (polTerm negPol) (.var 0) (.var 2) (.var fb3)) (.eq (.var 3) (tagT outK (pairT (.var fb2) (.var fb3)))))))) := fun hEvk => by
      refine exE5_low_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)))
        (ctxFreeBelow_nil 4) hQ4 hEvk ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        closeF_subst (z := hv3) (Or.inl (by omega)), closeF_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega,
        show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega]
      refine exI_b fb2 (.var 13) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))) (tbV8 13) ?_
      simp only [form_subst_ex_ne (show fb3 ≠ fb2 by omega), form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb3 ≠ fb2 by omega,
        show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega]
      refine exI_b fb3 (.var 14) _ (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) (tbV8 14) ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega]
      exact andI (closeF_congr (termBelow_polTerm 800 (!negPol)) (tbV8 10) (tbV8 11) (tbV8 13) (termBelow_polTerm 800 (!negPol)) (tbV8 0) (tbV8 1) (tbV8 13)
          (eqRefl _) (eqSymm (pair4_2 (andEL assumeHead))) (eqSymm (pair_injL (tag_inj (pair4_3 (andEL assumeHead))))) (eqRefl _) (andEL (andER assumeHead)))
        (andI (closeF_congr (termBelow_polTerm 800 negPol) (tbV8 10) (tbV8 12) (tbV8 14) (termBelow_polTerm 800 negPol) (tbV8 0) (tbV8 2) (tbV8 14)
          (eqRefl _) (eqSymm (pair4_2 (andEL assumeHead))) (eqSymm (pair_injR (tag_inj (pair4_3 (andEL assumeHead))))) (eqRefl _) (andER (andER assumeHead))) (pair4_4 (andEL assumeHead)))
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · cases negPol
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv4)))))
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := true) (b2 := false) (by decide) (pair4_1 (andEL assumeHead)))
    · cases negPol
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := false) (b2 := true) (by decide) (pair4_1 (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv4))))))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (closeF_boundIn _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))))) henv ha hb ho
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega),
    form_subst_ex_ne (show fb3 ≠ 0 by omega), form_subst_ex_ne (show fb3 ≠ 1 by omega), form_subst_ex_ne (show fb3 ≠ 2 by omega), form_subst_ex_ne (show fb3 ≠ 3 by omega),
    form_subst_ex_ne (show fb3 ≠ 906 by omega), form_subst_ex_ne (show fb3 ≠ 907 by omega), form_subst_ex_ne (show fb3 ≠ 908 by omega), form_subst_ex_ne (show fb3 ≠ 909 by omega),
    form_subst_and, polTerm_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega,
    show fb3 ≠ 0 by omega, show fb3 ≠ 1 by omega, show fb3 ≠ 2 by omega, show fb3 ≠ 3 by omega,
    show fb3 ≠ 906 by omega, show fb3 ≠ 907 by omega, show fb3 ≠ 908 by omega, show fb3 ≠ 909 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 b (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 909 out (termBelow_not_mem hb (by omega))] at hi
  exact impE hi h

theorem closeF_imp_pos_inv {Γ : List Form} {env a b out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF .zero env (impO a b) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseF (.succ .zero) env a (.var fb2)) (.and (CloseF .zero env b (.var fb3)) (.eq out (orF (.var fb2) (.var fb3))))))) :=
  closeF_imp_inv false henv ha hb ho h

theorem closeF_imp_neg_inv {Γ : List Form} {env a b out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (.succ .zero) env (impO a b) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseF .zero env a (.var fb2)) (.and (CloseF (.succ .zero) env b (.var fb3)) (.eq out (andF (.var fb2) (.var fb3))))))) :=
  closeF_imp_inv true henv ha hb ho h

theorem closeF_neg_inv {Γ : List Form} (negPol : Bool) {env a out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (polTerm negPol) env (negO a) out)) :
    Prov Γ (CloseF (polTerm (!negPol)) env a out) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseF (polTerm negPol) (.var 0) (negO (.var 1)) (.var 2))
      (CloseF (polTerm (!negPol)) (.var 0) (.var 1) (.var 2)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hQ3 : AllFreeBelow 3 (CloseF (polTerm (!negPol)) (.var 0) (.var 1) (.var 2)) :=
      allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_polTerm 3 (!negPol)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))
    have hQ8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hQ3
    have hEv3 := allFreeBelow_horn_eval closeFBody_valid (termBelow_pair4T (termBelow_polTerm 3 negPol) (termBelow_var (x := 0) (by omega)) (termBelow_negO (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega)))
    refine horn_elim_head closeFBody_valid (termBelow_pair4T (termBelow_polTerm 800 negPol) (tbV8 0) (termBelow_negO (tbV8 1)) (tbV8 2)) ?_
    rw [closeF_eval_subst] at hEv3 ⊢
    have hMatch : AllFreeBelow 3 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pair4T (polTerm negPol) (.var 0) (negO (.var 1)) (.var 2)) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
        (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pair4T (polTerm negPol) (.var 0) (negO (.var 1)) (.var 2)) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))] (CloseF (polTerm (!negPol)) (.var 0) (.var 1) (.var 2)) := fun hEvk => by
      refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _)) (ctxFreeBelow_nil 3) hQ3 hEvk ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
      exact closeF_congr (termBelow_polTerm 800 (!negPol)) (tbV8 10) (tbV8 11) (tbV8 12) (termBelow_polTerm 800 (!negPol)) (tbV8 0) (tbV8 1) (tbV8 2)
        (eqRefl _) (eqSymm (pair4_2 (andEL assumeHead))) (eqSymm (tag_inj (pair4_3 (andEL assumeHead)))) (eqSymm (pair4_4 (andEL assumeHead))) (andER assumeHead)
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · cases negPol
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv3)))))))
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := true) (b2 := false) (by decide) (pair4_1 (andEL assumeHead)))
    · cases negPol
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := false) (b2 := true) (by decide) (pair4_1 (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv3))))))))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) henv ha ho
  simp only [Form.subst, polTerm_subst, tagT_subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free env 907 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free a 908 out (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem closeF_neg_pos_inv {Γ : List Form} {env a out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF .zero env (negO a) out)) : Prov Γ (CloseF (.succ .zero) env a out) :=
  closeF_neg_inv false henv ha ho h

theorem closeF_neg_neg_inv {Γ : List Form} {env a out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (.succ .zero) env (negO a) out)) : Prov Γ (CloseF .zero env a out) :=
  closeF_neg_inv true henv ha ho h

theorem closeF_all_inv {Γ : List Form} (negPol : Bool) {env v a out : Term}
    (henv : TermBelow 800 env) (hv : TermBelow 800 v) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (polTerm negPol) env (allO v a) out)) :
    Prov Γ (.ex fb2 (.and (CloseF (polTerm negPol) (consL (bindVar v) env) a (.var fb2))
      (.eq out (tagT (if negPol then 9 else 8) (pairT v (.var fb2)))))) := by
  let outK : Nat := if negPol then 9 else 8
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (polTerm negPol) (.var 0) (allO (.var 1) (.var 2)) (.var 3))
      (.ex fb2 (.and (CloseF (polTerm negPol) (consL (bindVar (.var 1)) (.var 0)) (.var 2) (.var fb2))
        (.eq (.var 3) (tagT outK (pairT (.var 1) (.var fb2))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hQ4 : AllFreeBelow 4 (.ex fb2 (.and (CloseF (polTerm negPol) (consL (bindVar (.var 1)) (.var 0)) (.var 2) (.var fb2))
        (.eq (.var 3) (tagT outK (pairT (.var 1) (.var fb2)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz with h1 | rfl | rfl | rfl
        · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 1)) (.var 0)) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
          simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
          rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl rfl
    have hQ8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hQ4
    have hEv4 := allFreeBelow_horn_eval closeFBody_valid (termBelow_pair4T (termBelow_polTerm 4 negPol) (termBelow_var (x := 0) (by omega))
      (termBelow_allO (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 3) (by omega)))
    refine horn_elim_head closeFBody_valid (termBelow_pair4T (termBelow_polTerm 800 negPol) (tbV8 0) (termBelow_allO (tbV8 1) (tbV8 2)) (tbV8 3)) ?_
    rw [closeF_eval_subst] at hEv4 ⊢
    have hMatch : AllFreeBelow 4 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (pair4T (polTerm negPol) (.var 0) (allO (.var 1) (.var 2)) (.var 3))
                   (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
          (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (pair4T (polTerm negPol) (.var 0) (allO (.var 1) (.var 2)) (.var 3))
                     (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
            (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))]
          (.ex fb2 (.and (CloseF (polTerm negPol) (consL (bindVar (.var 1)) (.var 0)) (.var 2) (.var fb2))
            (.eq (.var 3) (tagT outK (pairT (.var 1) (.var fb2)))))) := fun hEvk => by
      refine exE4_low_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (closeF_boundIn _ _ _ _)) (ctxFreeBelow_nil 4) hQ4 hEvk ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)),
        closeF_subst (z := hv2) (Or.inl (by omega)), closeF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega,
        show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega]
      refine exI_b fb2 (.var 13) _ (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) (tbV8 13) ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega]
      exact andI (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 11)) (tbV8 10)) (tbV8 12) (tbV8 13)
          (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 1)) (tbV8 0)) (tbV8 2) (tbV8 13)
          (eqRefl _) (cons_congr (tag_congr 0 (eqSymm (pair_injL (tag_inj (pair4_3 (andEL assumeHead)))))) (eqSymm (pair4_2 (andEL assumeHead)))) (eqSymm (pair_injR (tag_inj (pair4_3 (andEL assumeHead))))) (eqRefl _) (andER assumeHead))
        (eqTrans (pair4_4 (andEL assumeHead)) (tag_congr outK (pair_congr (eqSymm (pair_injL (tag_inj (pair4_3 (andEL assumeHead))))) (eqRefl _))))
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair4_3 (andEL assumeHead)))
    · cases negPol
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv4)))))))))
      · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := true) (b2 := false) (by decide) (pair4_1 (andEL assumeHead)))
    · cases negPol
      · exact exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (pol_contra (b1 := false) (b2 := true) (by decide) (pair4_1 (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv4)))))))))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (closeF_boundIn _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))) henv hv ha ho
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega),
    form_subst_and, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 v (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 a (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free v 908 a (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 909 out (termBelow_not_mem hv (by omega)), term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem closeF_all_pos_inv {Γ : List Form} {env v a out : Term}
    (henv : TermBelow 800 env) (hv : TermBelow 800 v) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF .zero env (allO v a) out)) :
    Prov Γ (.ex fb2 (.and (CloseF .zero (consL (bindVar v) env) a (.var fb2)) (.eq out (allF v (.var fb2))))) :=
  closeF_all_inv false henv hv ha ho h

theorem closeF_all_neg_inv {Γ : List Form} {env v a out : Term}
    (henv : TermBelow 800 env) (hv : TermBelow 800 v) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF (.succ .zero) env (allO v a) out)) :
    Prov Γ (.ex fb2 (.and (CloseF (.succ .zero) (consL (bindVar v) env) a (.var fb2)) (.eq out (exF v (.var fb2))))) :=
  closeF_all_inv true henv hv ha ho h

/-! ## 3. Core `CloseF` Properties: `closeF_isFormO`, `closeF_unique`, `closeF_total` -/

theorem closeF_isFormO_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) (IsFormO (.var 2))))))) := by
  let Q : Form := IsFormO (.var 2)
  have hBQ : AllBoundIn 704 906 Q := allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)
  have hQ795 : 795 ∉ boundVars Q := fun hm => by have := isFormO_boundIn (.var 2) 795 hm; omega
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_horn isFormOBody_valid (termBelow_var (x := 2) (by omega))
  have hQ4AtEq : ∀ p e f o, TermBelow 700 p → TermBelow 700 e → TermBelow 700 f → TermBelow 700 o →
      Q4At Q p e f o = IsFormO f := fun p e f o hp he hf ho => by
    simp only [Q4At, Q, isFormO_subst (x := 0) (Or.inl (by omega)), isFormO_subst (x := 1) (Or.inl (by omega)),
      isFormO_subst (x := 2) (Or.inl (by omega)), isFormO_subst (x := 3) (Or.inl (by omega)),
      isFormO_subst (x := 700) (Or.inl (by omega)), isFormO_subst (x := 701) (Or.inl (by omega)),
      isFormO_subst (x := 702) (Or.inl (by omega)), isFormO_subst (x := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (702 : Nat) ≠ 3 by omega,
      show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      term_subst_of_not_free f 703 o (termBelow_not_mem hf (by omega))]
  refine horn_ind4_closed closeFBody_valid Q hBQ hQ795 hQ4 ?_
  have hEv2 := allFreeBelow_horn_ind_eval closeFBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb; have := p4_freeBelow1 hQ4 z ha.1; omega; simp [Term.vars] at hb; omega)]
  have hEvEq : ((closeFBody.eval (fun u => .and (hornDerivable closeFBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
            (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldEq (.var hv3) (.var hv4) (.var hv5)))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
            (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldNeq (.var hv3) (.var hv4) (.var hv5)))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
            (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldLt (.var hv3) (.var hv4) (.var hv5)))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
            (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldGe (.var hv3) (.var hv4) (.var hv5)))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (impO (.var hv1) (.var hv2)) (orF (.var hv3) (.var hv4))))
            (.and (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseF .zero (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv2) (.var hv4)))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (impO (.var hv1) (.var hv2)) (andF (.var hv3) (.var hv4))))
            (.and (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseF (.succ .zero) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv2) (.var hv4)))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (negO (.var hv1)) (.var hv2)))
            (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (negO (.var hv1)) (.var hv2)))
            (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv2))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (allO (.var hv1) (.var hv2)) (allF (.var hv1) (.var hv3))))
            (.and (CloseF .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)))))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (allO (.var hv1) (.var hv2)) (exF (.var hv1) (.var hv3))))
            (.and (CloseF (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold closeFBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
      form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
      form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
      Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := hornV) (Or.inl (by omega)), foldBinR_subst (z := hornV) (by omega) (by omega),
      horn_subst closeFBody_valid (x := hornV) (Or.inl (by omega)), CloseF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
      show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
  have hAtomStep : ∀ (tagO k : Nat) (isLt negPol : Bool)
      (hMk : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (IsTermO a) → Prov Δ (IsTermO b) → Prov Δ (IsFormO (tagT tagO (pairT a b)))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
        (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
        (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))] ((P4 Q).subst 0 (.var 1)) := fun tagO k isLt negPol hMk hEvk => by
    refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _)))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
    simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
      closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
      foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
      foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
      show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
      show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
      show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
    refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
    exact hMk (tbV8 11) (tbV8 12) (closeT_isTermO (tbV8 10) (tbV8 11) (tbV8 13) (andEL (andER assumeHead))) (closeT_isTermO (tbV8 10) (tbV8 12) (tbV8 14) (andEL (andER (andER assumeHead))))
  have hImpStep : ∀ (negPol : Bool) (outK : Nat),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
        (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
              (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
        (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
              (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hEvk => by
    refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx15 => ?_
    simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
      closeF_subst (z := hv3) (Or.inl (by omega)), closeF_subst (z := hv4) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
      show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
    have hIH1 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER assumeHead)))
    have hIH2 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
    refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14))) (andEL assumeHead) ?_
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14)))]
    exact isFormO_imp (tbV8 11) (tbV8 12) hIH1 hIH2
  have hNegStep : ∀ (negPol : Bool),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
        (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
        (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol hEvk => by
    refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
    refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12) (andEL assumeHead) ?_
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12)]
    exact isFormO_neg (tbV8 11) hIH
  have hAllStep : ∀ (negPol : Bool) (outK : Nat),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
        (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
              (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
        (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
              (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hEvk => by
    refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
    simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)), closeF_subst (z := hv3) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
    have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER assumeHead))
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13)] at hIH
    refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13))) (andEL assumeHead) ?_
    rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13)))]
    exact isFormO_all (tbV8 11) (tbV8 12) hIH
  rw [hEvEq] at hEv2 ⊢
  exact orE10_head
    (hAtomStep 0 2 false false isFormO_eqn (allFreeBelow_or_left hEv2))
    (hAtomStep 0 3 false true isFormO_eqn (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
    (hAtomStep 1 4 true false isFormO_ltn (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    (hAtomStep 1 5 true true isFormO_ltn (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    (hImpStep false 7 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    (hImpStep true 6 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
    (hNegStep false (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
    (hNegStep true (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
    (hAllStep false 8 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
    (hAllStep true 9 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))

theorem closeF_isFormO {Γ : List Form} {pol env f out : Term}
    (hpol : TermBelow 800 pol) (henv : TermBelow 800 env) (hf : TermBelow 800 f) (ho : TermBelow 800 out)
    (h : Prov Γ (CloseF pol env f out)) : Prov Γ (IsFormO f) := by
  have hi := inst0123 (Γ := Γ) closeF_isFormO_closed (allBoundIn_imp (closeF_boundIn _ _ _ _) (isFormO_boundIn _)) hpol henv hf ho
  simp only [Form.subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    isFormO_subst (x := 0) (Or.inl (by omega)), isFormO_subst (x := 1) (Or.inl (by omega)), isFormO_subst (x := 2) (Or.inl (by omega)), isFormO_subst (x := 3) (Or.inl (by omega)),
    isFormO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)), isFormO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free pol 907 env (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 908 f (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 909 out (termBelow_not_mem hpol (by omega)), term_subst_of_not_free env 908 f (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free f 909 out (termBelow_not_mem hf (by omega))] at hi
  exact impE hi h

theorem closeF_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3))
        (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 4)) (.eq (.var 3) (.var 4))))))))) := by
  let Q : Form := .all 705 (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 705)) (.eq (.var 3) (.var 705)))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h; omega; have := closeF_boundIn (.var 0) (.var 1) (.var 2) (.var 705) 795 h; omega; exact h
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with h1 | rfl | rfl
    · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var 705) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl
      exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ4AtEq : ∀ p e f o, TermBelow 700 p → TermBelow 700 e → TermBelow 700 f → TermBelow 700 o →
      Q4At Q p e f o = .all 705 (.imp (CloseF p e f (.var 705)) (.eq o (.var 705))) := fun p e f o hp he hf ho => by
    simp only [Q4At, Q, Form.subst,
      closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
      closeF_subst (z := 700) (Or.inl (by omega)), closeF_subst (z := 701) (Or.inl (by omega)), closeF_subst (z := 702) (Or.inl (by omega)), closeF_subst (z := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (700 : Nat) ≠ 3 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 3 by omega, show (702 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free p 701 e (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 702 f (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 703 o (termBelow_not_mem hp (by omega)),
      term_subst_of_not_free e 702 f (termBelow_not_mem he (by omega)), term_subst_of_not_free e 703 o (termBelow_not_mem he (by omega)), term_subst_of_not_free f 703 o (termBelow_not_mem hf (by omega))]
  have hUse : ∀ {Δ} {p e f o1 o2 : Term}, TermBelow 700 p → TermBelow 700 e → TermBelow 700 f → TermBelow 700 o1 → TermBelow 800 o2 →
      Prov Δ (.all 705 (.imp (CloseF p e f (.var 705)) (.eq o1 (.var 705)))) → Prov Δ (CloseF p e f o2) → Prov Δ (.eq o1 o2) := fun {Δ p e f o1 o2} hp he hf ho1 ho2 hall hc => by
    have s := allE 705 o2 _ (safe_of_boundIn_below (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) ho2) hall
    simp only [Form.subst, closeF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free p 705 o2 (termBelow_not_mem hp (by omega)), term_subst_of_not_free e 705 o2 (termBelow_not_mem he (by omega)),
      term_subst_of_not_free f 705 o2 (termBelow_not_mem hf (by omega)), term_subst_of_not_free o1 705 o2 (termBelow_not_mem ho1 (by omega))] at s
    exact impE s hc
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed closeFBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeFBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb; have := p4_freeBelow1 hQ4 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeFBody.eval (fun u => .and (hornDerivable closeFBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldEq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldNeq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldLt (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldGe (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (impO (.var hv1) (.var hv2)) (orF (.var hv3) (.var hv4))))
              (.and (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF .zero (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (impO (.var hv1) (.var hv2)) (andF (.var hv3) (.var hv4))))
              (.and (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF (.succ .zero) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (allO (.var hv1) (.var hv2)) (allF (.var hv1) (.var hv3))))
              (.and (CloseF .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (allO (.var hv1) (.var hv2)) (exF (.var hv1) (.var hv3))))
              (.and (CloseF (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hornV) (Or.inl (by omega)), foldBinR_subst (z := hornV) (by omega) (by omega),
        horn_subst closeFBody_valid (x := hornV) (Or.inl (by omega)), CloseF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hAtomStep : ∀ (tagO k : Nat) (isLt negPol : Bool)
        (hk : (tagO = 0 ∧ k = 2 ∧ isLt = false ∧ negPol = false) ∨ (tagO = 0 ∧ k = 3 ∧ isLt = false ∧ negPol = true) ∨
              (tagO = 1 ∧ k = 4 ∧ isLt = true ∧ negPol = false) ∨ (tagO = 1 ∧ k = 5 ∧ isLt = true ∧ negPol = true)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))] ((P4 Q).subst 0 (.var 1)) := fun tagO k isLt negPol hk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
        foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI ?_)
      refine exE2_low fb2 fb3 710 711 (closeF_atom_inv tagO k isLt negPol hk (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_polTerm 706 negPol) (termBelow_var (x := 10) (by omega))
          (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 705) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx16))
        (allFreeBelow_eq (termBelow_var (x := 15) (by omega)) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair3T_vars (.var 10) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (.var 10) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 705) z h3 with h | h | h <;> simp [Term.vars] at h
            · exact Or.inl h
            · exact absurd h hz.2
            · exact Or.inr (by omega)) ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega,
        show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (705 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact foldBinR_unique k isLt negPol (tbV8 13) (tbV8 14) (tbV8 15) (tbV8 705)
        (andER (andER (andER (weakHead (weakHead assumeHead)))))
        (foldBinR_congr k isLt negPol (tbV8 710) (tbV8 711) (tbV8 705) (tbV8 13) (tbV8 14) (tbV8 705)
          (closeT_unique (tbV8 10) (tbV8 11) (tbV8 710) (tbV8 13) (andEL assumeHead) (andEL (andER (weakHead (weakHead assumeHead)))))
          (closeT_unique (tbV8 10) (tbV8 12) (tbV8 711) (tbV8 14) (andEL (andER assumeHead)) (andEL (andER (andER (weakHead (weakHead assumeHead))))))
          (eqRefl _) (andER (andER assumeHead)))
    have hImpStep : ∀ (negPol : Bool),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT (if negPol then 6 else 7) (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT (if negPol then 6 else 7) (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol hEvk => by
      let outK : Nat := if negPol then 6 else 7
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        closeF_subst (z := hv3) (Or.inl (by omega)), closeF_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH1 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      refine exE2_low fb2 fb3 710 711 (closeF_imp_inv negPol (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_polTerm 706 negPol) (termBelow_var (x := 10) (by omega))
          (termBelow_impO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 705) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx15))
        (allFreeBelow_eq (termBelow_tagT outK (termBelow_pairT (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 14) (by omega)))) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars (polTerm (!negPol)) (.var 10) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
            simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (polTerm negPol) (.var 10) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
            simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega,
        show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (705 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact eqTrans (tag_congr outK (pair_congr
          (hUse (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13) (tbV8 710) (weakHead (weakHead hIH1)) (andEL assumeHead))
          (hUse (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14) (tbV8 711) (weakHead (weakHead hIH2)) (andEL (andER assumeHead)))))
        (eqSymm (andER (andER assumeHead)))
    have hNegStep : ∀ (negPol : Bool),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12)]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact hUse (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12) (tbV8 705) (weakHead hIH) (closeF_neg_inv negPol (tbV8 10) (tbV8 11) (tbV8 705) assumeHead)
    have hAllStep : ∀ (negPol : Bool),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT (if negPol then 9 else 8) (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT (if negPol then 9 else 8) (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol hEvk => by
      let outK : Nat := if negPol then 9 else 8
      refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)), closeF_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      refine exE1_low fb2 710 (closeF_all_inv negPol (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) assumeHead) (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_polTerm 706 negPol) (termBelow_var (x := 10) (by omega))
          (termBelow_allO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 705) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx14))
        (allFreeBelow_eq (termBelow_tagT outK (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with h1 | rfl | rfl | rfl
          · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 11)) (.var 10)) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
            simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
            rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl) fun _ => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega]
      exact eqTrans (tag_congr outK (pair_congr (eqRefl _)
          (hUse (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13) (tbV8 710) (weakHead (weakHead hIH)) (andEL assumeHead))))
        (eqSymm (andER assumeHead))
    rw [hEvEq] at hEv2 ⊢
    exact orE10_head
      (hAtomStep 0 2 false false (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (allFreeBelow_or_left hEv2))
      (hAtomStep 0 3 false true (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      (hAtomStep 1 4 true false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtomStep 1 5 true true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hImpStep false (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hImpStep true (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hNegStep false (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hNegStep true (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hAllStep false (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hAllStep true (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [CloseF (.var 0) (.var 1) (.var 2) (.var 4), CloseF (.var 0) (.var 1) (.var 2) (.var 3)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (tbV8 4) (impE h3 (weakHead assumeHead)) assumeHead

theorem closeF_unique {Γ : List Form} {pol env f o1 o2 : Term}
    (hpol : TermBelow 800 pol) (henv : TermBelow 800 env) (hf : TermBelow 800 f) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (CloseF pol env f o1)) (h2 : Prov Γ (CloseF pol env f o2)) : Prov Γ (.eq o1 o2) := by
  have hi := inst01234 (Γ := Γ) closeF_unique_closed
    (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) hpol henv hf ho1 ho2
  simp only [Form.subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
    closeF_subst (z := 3) (Or.inl (by omega)), closeF_subst (z := 4) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
    closeF_subst (z := 909) (Or.inr (by omega)), closeF_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free pol 907 env (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 908 f (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 909 o1 (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 910 o2 (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free env 908 f (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 909 o1 (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 910 o2 (termBelow_not_mem henv (by omega)), term_subst_of_not_free f 909 o1 (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 910 o2 (termBelow_not_mem hf (by omega)), term_subst_of_not_free o1 910 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem closeF_total_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsFormO (.var 0)) (.imp (EnvBound (.var 1) (.var 2))
      (.and (.ex fb2 (CloseF .zero (.var 1) (.var 0) (.var fb2))) (.ex fb2 (CloseF (.succ .zero) (.var 1) (.var 0) (.var fb2))))))))) := by
  let P : Form := .all 705 (.all 706 (.imp (EnvBound (.var 705) (.var 706))
    (.and (.ex fb2 (CloseF .zero (.var 705) (.var 0) (.var fb2))) (.ex fb2 (CloseF (.succ .zero) (.var 705) (.var 0) (.var fb2))))))
  have hBP : AllBoundIn 700 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _))
      (allBoundIn_and (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))))))
  have hP795 : 795 ∉ boundVars P := fun hm => by
    simp only [P, Form.and, Form.ex, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | ((h | h) | (h | h)); omega; omega
    · have := envBound_boundIn (.var 705) (.var 706) 795 h; omega
    · omega
    · have := closeF_boundIn .zero (.var 705) (.var 0) (.var fb2) 795 h; omega
    · omega
    · have := closeF_boundIn (.succ .zero) (.var 705) (.var 0) (.var fb2) 795 h; omega
  have hP1 : AllFreeBelow 1 P := allFreeBelow_all fun z hz => by
    simp only [Form.and, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1 with h1 | (h2 | h3)
    · have h := (pairT_vars (.var 705) (.var 706) z).mp (hornDerivable_freeVars envBoundBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2
    · have h := (pair4T_vars .zero (.var 705) (.var 0) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2.1)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
      rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl h2.2
    · have h := (pair4T_vars (.succ .zero) (.var 705) (.var 0) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h3.1)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
      rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl h3.2
  have hPSub : ∀ f, TermBelow 700 f → P.subst 0 f = .all 705 (.all 706 (.imp (EnvBound (.var 705) (.var 706))
      (.and (.ex fb2 (CloseF .zero (.var 705) f (.var fb2))) (.ex fb2 (CloseF (.succ .zero) (.var 705) f (.var fb2)))))) := fun f hf => by
    simp only [P, Form.subst, form_subst_and, form_subst_ex_ne (show fb2 ≠ 0 by omega), envBound_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (705 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 0 by omega, show fb2 ≠ 0 by omega]
  have hUse : ∀ {Δ} {f e s : Term}, TermBelow 700 f → TermBelow 706 e → TermBelow 800 s →
      Prov Δ (.all 705 (.all 706 (.imp (EnvBound (.var 705) (.var 706))
        (.and (.ex fb2 (CloseF .zero (.var 705) f (.var fb2))) (.ex fb2 (CloseF (.succ .zero) (.var 705) f (.var fb2))))))) →
      Prov Δ (EnvBound e s) → Prov Δ (.and (.ex fb2 (CloseF .zero e f (.var fb2))) (.ex fb2 (CloseF (.succ .zero) e f (.var fb2)))) := fun {Δ f e s} hf he hs hall heb => by
    have s1 := allE 705 e _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _))
        (allBoundIn_and (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))) he) hall
    simp only [Form.subst, form_subst_and, form_subst_ex_ne (show fb2 ≠ 705 by omega), envBound_subst (z := 705) (Or.inl (by omega)), closeF_subst (z := 705) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (706 : Nat) ≠ 705 by omega, show fb2 ≠ 705 by omega, term_subst_of_not_free f 705 e (termBelow_not_mem hf (by omega))] at s1
    have s2 := allE 706 s _ (safe_of_boundIn_below (allBoundIn_imp (envBound_boundIn _ _)
      (allBoundIn_and (allBoundIn_ex (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_ex (by omega) (by omega) (closeF_boundIn _ _ _ _)))) hs) s1
    simp only [Form.subst, form_subst_and, form_subst_ex_ne (show fb2 ≠ 706 by omega), envBound_subst (z := 706) (Or.inl (by omega)), closeF_subst (z := 706) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show fb2 ≠ 706 by omega, term_subst_of_not_free f 706 s (termBelow_not_mem hf (by omega)), term_subst_of_not_free e 706 s (termBelow_not_mem he (by omega))] at s2
    exact impE s2 heb
  have hInd : Derives (.all 0 (.imp (IsFormO (.var 0)) P)) := by
    refine horn_ind_closed isFormOBody_valid P hBP hP795 hP1 ?_
    have hEv2 := allFreeBelow_horn_ind_eval isFormOBody_valid P hP1 (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 (P.subst 0 (.var 795)) t).subst z s = PAt 795 (P.subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free (P.subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub P 0 (.var 795) hm with ha | hb; have := hP1 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((isFormOBody.eval (fun u => .and (hornDerivable isFormOBody u) (PAt 795 (P.subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (eqnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (ltnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (impO (.var hv0) (.var hv1))) (.and (.and (IsFormO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
              (.and (IsFormO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1)))))))
        (.or (.ex hv0 (.and (.eq (.var 1) (negO (.var hv0))) (.and (IsFormO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))))
             (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (allO (.var hv0) (.var hv1))) (.and (IsFormO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1))))))))) := by
      conv => lhs; arg 1; arg 2; unfold isFormOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and, form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hornV) (Or.inl (by omega)),
        horn_subst isFormOBody_valid (x := hornV) (Or.inl (by omega)), IsFormO, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 (P.subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := hP1 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 (P.subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact hBP z hz))
    have hGoalSub : ∀ {Δ} {t : Term}, TermBelow 700 t → Prov Δ (.eq (.var 1) t) → Prov Δ (P.subst 0 t) → Prov Δ (P.subst 0 (.var 1)) := fun {Δ t} ht heq hp =>
      eqSubstCtx 0 t (.var 1) P (safe_of_boundIn_below hBP ht) (safe_of_boundIn_below hBP (tbV7 1)) (eqSymm heq) hp
    have hAtomStep : ∀ (tagO kPos kNeg : Nat) (isLt : Bool)
        (hPos : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kPos isLt false a' b' o) → Prov Δ (CloseF .zero e (tagT tagO (pairT a b)) o))
        (hNeg : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kNeg isLt true a' b' o) → Prov Δ (CloseF (.succ .zero) e (tagT tagO (pairT a b)) o)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT tagO (pairT (.var hv0) (.var hv1)))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1)))))) →
        Prov [.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT tagO (pairT (.var hv0) (.var hv1)))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1)))))] (P.subst 0 (.var 1)) := fun tagO kPos kNeg isLt hPos hNeg hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine hGoalSub (termBelow_tagT tagO (termBelow_pairT (tbV7 10) (tbV7 11))) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_tagT tagO (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_))
      have hCtx707 : CtxFreeBelow 707 _ := ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hExF : ∀ (negPol : Bool), AllFreeBelow 707 (.ex fb2 (CloseF (polTerm negPol) (.var 705) (tagT tagO (pairT (.var 10) (.var 11))) (.var fb2))) := fun negPol =>
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (polTerm negPol) (.var 705) (tagT tagO (pairT (.var 10) (.var 11))) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
          simp only [polTerm_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
          rcases h with rfl | (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      have hG707 : AllFreeBelow 707 (.and (.ex fb2 (CloseF .zero (.var 705) (tagT tagO (pairT (.var 10) (.var 11))) (.var fb2)))
          (.ex fb2 (CloseF (.succ .zero) (.var 705) (tagT tagO (pairT (.var 10) (.var 11))) (.var fb2)))) := allFreeBelow_and (hExF false) (hExF true)
      refine exE1_low fb2 710 (closeT_total (tbV8 10) (tbV8 705) (tbV8 706) (andEL (andER (weakHead assumeHead))) assumeHead) (by omega) ⟨by omega, by omega⟩
        (closeT_boundIn _ _ _) hCtx707 hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (closeT_total (tbV8 11) (tbV8 705) (tbV8 706) (andER (andER (weakHead (weakHead assumeHead)))) (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩
        (closeT_boundIn _ _ _) hCtx711 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx712 => ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega] at hCtx712 ⊢
      refine andI ?_ ?_
      · refine exE1_low fb2 712 (foldBinR_total kPos isLt false (tbV8 710) (tbV8 711)) (by omega) ⟨by omega, by omega⟩
          (foldBinR_boundIn kPos isLt false _ _ _) hCtx712 (allFreeBelow_mono (by omega) (hExF false))
          (allFreeBelow_ex fun z hz => by
            rcases foldBinR_freeVars kPos isLt false (.var 710) (.var 711) (.var fb2) z hz with h | h | h <;> simp [Term.vars] at h
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl h) fun _ => ?_
        simp only [foldBinR_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (.var 712) _ (closeF_boundIn _ _ _ _) (tbV8 712) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact hPos (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 710) (tbV8 711) (tbV8 712) (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead
      · refine exE1_low fb2 712 (foldBinR_total kNeg isLt true (tbV8 710) (tbV8 711)) (by omega) ⟨by omega, by omega⟩
          (foldBinR_boundIn kNeg isLt true _ _ _) hCtx712 (allFreeBelow_mono (by omega) (hExF true))
          (allFreeBelow_ex fun z hz => by
            rcases foldBinR_freeVars kNeg isLt true (.var 710) (.var 711) (.var fb2) z hz with h | h | h <;> simp [Term.vars] at h
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl h) fun _ => ?_
        simp only [foldBinR_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (.var 712) _ (closeF_boundIn _ _ _ _) (tbV8 712) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact hNeg (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 710) (tbV8 711) (tbV8 712) (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head
      (hAtomStep 0 2 3 false closeF_eqn_pos closeF_eqn_neg (allFreeBelow_or_left hEv2))
      (hAtomStep 1 4 5 true closeF_ltn_pos closeF_ltn_neg (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      ?_ ?_ ?_
    · -- impO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH1 := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andEL (andER assumeHead)))
      have hIH2 := pAtE_795 P (.var 11) hBP hP795 hP1 (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER (andER assumeHead)))
      rw [hPSub _ (tbV7 10)] at hIH1; rw [hPSub _ (tbV7 11)] at hIH2
      refine hGoalSub (termBelow_impO (tbV7 10) (tbV7 11)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_impO (tbV7 10) (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_))
      have hCtx707 : CtxFreeBelow 707 _ := ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hB1 := hUse (tbV7 10) (termBelow_var (x := 705) (by omega)) (tbV8 706) (weakHead hIH1) assumeHead
      have hB2 := hUse (tbV7 11) (termBelow_var (x := 705) (by omega)) (tbV8 706) (weakHead hIH2) assumeHead
      have hExF : ∀ (negPol : Bool), AllFreeBelow 707 (.ex fb2 (CloseF (polTerm negPol) (.var 705) (impO (.var 10) (.var 11)) (.var fb2))) := fun negPol =>
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (polTerm negPol) (.var 705) (impO (.var 10) (.var 11)) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
          simp only [polTerm_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
          rcases h with rfl | (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine andI ?_ ?_
      · refine exE1_low fb2 710 (andER hB1) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx707 (hExF false)
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars (.succ .zero) (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
        refine exE1_low fb2 711 (weakHead (andEL hB2)) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx711 (allFreeBelow_mono (by omega) (hExF false))
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars .zero (.var 705) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (orF (.var 710) (.var 711)) _ (closeF_boundIn _ _ _ _) (termBelow_orF (tbV8 710) (tbV8 711)) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact closeF_imp_pos (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 710) (tbV8 711) (weakHead assumeHead) assumeHead
      · refine exE1_low fb2 710 (andEL hB1) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx707 (hExF true)
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars .zero (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
        refine exE1_low fb2 711 (weakHead (andER hB2)) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx711 (allFreeBelow_mono (by omega) (hExF true))
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars (.succ .zero) (.var 705) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (andF (.var 710) (.var 711)) _ (closeF_boundIn _ _ _ _) (termBelow_andF (tbV8 710) (tbV8 711)) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact closeF_imp_neg (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 710) (tbV8 711) (weakHead assumeHead) assumeHead
    · -- negO
      refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx11 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), hPAtSub (show hv0 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      have hIH := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx11) (andER (andER assumeHead))
      rw [hPSub _ (tbV7 10)] at hIH
      refine hGoalSub (termBelow_negO (tbV7 10)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_negO (tbV7 10))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_))
      have hCtx707 : CtxFreeBelow 707 _ := ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx11)
      have hB := hUse (tbV7 10) (termBelow_var (x := 705) (by omega)) (tbV8 706) (weakHead hIH) assumeHead
      have hExF : ∀ (negPol : Bool), AllFreeBelow 707 (.ex fb2 (CloseF (polTerm negPol) (.var 705) (negO (.var 10)) (.var fb2))) := fun negPol =>
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (polTerm negPol) (.var 705) (negO (.var 10)) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
          simp only [polTerm_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
          rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine andI ?_ ?_
      · refine exE1_low fb2 710 (andER hB) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx707 (hExF false)
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars (.succ .zero) (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (.var 710) _ (closeF_boundIn _ _ _ _) (tbV8 710) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        exact closeF_neg_pos (tbV8 705) (tbV8 10) (tbV8 710) assumeHead
      · refine exE1_low fb2 710 (andEL hB) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx707 (hExF true)
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars .zero (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (.var 710) _ (closeF_boundIn _ _ _ _) (tbV8 710) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        exact closeF_neg_neg (tbV8 705) (tbV8 10) (tbV8 710) assumeHead
    · -- allO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH := pAtE_795 P (.var 11) hBP hP795 hP1 (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER assumeHead))
      rw [hPSub _ (tbV7 11)] at hIH
      refine hGoalSub (termBelow_allO (tbV7 10) (tbV7 11)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_allO (tbV7 10) (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_))
      have hCtx707 : CtxFreeBelow 707 _ := ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hB := hUse (tbV7 11) (termBelow_consL (termBelow_bindVar (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 705) (by omega))) (tbV8 706)
        (weakHead hIH) (envBound_bindVar (tbV8 10) (tbV8 705) (tbV8 706) assumeHead)
      have hExF : ∀ (negPol : Bool), AllFreeBelow 707 (.ex fb2 (CloseF (polTerm negPol) (.var 705) (allO (.var 10) (.var 11)) (.var fb2))) := fun negPol =>
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (polTerm negPol) (.var 705) (allO (.var 10) (.var 11)) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
          simp only [polTerm_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
          rcases h with rfl | (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine andI ?_ ?_
      · refine exE1_low fb2 710 (andEL hB) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx707 (hExF false)
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars .zero (consL (bindVar (.var 10)) (.var 705)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
            rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (allF (.var 10) (.var 710)) _ (closeF_boundIn _ _ _ _) (termBelow_allF (tbV8 10) (tbV8 710)) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact closeF_all_pos (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 710) assumeHead
      · refine exE1_low fb2 710 (andER hB) (by omega) ⟨by omega, by omega⟩ (closeF_boundIn _ _ _ _) hCtx707 (hExF true)
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars (.succ .zero) (consL (bindVar (.var 10)) (.var 705)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z hz)
            simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
            rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (exF (.var 10) (.var 710)) _ (closeF_boundIn _ _ _ _) (termBelow_exF (tbV8 10) (tbV8 710)) ?_
        simp only [closeF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact closeF_all_neg (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 710) assumeHead
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [EnvBound (.var 1) (.var 2), IsFormO (.var 0)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  exact hUse (tbV7 0) (termBelow_var (x := 1) (by omega)) (tbV8 2) (impE h0 (weakHead assumeHead)) assumeHead

theorem closeF_total {Γ : List Form} {f env s : Term} (hf : TermBelow 800 f) (henv : TermBelow 800 env) (hs : TermBelow 800 s)
    (h1 : Prov Γ (IsFormO f)) (h2 : Prov Γ (EnvBound env s)) :
    Prov Γ (.and (.ex fb2 (CloseF .zero env f (.var fb2))) (.ex fb2 (CloseF (.succ .zero) env f (.var fb2)))) := by
  have hi := inst012 (Γ := Γ) closeF_total_closed
    (allBoundIn_imp (isFormO_boundIn _) (allBoundIn_imp (envBound_boundIn _ _)
      (allBoundIn_and (allBoundIn_ex (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_ex (by omega) (by omega) (closeF_boundIn _ _ _ _))))) hf henv hs
  simp only [Form.subst, form_subst_and,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
    isFormO_subst (x := 0) (Or.inl (by omega)), isFormO_subst (x := 1) (Or.inl (by omega)), isFormO_subst (x := 2) (Or.inl (by omega)),
    isFormO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)),
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)), envBound_subst (z := 908) (Or.inr (by omega)),
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free f 907 env (termBelow_not_mem hf (by omega)), term_subst_of_not_free f 908 s (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free env 908 s (termBelow_not_mem henv (by omega))] at hi
  exact impE (impE hi h1) h2

theorem closeF_total_pos {Γ : List Form} {f env s : Term} (hf : TermBelow 800 f) (henv : TermBelow 800 env) (hs : TermBelow 800 s)
    (h1 : Prov Γ (IsFormO f)) (h2 : Prov Γ (EnvBound env s)) : Prov Γ (.ex fb2 (CloseF .zero env f (.var fb2))) :=
  andEL (closeF_total hf henv hs h1 h2)

theorem closeF_total_neg {Γ : List Form} {f env s : Term} (hf : TermBelow 800 f) (henv : TermBelow 800 env) (hs : TermBelow 800 s)
    (h1 : Prov Γ (IsFormO f)) (h2 : Prov Γ (EnvBound env s)) : Prov Γ (.ex fb2 (CloseF (.succ .zero) env f (.var fb2))) :=
  andER (closeF_total hf henv hs h1 h2)

end PAKit.Buchholz
