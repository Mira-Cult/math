import PAKit.BuchholzForm

/-!
# Numeral Instantiation (`InstT`, `InstF`) for Folded NNF Formulas in `BeeperPA.Spec.PA`

Defines variable-to-numeral instantiation with eager constant folding (`InstT`, `InstF`)
and proves:
- constructors & clean per-constructor inversion lemmas (`instT_*_inv`, `instF_*_inv`),
- totality on well-formed terms/formulas (`instT_total`, `instF_total`),
- uniqueness (`instT_unique`, `instF_unique`),
- commutation with constant folding (`instT_foldSucc`, `instT_foldBinT`, `instF_foldBinR`),
- well-formedness preservation under `SubL vs' (consL x vs)` (`instT_termOk`, `instF_formOk`),
- NNF negation preservation (`instF_negF`),
- exact logical rank preservation (`instF_rankF`).
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Peel

set_option autoImplicit false

/-! ## 1. Term Instantiation (`InstT x n t out`) -/

/-- `InstT x n t out`: substitute numeral `n` for variable `x` in `t`, eagerly folding constants. -/
def instTBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.ex hv2 (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (constF (.var hv2)) (constF (.var hv2))))))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (varF (.var hv0)) (constF (.var hv1)))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (varF (.var hv2)) (varF (.var hv2)))))
        (.pure (.neg (.eq (.var hv2) (.var hv0))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (succF (.var hv2)) (.var hv4))))
        (.and (.pure (FoldSucc (.var hv3) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv3))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (addF (.var hv2) (.var hv3)) (.var hv6))))
        (.and (.pure (FoldAdd (.var hv4) (.var hv5) (.var hv6)))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (mulF (.var hv2) (.var hv3)) (.var hv6))))
        (.and (.pure (FoldMul (.var hv4) (.var hv5) (.var hv6)))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))))))

theorem instTBody_valid : instTBody.Valid [] := by
  have hBin : ∀ (k : Nat) (isMul : Bool), HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6))))
        (.and (.pure (FoldBinT k isMul (.var hv4) (.var hv5) (.var hv6)))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))) := fun k isMul =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_foldBinT k isMul (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        ⟨valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
         valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag 1 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))))⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_tag 1 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 1 (valid_term_var (Or.inr (by simp))))),
       valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_tag 2 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_foldSucc (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩,
    ⟨hBin 3 false, hBin 4 true⟩⟩⟩⟩⟩

def InstT (x n t out : Term) : Form := hornDerivable instTBody (pair4T x n t out)

theorem instT_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (x n t out s : Term) :
    (InstT x n t out).subst z s = InstT (x.subst z s) (n.subst z s) (t.subst z s) (out.subst z s) := by
  simp only [InstT, horn_subst instTBody_valid hz, Code.pairT_subst]
theorem instT_boundIn (x n t out : Term) : AllBoundIn 800 906 (InstT x n t out) := hornDerivable_boundIn instTBody_valid _
theorem instT_congr {Γ : List Form} {x1 n1 t1 o1 x2 n2 t2 o2 : Term}
    (hx1 : TermBelow 800 x1) (hn1 : TermBelow 800 n1) (ht1 : TermBelow 800 t1) (ho1 : TermBelow 800 o1)
    (hx2 : TermBelow 800 x2) (hn2 : TermBelow 800 n2) (ht2 : TermBelow 800 t2) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (.eq x1 x2)) (h2 : Prov Γ (.eq n1 n2)) (h3 : Prov Γ (.eq t1 t2)) (h4 : Prov Γ (.eq o1 o2))
    (h : Prov Γ (InstT x1 n1 t1 o1)) : Prov Γ (InstT x2 n2 t2 o2) :=
  hornDerivable_congr instTBody_valid (termBelow_pair4T hx1 hn1 ht1 ho1) (termBelow_pair4T hx2 hn2 ht2 ho2) (pair4_congr h1 h2 h3 h4) h

theorem instT_eval_subst (u : Term) :
    (instTBody.eval (hornDerivable instTBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.ex hv2 (.eq u (pair4T (.var hv0) (.var hv1) (constF (.var hv2)) (constF (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pair4T (.var hv0) (.var hv1) (varF (.var hv0)) (constF (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair4T (.var hv0) (.var hv1) (varF (.var hv2)) (varF (.var hv2)))) (.neg (.eq (.var hv2) (.var hv0)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pair4T (.var hv0) (.var hv1) (succF (.var hv2)) (.var hv4)))
          (.and (FoldSucc (.var hv3) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv3)))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq u (pair4T (.var hv0) (.var hv1) (addF (.var hv2) (.var hv3)) (.var hv6)))
          (.and (FoldAdd (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq u (pair4T (.var hv0) (.var hv1) (mulF (.var hv2) (.var hv3)) (.var hv6)))
          (.and (FoldMul (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold instTBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    form_subst_ex_ne (show hv6 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst,
    foldSucc_subst (z := hornV) (by omega), foldBinT_subst (z := hornV) (by omega) (by omega),
    horn_subst instTBody_valid (x := hornV) (Or.inl (by omega)), InstT, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega, show hv6 ≠ hornV by omega]

theorem instT_const {Γ : List Form} {x n m : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hm : TermBelow 800 m) :
    Prov Γ (InstT x n (constF m) (constF m)) := by
  refine horn_intro instTBody_valid (termBelow_pair4T hx hn (termBelow_constF hm) (termBelow_constF hm)) ?_
  rw [instT_eval_subst]; refine orIL ?_
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)), term_subst_of_not_free m hv0 x (termBelow_not_mem hm (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free m hv1 n (termBelow_not_mem hm (by omega))]
  refine exI_b hv2 m _ (allBoundIn_eq _ _ _ _) hm ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free x hv2 m (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n hv2 m (termBelow_not_mem hn (by omega)), term_subst_of_not_free m hv2 m (termBelow_not_mem hm (by omega))]
  exact eqRefl _

theorem instT_var_eq {Γ : List Form} {x n : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) :
    Prov Γ (InstT x n (varF x) (constF n)) := by
  refine horn_intro instTBody_valid (termBelow_pair4T hx hn (termBelow_varF hx) (termBelow_constF hn)) ?_
  rw [instT_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega))]
  refine exI_b hv1 n _ (allBoundIn_eq _ _ _ _) hn ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega))]
  exact eqRefl _

theorem instT_var_ne {Γ : List Form} {x n y : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hy : TermBelow 800 y)
    (hne : Prov Γ (.neg (.eq y x))) : Prov Γ (InstT x n (varF y) (varF y)) := by
  refine horn_intro instTBody_valid (termBelow_pair4T hx hn (termBelow_varF hy) (termBelow_varF hy)) ?_
  rw [instT_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv0 x (termBelow_not_mem hy (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv1 n (termBelow_not_mem hy (by omega))]
  refine exI_b hv2 y _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))) hy ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv2 y (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv2 y (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv2 y (termBelow_not_mem hy (by omega))]
  exact andI (eqRefl _) hne

theorem instT_succ {Γ : List Form} {x n a a' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (ha' : TermBelow 800 a') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldSucc a' out)) (hi : Prov Γ (InstT x n a a')) : Prov Γ (InstT x n (succF a) out) := by
  refine horn_intro instTBody_valid (termBelow_pair4T hx hn (termBelow_succF ha) ho) ?_
  rw [instT_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (instT_boundIn _ _ _ _))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldSucc_subst (z := hv0) (by omega), instT_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free out hv0 x (termBelow_not_mem ho (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (instT_boundIn _ _ _ _)))))) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldSucc_subst (z := hv1) (by omega), instT_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv1 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free out hv1 n (termBelow_not_mem ho (by omega))]
  refine exI_b hv2 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (instT_boundIn _ _ _ _))))) ha ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, foldSucc_subst (z := hv2) (by omega), instT_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv2 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free out hv2 a (termBelow_not_mem ho (by omega))]
  refine exI_b hv3 a' _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (instT_boundIn _ _ _ _)))) ha' ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldSucc_subst (z := hv3) (by omega), instT_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv3 a' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv3 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free out hv3 a' (termBelow_not_mem ho (by omega))]
  refine exI_b hv4 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (instT_boundIn _ _ _ _))) ho ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldSucc_subst (z := hv4) (by omega), instT_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv4 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv4 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv4 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free a' hv4 out (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free out hv4 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) (andI hf hi)

private theorem instT_bin_mk {Γ : List Form} (k : Nat) (isMul : Bool) {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldBinT k isMul a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (pair4T x n (tagT k (pairT a b)) out)
      (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
      (.and (FoldBinT k isMul (.var hv4) (.var hv5) (.var hv6))
      (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_ex_ne (show hv6 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv0) (by omega) (by omega), instT_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv0 x (termBelow_not_mem ho (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _))))))))) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega), form_subst_ex_ne (show hv6 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv1) (by omega) (by omega), instT_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv1 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 n (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv1 n (termBelow_not_mem ho (by omega))]
  refine exI_b hv2 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))))))) ha ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega), form_subst_ex_ne (show hv6 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv2) (by omega) (by omega), instT_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv2 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv2 a (termBelow_not_mem ho (by omega))]
  refine exI_b hv3 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _))))))) hb ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega), form_subst_ex_ne (show hv6 ≠ hv3 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv3) (by omega) (by omega), instT_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv3 b (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv3 b (termBelow_not_mem ho (by omega))]
  refine exI_b hv4 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))))) ha' ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_ex_ne (show hv6 ≠ hv4 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv4) (by omega) (by omega), instT_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega,
    term_subst_of_not_free x hv4 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv4 a' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv4 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv4 a' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv4 a' (termBelow_not_mem ho (by omega))]
  refine exI_b hv5 b' _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _))))) hb' ?_
  simp only [form_subst_ex_ne (show hv6 ≠ hv5 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldBinT_subst (z := hv5) (by omega) (by omega), instT_subst (z := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv6 ≠ hv5 by omega,
    term_subst_of_not_free x hv5 b' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv5 b' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv5 b' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv5 b' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv5 b' (termBelow_not_mem ha' (by omega)), term_subst_of_not_free out hv5 b' (termBelow_not_mem ho (by omega))]
  refine exI_b hv6 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))) ho ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv6) (by omega) (by omega), instT_subst (z := hv6) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv6 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv6 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv6 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv6 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv6 out (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv6 out (termBelow_not_mem hb' (by omega)),
    term_subst_of_not_free out hv6 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) (andI hf (andI h1 h2))

theorem instT_add {Γ : List Form} {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldAdd a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) : Prov Γ (InstT x n (addF a b) out) := by
  refine horn_intro instTBody_valid (termBelow_pair4T hx hn (termBelow_addF ha hb) ho) ?_
  rw [instT_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (instT_bin_mk 3 false hx hn ha hb ha' hb' ho hf h1 h2)))))

theorem instT_mul {Γ : List Form} {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldMul a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) : Prov Γ (InstT x n (mulF a b) out) := by
  refine horn_intro instTBody_valid (termBelow_pair4T hx hn (termBelow_mulF ha hb) ho) ?_
  rw [instT_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (instT_bin_mk 4 true hx hn ha hb ha' hb' ho hf h1 h2)))))

/-! ### Clean Inversion Lemmas for `InstT` -/

private theorem instT_dead2 {Γ : List Form} {k1 k2 : Nat} {x n u o w : Term} {g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 (.var hv0)) w))) :: Γ) g :=
  exE2_high_head hv0 hv1 (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj assumeHead))))

private theorem instT_dead3 {Γ : List Form} {k1 k2 : Nat} {x n u o w : Term} {g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 (.var hv2)) w)))) :: Γ) g :=
  exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj assumeHead))))

private theorem instT_dead3a {Γ : List Form} {k1 k2 : Nat} {x n u o w : Term} {r g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 (.var hv2)) w)) r))) :: Γ) g :=
  exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj (andEL assumeHead)))))

private theorem instT_dead5a {Γ : List Form} {k1 k2 : Nat} {x n u o w : Term} {r g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 (.var hv2)) w)) r))))) :: Γ) g :=
  exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj (andEL assumeHead)))))

private theorem instT_dead7a {Γ : List Form} {k1 k2 : Nat} {x n u o w : Term} {r g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 (pairT (.var hv2) (.var hv3))) w)) r))))))) :: Γ) g :=
  exE7_high_head hv0 hv1 hv2 hv3 hv4 hv5 hv6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hΓ hg
    (tag_contra hne (andER (andEL (pair4_inj (andEL assumeHead)))))

theorem instT_const_inv {Γ : List Form} {x n m out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hm : TermBelow 800 m) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstT x n (constF m) out)) : Prov Γ (.eq out (constF m)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (InstT (.var 0) (.var 1) (constF (.var 2)) (.var 3)) (.eq (.var 3) (constF (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hG8 : AllFreeBelow 800 (.eq (.var 3) (constF (.var 2))) := allFreeBelow_eq (tbV8 3) (termBelow_constF (tbV8 2))
    refine horn_elim_head instTBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 2)) (tbV8 3)) ?_
    rw [instT_eval_subst]
    refine orE6_head ?_ (instT_dead2 (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead3a (by omega) (ctxFreeBelow_nil 800) hG8)
      (instT_dead5a (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8)
    refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hG8 ?_
    exact eqTrans (andER (pair4_inj assumeHead)) (eqSymm (andER (andEL (pair4_inj assumeHead))))
  have h := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) hx hn hm ho
  simp only [Form.subst, tagT_subst,
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 m (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 908 m (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 909 out (termBelow_not_mem hn (by omega)), term_subst_of_not_free m 909 out (termBelow_not_mem hm (by omega))] at h
  exact impE h hi

theorem instT_var_eq_inv {Γ : List Form} {x n out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstT x n (varF x) out)) : Prov Γ (.eq out (constF n)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (InstT (.var 0) (.var 1) (varF (.var 0)) (.var 2)) (.eq (.var 2) (constF (.var 1))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hG8 : AllFreeBelow 800 (.eq (.var 2) (constF (.var 1))) := allFreeBelow_eq (tbV8 2) (termBelow_constF (tbV8 1))
    refine horn_elim_head instTBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_varF (tbV8 0)) (tbV8 2)) ?_
    rw [instT_eval_subst]
    refine orE6_head (instT_dead3 (by omega) (ctxFreeBelow_nil 800) hG8) ?_ ?_
      (instT_dead5a (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8)
    · refine exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hG8 ?_
      exact eqTrans (andER (pair4_inj assumeHead)) (tag_congr 0 (eqSymm (andER (andEL (andEL (pair4_inj assumeHead))))))
    · refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hG8 ?_
      exact botE (negE (andER assumeHead) (eqTrans (eqSymm (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))
        (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))))
  have h := inst012 (Γ := Γ) hClosed (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) hx hn ho
  simp only [Form.subst, tagT_subst,
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 908 out (termBelow_not_mem hn (by omega))] at h
  exact impE h hi

theorem instT_var_ne_inv {Γ : List Form} {x n y out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hy : TermBelow 800 y) (ho : TermBelow 800 out)
    (hne : Prov Γ (.neg (.eq y x))) (hi : Prov Γ (InstT x n (varF y) out)) : Prov Γ (.eq out (varF y)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.neg (.eq (.var 2) (.var 0)))
      (.imp (InstT (.var 0) (.var 1) (varF (.var 2)) (.var 3)) (.eq (.var 3) (varF (.var 2))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (tbV8 2) (tbV8 0))) (ctxFreeBelow_nil 800)
    have hG8 : AllFreeBelow 800 (.eq (.var 3) (varF (.var 2))) := allFreeBelow_eq (tbV8 3) (termBelow_varF (tbV8 2))
    refine horn_elim_head instTBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_varF (tbV8 2)) (tbV8 3)) ?_
    rw [instT_eval_subst]
    refine orE6_head (instT_dead3 (by omega) hC8 hG8) ?_ ?_ (instT_dead5a (by omega) hC8 hG8) (instT_dead7a (by omega) hC8 hG8) (instT_dead7a (by omega) hC8 hG8)
    · refine exE2_high_head hv0 hv1 (by omega) (by omega) hC8 hG8 ?_
      exact botE (negE (weakHead assumeHead) (eqTrans (tag_inj (andER (andEL (pair4_inj assumeHead)))) (eqSymm (andEL (andEL (andEL (pair4_inj assumeHead)))))))
    · refine exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hC8 hG8 ?_
      exact eqTrans (andER (pair4_inj (andEL assumeHead))) (eqSymm (andER (andEL (pair4_inj (andEL assumeHead)))))
  have h := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) hx hn hy ho
  simp only [Form.subst, tagT_subst,
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 y (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 908 y (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 909 out (termBelow_not_mem hn (by omega)), term_subst_of_not_free y 909 out (termBelow_not_mem hy (by omega))] at h
  exact impE (impE h hne) hi

theorem instT_succ_inv {Γ : List Form} {x n a out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstT x n (succF a) out)) : Prov Γ (.ex fb2 (.and (InstT x n a (.var fb2)) (FoldSucc (.var fb2) out))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (InstT (.var 0) (.var 1) (succF (.var 2)) (.var 3))
      (.ex fb2 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (FoldSucc (.var fb2) (.var 3))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hG4 : AllFreeBelow 4 (.ex fb2 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (FoldSucc (.var fb2) (.var 3)))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · rcases foldSucc_freeVars (.var fb2) (.var 3) z h2 with h | h
          · simp [Term.vars] at h; exact Or.inl h
          · simp [Term.vars] at h; exact Or.inr (by omega)
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG4
    have hEv : AllFreeBelow 4 ((instTBody.eval (hornDerivable instTBody)).subst hornV (pair4T (.var 0) (.var 1) (succF (.var 2)) (.var 3))) :=
      allFreeBelow_horn_eval instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_succF (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 3) (by omega)))
    refine horn_elim_head instTBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_succF (tbV8 2)) (tbV8 3)) ?_
    rw [instT_eval_subst] at hEv ⊢
    refine orE6_head (instT_dead3 (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead2 (by omega) (ctxFreeBelow_nil 800) hG8)
      (instT_dead3a (by omega) (ctxFreeBelow_nil 800) hG8) ?_ (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8)
    refine exE5_low_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (instT_boundIn _ _ _ _))) (ctxFreeBelow_nil 4) hG4
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))) ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega),
      foldSucc_subst (z := hv3) (by omega), foldSucc_subst (z := hv4) (by omega),
      instT_subst (z := hv0) (Or.inl (by omega)), instT_subst (z := hv1) (Or.inl (by omega)), instT_subst (z := hv2) (Or.inl (by omega)),
      instT_subst (z := hv3) (Or.inl (by omega)), instT_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega,
      show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
      show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega,
      show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv4 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
      show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega]
    refine exI_b fb2 (.var 13) _ (allBoundIn_and (instT_boundIn _ _ _ _) (foldSucc_boundIn _ _)) (tbV8 13) ?_
    simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega]
    exact andI
      (instT_congr (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 13)
        (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead))))))
        (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
        (eqSymm (tag_inj (andER (andEL (pair4_inj (andEL assumeHead)))))) (eqRefl _) (andER (andER assumeHead)))
      (foldSucc_congr (tbV8 13) (tbV8 14) (tbV8 13) (tbV8 3) (eqRefl _) (eqSymm (andER (pair4_inj (andEL assumeHead)))) (andEL (andER assumeHead)))
  have h := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (foldSucc_boundIn _ _)))) hx hn ha ho
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega),
    form_subst_and, tagT_subst,
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)),
    foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega), foldSucc_subst (z := 2) (by omega), foldSucc_subst (z := 3) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega), foldSucc_subst (z := 908) (by omega), foldSucc_subst (z := 909) (by omega),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 908 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 909 out (termBelow_not_mem hn (by omega)), term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega))] at h
  exact impE h hi

theorem instT_bin_inv {Γ : List Form} (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true))
    {x n a b out : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstT x n (tagT k (pairT a b)) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (InstT x n a (.var fb2)) (.and (InstT x n b (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) out))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (InstT (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))
      (.ex fb2 (.ex fb3 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstT (.var 0) (.var 1) (.var 3) (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) (.var 4)))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI ?_)))))
    have hG5 : AllFreeBelow 5 (.ex fb2 (.ex fb3 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstT (.var 0) (.var 1) (.var 3) (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) (.var 4)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
        rcases hz.1 with h1 | h2 | h3
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 3) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
        · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 4) z h3 with h | h | h
          · simp [Term.vars] at h; exact Or.inl h
          · simp [Term.vars] at h; exact absurd h hz.2
          · simp [Term.vars] at h; exact Or.inr (by omega)
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG5
    have hEv : AllFreeBelow 5 ((instTBody.eval (hornDerivable instTBody)).subst hornV (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))) :=
      allFreeBelow_horn_eval instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
        (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) (termBelow_var (x := 4) (by omega)))
    refine horn_elim_head instTBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_pairT (tbV8 2) (tbV8 3))) (tbV8 4)) ?_
    rw [instT_eval_subst] at hEv ⊢
    have hLive : AllFreeBelow 5 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
        (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4)) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
        (.and (FoldBinT k isMul (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
          (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4)) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
          (.and (FoldBinT k isMul (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))]
        (.ex fb2 (.ex fb3 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstT (.var 0) (.var 1) (.var 3) (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) (.var 4)))))) := fun hEvL => by
      refine exE7_700_head hv0 hv1 hv2 hv3 hv4 hv5 hv6 10 11 12 13 14 15 16 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)))))
        (ctxFreeBelow_nil 5) hG5 hEvL fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
        foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega), foldBinT_subst (z := hv6) (by omega) (by omega),
        instT_subst (z := hv0) (Or.inl (by omega)), instT_subst (z := hv1) (Or.inl (by omega)), instT_subst (z := hv2) (Or.inl (by omega)),
        instT_subst (z := hv3) (Or.inl (by omega)), instT_subst (z := hv4) (Or.inl (by omega)), instT_subst (z := hv5) (Or.inl (by omega)), instT_subst (z := hv6) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega, show (0 : Nat) ≠ hv5 by omega, show (0 : Nat) ≠ hv6 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega, show (1 : Nat) ≠ hv6 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega, show (2 : Nat) ≠ hv5 by omega, show (2 : Nat) ≠ hv6 by omega,
        show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv4 by omega, show (3 : Nat) ≠ hv5 by omega, show (3 : Nat) ≠ hv6 by omega,
        show (4 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv1 by omega, show (4 : Nat) ≠ hv2 by omega, show (4 : Nat) ≠ hv3 by omega, show (4 : Nat) ≠ hv4 by omega, show (4 : Nat) ≠ hv5 by omega, show (4 : Nat) ≠ hv6 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega,
        show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv6 ≠ hv5 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega, show (10 : Nat) ≠ hv6 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega, show (11 : Nat) ≠ hv6 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega, show (12 : Nat) ≠ hv6 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (13 : Nat) ≠ hv6 by omega,
        show (14 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv6 by omega, show (15 : Nat) ≠ hv6 by omega]
      refine exI_b fb2 (.var 14) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinT_boundIn k isMul _ _ _)))) (tbV8 14) ?_
      simp only [form_subst_ex_ne (show fb3 ≠ fb2 by omega), form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), foldBinT_subst (z := fb2) (by omega) (by omega),
        Term.subst, ↓reduceIte, show fb3 ≠ fb2 by omega, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (4 : Nat) ≠ fb2 by omega]
      refine exI_b fb3 (.var 15) _ (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinT_boundIn k isMul _ _ _))) (tbV8 15) ?_
      simp only [form_subst_and, instT_subst (z := fb3) (Or.inl (by omega)), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (4 : Nat) ≠ fb3 by omega, show (14 : Nat) ≠ fb3 by omega]
      exact andI
        (instT_congr (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 14) (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 14)
          (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))) (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
          (eqSymm (pair_injL (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _) (andEL (andER (andER assumeHead))))
        (andI
          (instT_congr (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 15) (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 15)
            (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))) (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
            (eqSymm (pair_injR (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _) (andER (andER (andER assumeHead))))
          (foldBinT_congr k isMul (tbV8 14) (tbV8 15) (tbV8 16) (tbV8 14) (tbV8 15) (tbV8 4)
            (eqRefl _) (eqRefl _) (eqSymm (andER (pair4_inj (andEL assumeHead)))) (andEL (andER assumeHead))))
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact orE6_head (instT_dead3 (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instT_dead3a (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead5a (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))
        (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8)
    · exact orE6_head (instT_dead3 (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instT_dead3a (by omega) (ctxFreeBelow_nil 800) hG8) (instT_dead5a (by omega) (ctxFreeBelow_nil 800) hG8)
        (instT_dead7a (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))
  have h := inst01234 (Γ := Γ) hClosed (allBoundIn_imp (instT_boundIn _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinT_boundIn k isMul _ _ _))))))
    hx hn ha hb ho
  simp only [Form.subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega), form_subst_ex_ne (show fb2 ≠ 4 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega), form_subst_ex_ne (show fb2 ≠ 910 by omega),
    form_subst_ex_ne (show fb3 ≠ 0 by omega), form_subst_ex_ne (show fb3 ≠ 1 by omega), form_subst_ex_ne (show fb3 ≠ 2 by omega), form_subst_ex_ne (show fb3 ≠ 3 by omega), form_subst_ex_ne (show fb3 ≠ 4 by omega),
    form_subst_ex_ne (show fb3 ≠ 906 by omega), form_subst_ex_ne (show fb3 ≠ 907 by omega), form_subst_ex_ne (show fb3 ≠ 908 by omega), form_subst_ex_ne (show fb3 ≠ 909 by omega), form_subst_ex_ne (show fb3 ≠ 910 by omega),
    form_subst_and, tagT_subst, Code.pairT_subst,
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)),
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega), foldBinT_subst (z := 2) (by omega) (by omega), foldBinT_subst (z := 3) (by omega) (by omega), foldBinT_subst (z := 4) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega), foldBinT_subst (z := 909) (by omega) (by omega), foldBinT_subst (z := 910) (by omega) (by omega),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega, show fb2 ≠ 4 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega, show fb2 ≠ 910 by omega,
    show fb3 ≠ 0 by omega, show fb3 ≠ 1 by omega, show fb3 ≠ 2 by omega, show fb3 ≠ 3 by omega, show fb3 ≠ 4 by omega,
    show fb3 ≠ 906 by omega, show fb3 ≠ 907 by omega, show fb3 ≠ 908 by omega, show fb3 ≠ 909 by omega, show fb3 ≠ 910 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 908 a (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 909 b (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 910 out (termBelow_not_mem hn (by omega)), term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 910 out (termBelow_not_mem hb (by omega))] at h
  exact impE h hi

/-! ### `InstT` Uniqueness, Totality, Folding, and `TermOk` Preservation -/

theorem instT_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (InstT (.var 0) (.var 1) (.var 2) (.var 3))
      (.imp (InstT (.var 0) (.var 1) (.var 2) (.var 4)) (.eq (.var 3) (.var 4))))))))) := by
  let Q : Form := .all 705 (.imp (InstT (.var 0) (.var 1) (.var 2) (.var 705)) (.eq (.var 3) (.var 705)))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h; omega; have := instT_boundIn (.var 0) (.var 1) (.var 2) (.var 705) 795 h; omega; exact h
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with hi | (rfl | rfl)
    · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var 705) z).mp (hornDerivable_freeVars instTBody_valid _ z hi)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ4AtEq : ∀ x n t o, TermBelow 700 x → TermBelow 700 n → TermBelow 700 t → TermBelow 700 o →
      Q4At Q x n t o = .all 705 (.imp (InstT x n t (.var 705)) (.eq o (.var 705))) := fun x n t o hx hn ht ho => by
    simp only [Q4At, Q, Form.subst,
      instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)),
      instT_subst (z := 700) (Or.inl (by omega)), instT_subst (z := 701) (Or.inl (by omega)), instT_subst (z := 702) (Or.inl (by omega)), instT_subst (z := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
      show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (700 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 3 by omega, show (702 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
      show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free x 701 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 702 t (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free x 703 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 702 t (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free n 703 o (termBelow_not_mem hn (by omega)), term_subst_of_not_free t 703 o (termBelow_not_mem ht (by omega))]
  have hUse : ∀ {Δ} {x n t o1 o2 : Term}, TermBelow 700 x → TermBelow 700 n → TermBelow 700 t → TermBelow 700 o1 → TermBelow 800 o2 →
      Prov Δ (.all 705 (.imp (InstT x n t (.var 705)) (.eq o1 (.var 705)))) → Prov Δ (InstT x n t o2) → Prov Δ (.eq o1 o2) := fun {Δ x n t o1 o2} hx hn ht ho1 ho2 hall hi => by
    have h := allE 705 o2 _ (safe_of_boundIn_below (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) ho2) hall
    simp only [Form.subst, instT_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free x 705 o2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 705 o2 (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free t 705 o2 (termBelow_not_mem ht (by omega)), term_subst_of_not_free o1 705 o2 (termBelow_not_mem ho1 (by omega))] at h
    exact impE h hi
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (InstT (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed instTBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval instTBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb
          · have := p4_freeBelow1 hQ4 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((instTBody.eval (fun u => .and (hornDerivable instTBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (constF (.var hv2)) (constF (.var hv2)))))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (varF (.var hv0)) (constF (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (varF (.var hv2)) (varF (.var hv2)))) (.neg (.eq (.var hv2) (.var hv0)))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (succF (.var hv2)) (.var hv4)))
              (.and (FoldSucc (.var hv3) (.var hv4)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv3)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (addF (.var hv2) (.var hv3)) (.var hv6)))
              (.and (FoldAdd (.var hv4) (.var hv5) (.var hv6))
              (.and (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                    (.and (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (mulF (.var hv2) (.var hv3)) (.var hv6)))
              (.and (FoldMul (.var hv4) (.var hv5) (.var hv6))
              (.and (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                    (.and (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold instTBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        form_subst_ex_ne (show hv6 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst,
        foldSucc_subst (z := hornV) (by omega), foldBinT_subst (z := hornV) (by omega) (by omega),
        horn_subst instTBody_valid (x := hornV) (Or.inl (by omega)), InstT, hPAtSub (show hornV ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega, show hv6 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hBinStep : ∀ (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
          (.and (FoldBinT k isMul (.var hv4) (.var hv5) (.var hv6))
          (.and (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                (.and (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
          (.and (FoldBinT k isMul (.var hv4) (.var hv5) (.var hv6))
          (.and (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                (.and (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))]
        ((P4 Q).subst 0 (.var 1)) := fun k isMul hk hEvk => by
      refine exE7_700_head hv0 hv1 hv2 hv3 hv4 hv5 hv6 10 11 12 13 14 15 16 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx17 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
        foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega), foldBinT_subst (z := hv6) (by omega) (by omega),
        instT_subst (z := hv0) (Or.inl (by omega)), instT_subst (z := hv1) (Or.inl (by omega)), instT_subst (z := hv2) (Or.inl (by omega)),
        instT_subst (z := hv3) (Or.inl (by omega)), instT_subst (z := hv4) (Or.inl (by omega)), instT_subst (z := hv5) (Or.inl (by omega)), instT_subst (z := hv6) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega), hPAtSub (show hv6 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega, show (1 : Nat) ≠ hv6 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega,
        show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega, show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega, show hv6 ≠ hv5 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega, show (10 : Nat) ≠ hv6 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega, show (11 : Nat) ≠ hv6 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega, show (12 : Nat) ≠ hv6 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (13 : Nat) ≠ hv6 by omega,
        show (14 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv6 by omega, show (15 : Nat) ≠ hv6 by omega] at hCtx17 ⊢
      have hIH1 := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx17) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (ctxFreeBelow_mono (by omega) hCtx17) (andER (andER (andER (andER assumeHead))))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14)] at hIH1
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15)] at hIH2
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx17) (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (tbV7 16) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (tbV7 16)]
      refine allI 705 (ctxFreeBelow_fresh hCtx17 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx17)
      refine exE2_low fb2 fb3 710 711 (instT_bin_inv k isMul hk (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinT_boundIn k isMul _ _ _)))
        hCtx706 (allFreeBelow_eq (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 13) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 705) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega,
        show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega, show (705 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact foldBinT_unique k isMul (tbV8 14) (tbV8 15) (tbV8 16) (tbV8 705)
        (andEL (andER (weakHead (weakHead assumeHead))))
        (foldBinT_congr k isMul (tbV8 710) (tbV8 711) (tbV8 705) (tbV8 14) (tbV8 15) (tbV8 705)
          (eqSymm (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (tbV8 710) (weakHead (weakHead hIH1)) (andEL assumeHead)))
          (eqSymm (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (tbV8 711) (weakHead (weakHead hIH2)) (andEL (andER assumeHead))))
          (eqRefl _) (andER (andER assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head ?_ ?_ ?_ ?_ ?_ ?_
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx13 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (tbV7 11) (termBelow_constF (tbV7 12)) (termBelow_constF (tbV7 12)) assumeHead ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_constF (tbV7 12)) (termBelow_constF (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact eqSymm (instT_const_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) assumeHead)
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (tbV7 11) (termBelow_varF (tbV7 10)) (termBelow_constF (tbV7 11)) assumeHead ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_varF (tbV7 10)) (termBelow_constF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      exact eqSymm (instT_var_eq_inv (tbV8 10) (tbV8 11) (tbV8 705) assumeHead)
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (tbV7 11) (termBelow_varF (tbV7 12)) (termBelow_varF (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_varF (tbV7 12)) (termBelow_varF (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact eqSymm (instT_var_ne_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) (andER (weakHead assumeHead)) assumeHead)
    · refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldSucc_boundIn _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega),
        foldSucc_subst (z := hv3) (by omega), foldSucc_subst (z := hv4) (by omega),
        instT_subst (z := hv0) (Or.inl (by omega)), instT_subst (z := hv1) (Or.inl (by omega)), instT_subst (z := hv2) (Or.inl (by omega)),
        instT_subst (z := hv3) (Or.inl (by omega)), instT_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (tbV7 10) (tbV7 11) (termBelow_succF (tbV7 12)) (tbV7 14) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_succF (tbV7 12)) (tbV7 14)]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_succF (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 705) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx15)
      refine exE1_low fb2 710 (instT_succ_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (foldSucc_boundIn _ _))
        hCtx706 (allFreeBelow_eq (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · rcases foldSucc_freeVars (.var fb2) (.var 705) z h2 with h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (by omega)) fun _ => ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega]
      exact foldSucc_unique (tbV8 13) (tbV8 14) (tbV8 705)
        (andEL (andER (weakHead (weakHead assumeHead))))
        (foldSucc_congr (tbV8 710) (tbV8 705) (tbV8 13) (tbV8 705)
          (eqSymm (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (tbV8 710) (weakHead (weakHead hIH)) (andEL assumeHead)))
          (eqRefl _) (andER assumeHead))
    · exact hBinStep 3 false (Or.inl ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · exact hBinStep 4 true (Or.inr ⟨rfl, rfl⟩) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [InstT (.var 0) (.var 1) (.var 2) (.var 4), InstT (.var 0) (.var 1) (.var 2) (.var 3)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (tbV8 4) (impE h3 (weakHead assumeHead)) assumeHead

theorem instT_unique {Γ : List Form} {x n t o1 o2 : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ht : TermBelow 800 t) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (InstT x n t o1)) (h2 : Prov Γ (InstT x n t o2)) : Prov Γ (.eq o1 o2) := by
  have hi := inst01234 (Γ := Γ) instT_unique_closed (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) hx hn ht ho1 ho2
  simp only [Form.subst,
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)),
    instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)),
    instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 t (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 o1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 o2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 908 t (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 909 o1 (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 910 o2 (termBelow_not_mem hn (by omega)), term_subst_of_not_free t 909 o1 (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 910 o2 (termBelow_not_mem ht (by omega)), term_subst_of_not_free o1 910 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem instT_total_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (TermOk (.var 0) (.var 1)) (.ex fb2 (InstT (.var 2) (.var 3) (.var 1) (.var fb2)))))))) := by
  let Q : Form := .all 705 (.all 706 (.ex fb2 (InstT (.var 705) (.var 706) (.var 1) (.var fb2))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.ex, boundVars, List.mem_cons] at hm
    rcases hm with h | h | h | h; omega; omega; omega; have := instT_boundIn (.var 705) (.var 706) (.var 1) (.var fb2) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    have h := (pair4T_vars (.var 705) (.var 706) (.var 1) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz.1.1)
    simp only [Term.vars, List.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl hz.2
    · exact Or.inr (by omega)
    · exact absurd rfl hz.1.2
  have hQ2AtEq : ∀ v t, TermBelow 700 v → TermBelow 700 t →
      Q2At Q v t = .all 705 (.all 706 (.ex fb2 (InstT (.var 705) (.var 706) t (.var fb2)))) := fun v t hv ht => by
    simp only [Q2At, Q, Form.subst,
      form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
      form_subst_ex_ne (show fb2 ≠ 700 by omega), form_subst_ex_ne (show fb2 ≠ 701 by omega),
      instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)),
      instT_subst (z := 700) (Or.inl (by omega)), instT_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 700 by omega, show fb2 ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 700 by omega]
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
    have hBinStep : ∀ (k : Nat) (isMul : Bool)
        (hMk : ∀ {Δ} {x n a b a' b' out}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinT k isMul a' b' out) → Prov Δ (InstT x n a a') → Prov Δ (InstT x n b b') → Prov Δ (InstT x n (tagT k (pairT a b)) out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
          (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
          (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))] ((P2 Q).subst 0 (.var 1)) := fun k isMul hMk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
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
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) ?_)
      have hG707 : AllFreeBelow 707 (.ex fb2 (InstT (.var 705) (.var 706) (tagT k (pairT (.var 11) (.var 12))) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (tagT k (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz)
          simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
          rcases h with rfl | rfl | (rfl | rfl) | rfl
          exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb2 710 (allE_self 706 _ (allE_self 705 _ hIH1)) (by omega) ⟨by omega, by omega⟩ (instT_boundIn _ _ _ _)
        (ctxFreeBelow_mono (by omega) hCtx13) hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
        fun hCtx711 => ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (allE_self 706 _ (allE_self 705 _ (weakHead hIH2))) (by omega) ⟨by omega, by omega⟩ (instT_boundIn _ _ _ _)
        hCtx711 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
        fun hCtx712 => ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega] at hCtx712 ⊢
      refine exE1_low fb2 712 (foldBinT_total k isMul (tbV8 710) (tbV8 711)) (by omega) ⟨by omega, by omega⟩ (foldBinT_boundIn k isMul _ _ _)
        hCtx712 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          rcases foldBinT_freeVars k isMul (.var 710) (.var 711) (.var fb2) z hz with h | h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h) fun _ => ?_
      simp only [foldBinT_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega]
      refine exI_b fb2 (.var 712) _ (instT_boundIn _ _ _ _) (tbV8 712) ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
      exact hMk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 711) (tbV8 712) assumeHead (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_ ?_ ?_
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_constF (tbV7 11)) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_constF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) ?_)
      refine exI_b fb2 (constF (.var 11)) _ (instT_boundIn _ _ _ _) (termBelow_constF (tbV8 11)) ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
      exact instT_const (tbV8 705) (tbV8 706) (tbV8 11)
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (memL_boundIn _ _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_varF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (orE (em (.eq (.var 11) (.var 705))) ?_ ?_))
      · refine exI_b fb2 (constF (.var 706)) _ (instT_boundIn _ _ _ _) (termBelow_constF (tbV8 706)) ?_
        simp only [instT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact instT_congr (tbV8 705) (tbV8 706) (termBelow_varF (tbV8 705)) (termBelow_constF (tbV8 706))
          (tbV8 705) (tbV8 706) (termBelow_varF (tbV8 11)) (termBelow_constF (tbV8 706))
          (eqRefl _) (eqRefl _) (tag_congr 1 (eqSymm assumeHead)) (eqRefl _) (instT_var_eq (tbV8 705) (tbV8 706))
      · refine exI_b fb2 (varF (.var 11)) _ (instT_boundIn _ _ _ _) (termBelow_varF (tbV8 11)) ?_
        simp only [instT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact instT_var_ne (tbV8 705) (tbV8 706) (tbV8 11) assumeHead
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
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) ?_)
      have hG707 : AllFreeBelow 707 (.ex fb2 (InstT (.var 705) (.var 706) (succF (.var 11)) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (succF (.var 11)) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz)
          simp only [tagT_vars, Term.vars, List.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb2 710 (allE_self 706 _ (allE_self 705 _ hIH)) (by omega) ⟨by omega, by omega⟩ (instT_boundIn _ _ _ _)
        (ctxFreeBelow_mono (by omega) hCtx12) hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
        fun hCtx711 => ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (foldSucc_total (tbV8 710)) (by omega) ⟨by omega, by omega⟩ (foldSucc_boundIn _ _)
        hCtx711 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          rcases foldSucc_freeVars (.var 710) (.var fb2) z hz with h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h) fun _ => ?_
      simp only [foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb2 by omega]
      refine exI_b fb2 (.var 711) _ (instT_boundIn _ _ _ _) (tbV8 711) ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
      exact instT_succ (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 710) (tbV8 711) assumeHead (weakHead assumeHead)
    · exact hBinStep 3 false instT_add (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    · exact hBinStep 4 true instT_mul (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  have h0 := allE (Γ := [TermOk (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 assumeHead
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)))) (termBelow_var (x := 2) (by omega))) hQ
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 705 by omega), instT_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (706 : Nat) ≠ 705 by omega, show fb2 ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  have h3 := allE 706 (.var 3) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (instT_boundIn _ _ _ _)) (tbV8 3)) h2
  simp only [form_subst_ex_ne (show fb2 ≠ 706 by omega), instT_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show fb2 ≠ 706 by omega, show (2 : Nat) ≠ 706 by omega, show (1 : Nat) ≠ 706 by omega] at h3
  exact h3

theorem instT_total {Γ : List Form} {vs t x n : Term}
    (hvs : TermBelow 800 vs) (ht : TermBelow 800 t) (hx : TermBelow 800 x) (hn : TermBelow 800 n)
    (hok : Prov Γ (TermOk vs t)) : Prov Γ (.ex fb2 (InstT x n t (.var fb2))) := by
  have hi := inst0123 (Γ := Γ) instT_total_closed (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (instT_boundIn _ _ _ _))) hvs ht hx hn
  simp only [Form.subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega),
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)), termOk_subst (z := 3) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)), termOk_subst (z := 909) (Or.inr (by omega)),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free vs 907 t (termBelow_not_mem hvs (by omega)), term_subst_of_not_free vs 908 x (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 909 n (termBelow_not_mem hvs (by omega)), term_subst_of_not_free t 908 x (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 909 n (termBelow_not_mem ht (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega))] at hi
  exact impE hi hok

theorem instT_foldSucc {Γ : List Form} {x n a b a' b' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (hf : Prov Γ (FoldSucc a b)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) : Prov Γ (FoldSucc a' b') := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (FoldSucc (.var 2) (.var 3)) (.imp (InstT (.var 0) (.var 1) (.var 2) (.var 4))
        (.imp (InstT (.var 0) (.var 1) (.var 3) (.var 5)) (FoldSucc (.var 4) (.var 5))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
      (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
    have hΓ6 : CtxFreeBelow 6 _ := ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 5) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 4) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_foldSucc (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 6)))
    refine orE (weakHead (weakHead assumeHead)) ?_ ?_
    · refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))
        hΓ6 (allFreeBelow_foldSucc (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega)))
        (allFreeBelow_or_left (allFreeBelow_foldSucc (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega]
      exact foldSucc_congr (termBelow_constF (tbV8 10)) (termBelow_constF (termBelow_succ (tbV8 10))) (tbV8 4) (tbV8 5)
        (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 4)
          (instT_congr (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 4) (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 10)) (tbV8 4)
            (eqRefl _) (eqRefl _) (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))))
        (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (termBelow_succ (tbV8 10)) (tbV8 5)
          (instT_congr (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 5) (tbV8 0) (tbV8 1) (termBelow_constF (termBelow_succ (tbV8 10))) (tbV8 5)
            (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead assumeHead))))
        (foldSucc_const (tbV8 10))
    · refine exE1_low fb2 10 (instT_succ_inv (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 5)
          (instT_congr (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 5) (tbV8 0) (tbV8 1) (termBelow_succF (tbV8 2)) (tbV8 5)
            (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (foldSucc_boundIn _ _))
        (ctxFreeBelow_cons (allFreeBelow_or_right (allFreeBelow_foldSucc (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) hΓ6)
        (allFreeBelow_foldSucc (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · rcases foldSucc_freeVars (.var fb2) (.var 5) z h2 with h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (by omega)) fun _ => ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (5 : Nat) ≠ fb2 by omega]
      exact foldSucc_congr (tbV8 10) (tbV8 5) (tbV8 4) (tbV8 5)
        (instT_unique (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 4) (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead))))
        (eqRefl _) (andER assumeHead)
  have hi := inst012345 (Γ := Γ) hClosed (allBoundIn_imp (foldSucc_boundIn _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (foldSucc_boundIn _ _)))) hx hn ha hb ha' hb'
  simp only [Form.subst,
    foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega), foldSucc_subst (z := 2) (by omega),
    foldSucc_subst (z := 3) (by omega), foldSucc_subst (z := 4) (by omega), foldSucc_subst (z := 5) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega), foldSucc_subst (z := 908) (by omega),
    foldSucc_subst (z := 909) (by omega), foldSucc_subst (z := 910) (by omega), foldSucc_subst (z := 911) (by omega),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)),
    instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)), instT_subst (z := 5) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)),
    instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)), instT_subst (z := 911) (Or.inr (by omega)),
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
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 a' (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 911 b' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 908 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 909 b (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 910 a' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 911 b' (termBelow_not_mem hn (by omega)), term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 911 b' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 910 a' (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 911 b' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' 911 b' (termBelow_not_mem ha' (by omega))] at hi
  exact impE (impE (impE hi hf) h1) h2

/-- Generic 8-variable instantiation helper for closed `∀ 0..7, p` formulas (`AllBoundIn 800 906 p`). -/
theorem inst01234567 {Γ : List Form} {p : Form}
    (hd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 p)))))))))
    (hb : AllBoundIn 800 906 p)
    {t0 t1 t2 t3 t4 t5 t6 t7 : Term}
    (h0 : TermBelow 800 t0) (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2) (h3 : TermBelow 800 t3)
    (h4 : TermBelow 800 t4) (h5 : TermBelow 800 t5) (h6 : TermBelow 800 t6) (h7 : TermBelow 800 t7) :
    Prov Γ ((((((((((((((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 6 (.var 912)).subst 7 (.var 913)).subst 906 t0).subst 907 t1).subst 908 t2).subst 909 t3).subst 910 t4).subst 911 t5).subst 912 t6).subst 913 t7) := by
  have hB' : ∀ {lo : Nat} {f : Form} {v : Nat} {t : Term}, AllBoundIn lo 906 f → AllBoundIn lo 906 (f.subst v t) := fun h z hz => by rw [boundVars_subst] at hz; exact h z hz
  have hSafeHi : ∀ {f : Form} {v w : Nat}, AllBoundIn 0 906 f → 906 ≤ w → SafeSubst v (.var w) f :=
    fun hf hw => safe_of_not_bound fun z hz hm => by simp [Term.vars] at hm; subst hm; have := hf z hz; omega
  have hb0 : AllBoundIn 0 906 p := allBoundIn_mono (by omega) (by omega) hb
  have hSt : ∀ {v : Nat} {u : Term} {q : Form}, AllBoundIn 800 906 q → TermBelow 800 u → Derives q → Derives (q.subst v u) :=
    fun {v u q} hq hu h => Derives.mp (Derives.allElim v u q (safe_of_boundIn_below hq hu)) (Derives.gen v h)
  have a0 : Derives (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (p.subst 0 (.var 906))))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 0 (.var 906) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) hb0))))))) (by omega))) hd
  have a1 : Derives (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 ((p.subst 0 (.var 906)).subst 1 (.var 907)))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 1 (.var 907) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' hb0))))))) (by omega))) a0
  have a2 : Derives (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 2 (.var 908) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' hb0))))))) (by omega))) a1
  have a3 : Derives (.all 4 (.all 5 (.all 6 (.all 7 ((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 3 (.var 909) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' hb0))))))) (by omega))) a2
  have a4 : Derives (.all 5 (.all 6 (.all 7 (((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 4 (.var 910) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' (hB' hb0))))))) (by omega))) a3
  have a5 : Derives (.all 6 (.all 7 ((((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 5 (.var 911) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' (hB' (hB' hb0))))))) (by omega))) a4
  have a6 : Derives (.all 7 (((((((p.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 6 (.var 912))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 6 (.var 912) _ (hSafeHi (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' (hB' (hB' (hB' hb0))))))) (by omega))) a5
  have a7 := Derives.mp (Derives.allElim 7 (.var 913) _ (hSafeHi (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb0))))))) (by omega))) a6
  exact ofDerives (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))))))) h7
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))))))) h6
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))))) h5
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))))) h4
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))) h3
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))) h2
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))) h1
    (hSt (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))) h0 a7))))))))

theorem instT_foldBinT {Γ : List Form} (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true))
    {x n a b c a' b' c' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (hc' : TermBelow 800 c')
    (hf : Prov Γ (FoldBinT k isMul a b c)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) (h3 : Prov Γ (InstT x n c c')) :
    Prov Γ (FoldBinT k isMul a' b' c') := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
      (.imp (FoldBinT k isMul (.var 2) (.var 3) (.var 4))
      (.imp (InstT (.var 0) (.var 1) (.var 2) (.var 5))
      (.imp (InstT (.var 0) (.var 1) (.var 3) (.var 6))
      (.imp (InstT (.var 0) (.var 1) (.var 4) (.var 7)) (FoldBinT k isMul (.var 5) (.var 6) (.var 7)))))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _)
      (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (allI 7 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))))))
    have hΓ8 : CtxFreeBelow 8 _ :=
      ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 7) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 6) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 5) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_foldBinT k isMul (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega))) (ctxFreeBelow_nil 8))))
    refine orE (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hΓ8 (allFreeBelow_foldBinT k isMul (termBelow_var (x := 5) (by omega)) (termBelow_var (x := 6) (by omega)) (termBelow_var (x := 7) (by omega)))
        (allFreeBelow_or_left (allFreeBelow_foldBinT k isMul (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)))) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
        show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega, show (4 : Nat) ≠ fb0 by omega,
        show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega, show (4 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      exact foldBinT_congr k isMul (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (termBelow_constF (termBelow_termOp isMul (tbV8 10) (tbV8 11)))
        (tbV8 5) (tbV8 6) (tbV8 7)
        (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 5)
          (instT_congr (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 5) (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 10)) (tbV8 5)
            (eqRefl _) (eqRefl _) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))))
        (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (tbV8 11) (tbV8 6)
          (instT_congr (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 6) (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 11)) (tbV8 6)
            (eqRefl _) (eqRefl _) (andEL (andER assumeHead)) (eqRefl _) (weakHead (weakHead assumeHead)))))
        (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (termBelow_termOp isMul (tbV8 10) (tbV8 11)) (tbV8 7)
          (instT_congr (tbV8 0) (tbV8 1) (tbV8 4) (tbV8 7) (tbV8 0) (tbV8 1) (termBelow_constF (termBelow_termOp isMul (tbV8 10) (tbV8 11))) (tbV8 7)
            (eqRefl _) (eqRefl _) (andER (andER assumeHead)) (eqRefl _) (weakHead assumeHead))))
        (foldBinT_const k isMul (tbV8 10) (tbV8 11))
    · refine exE2_low fb2 fb3 10 11 (instT_bin_inv k isMul hk (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 7)
          (instT_congr (tbV8 0) (tbV8 1) (tbV8 4) (tbV8 7) (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_pairT (tbV8 2) (tbV8 3))) (tbV8 7)
            (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinT_boundIn k isMul _ _ _)))
        (ctxFreeBelow_cons (allFreeBelow_or_right (allFreeBelow_foldBinT k isMul (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)))) hΓ8)
        (allFreeBelow_foldBinT k isMul (termBelow_var (x := 5) (by omega)) (termBelow_var (x := 6) (by omega)) (termBelow_var (x := 7) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 0) (.var 1) (.var 3) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 7) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (7 : Nat) ≠ fb2 by omega,
        show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (7 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega]
      exact foldBinT_congr k isMul (tbV8 10) (tbV8 11) (tbV8 7) (tbV8 5) (tbV8 6) (tbV8 7)
        (instT_unique (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 5) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (instT_unique (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 11) (tbV8 6) (andEL (andER assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
        (eqRefl _) (andER (andER assumeHead))
  have hi := inst01234567 (Γ := Γ) hClosed
    (allBoundIn_imp (foldBinT_boundIn k isMul _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (foldBinT_boundIn k isMul _ _ _)))))
    hx hn ha hb hc ha' hb' hc'
  simp only [Form.subst,
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega), foldBinT_subst (z := 2) (by omega) (by omega), foldBinT_subst (z := 3) (by omega) (by omega),
    foldBinT_subst (z := 4) (by omega) (by omega), foldBinT_subst (z := 5) (by omega) (by omega), foldBinT_subst (z := 6) (by omega) (by omega), foldBinT_subst (z := 7) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega), foldBinT_subst (z := 909) (by omega) (by omega),
    foldBinT_subst (z := 910) (by omega) (by omega), foldBinT_subst (z := 911) (by omega) (by omega), foldBinT_subst (z := 912) (by omega) (by omega), foldBinT_subst (z := 913) (by omega) (by omega),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)),
    instT_subst (z := 4) (Or.inl (by omega)), instT_subst (z := 5) (Or.inl (by omega)), instT_subst (z := 6) (Or.inl (by omega)), instT_subst (z := 7) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)),
    instT_subst (z := 910) (Or.inr (by omega)), instT_subst (z := 911) (Or.inr (by omega)), instT_subst (z := 912) (Or.inr (by omega)), instT_subst (z := 913) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega, show (7 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega, show (7 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega, show (7 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega, show (7 : Nat) ≠ 3 by omega,
    show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, show (7 : Nat) ≠ 4 by omega,
    show (6 : Nat) ≠ 5 by omega, show (7 : Nat) ≠ 5 by omega, show (7 : Nat) ≠ 6 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega, show (906 : Nat) ≠ 6 by omega, show (906 : Nat) ≠ 7 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega, show (907 : Nat) ≠ 6 by omega, show (907 : Nat) ≠ 7 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (908 : Nat) ≠ 6 by omega, show (908 : Nat) ≠ 7 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 6 by omega, show (909 : Nat) ≠ 7 by omega,
    show (910 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 6 by omega, show (910 : Nat) ≠ 7 by omega,
    show (911 : Nat) ≠ 6 by omega, show (911 : Nat) ≠ 7 by omega, show (912 : Nat) ≠ 7 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega, show (913 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega, show (913 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega, show (913 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega, show (913 : Nat) ≠ 909 by omega,
    show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, show (913 : Nat) ≠ 910 by omega,
    show (912 : Nat) ≠ 911 by omega, show (913 : Nat) ≠ 911 by omega, show (913 : Nat) ≠ 912 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 c (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 911 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 912 b' (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 913 c' (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 908 a (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 909 b (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 910 c (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 911 a' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 912 b' (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 913 c' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 910 c (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 912 b' (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 913 c' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 910 c (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 911 a' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 912 b' (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 913 c' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 911 a' (termBelow_not_mem hc (by omega)), term_subst_of_not_free c 912 b' (termBelow_not_mem hc (by omega)), term_subst_of_not_free c 913 c' (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free a' 912 b' (termBelow_not_mem ha' (by omega)), term_subst_of_not_free a' 913 c' (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free b' 913 c' (termBelow_not_mem hb' (by omega))] at hi
  exact impE (impE (impE (impE hi hf) h1) h2) h3

/-- `InstT` preserves `TermOk` under `SubL vs' (consL x vs)`. -/
theorem instT_termOk_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (TermOk (.var 0) (.var 1)) (.imp (SubL (.var 0) (consL (.var 2) (.var 4)))
        (.imp (InstT (.var 2) (.var 3) (.var 1) (.var 5)) (TermOk (.var 4) (.var 5))))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707 (.all 708 (.imp (SubL (.var 0) (consL (.var 705) (.var 707)))
    (.imp (InstT (.var 705) (.var 706) (.var 1) (.var 708)) (TermOk (.var 707) (.var 708)))))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | h; omega; omega; omega; omega
    · have := subL_boundIn (.var 0) (consL (.var 705) (.var 707)) 795 h; omega
    · have := instT_boundIn (.var 705) (.var 706) (.var 1) (.var 708) 795 h; omega
    · have := termOk_boundIn (.var 707) (.var 708) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1.1 with hs | hi | ht
    · rcases subL_freeVars (.var 0) (consL (.var 705) (.var 707)) z hs with h | h
      · simp [Term.vars] at h; exact Or.inr (by omega)
      · simp only [consT, pairT_vars, Term.vars, List.mem_singleton] at h
        rcases h with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.1.2
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 1) (.var 708) z).mp (hornDerivable_freeVars instTBody_valid _ z hi)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · have h := (pairT_vars (.var 707) (.var 708) z).mp (hornDerivable_freeVars termOkBody_valid _ z ht)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with rfl | rfl; exact absurd rfl hz.1.2; exact absurd rfl hz.1.1.2
  have hQ2AtEq : ∀ v t, TermBelow 700 v → TermBelow 700 t →
      Q2At Q v t = .all 705 (.all 706 (.all 707 (.all 708 (.imp (SubL v (consL (.var 705) (.var 707)))
        (.imp (InstT (.var 705) (.var 706) t (.var 708)) (TermOk (.var 707) (.var 708))))))) := fun v t hv ht => by
    simp only [Q2At, Q, Form.subst, consT_subst,
      subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
      subL_subst (z := 700) (by omega) (Or.inl (by omega)), subL_subst (z := 701) (by omega) (Or.inl (by omega)),
      instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)),
      instT_subst (z := 700) (Or.inl (by omega)), instT_subst (z := 701) (Or.inl (by omega)),
      termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)),
      termOk_subst (z := 700) (Or.inl (by omega)), termOk_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega,
      show (708 : Nat) ≠ 0 by omega, show (708 : Nat) ≠ 1 by omega, show (708 : Nat) ≠ 700 by omega, show (708 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free v 701 t (termBelow_not_mem hv (by omega))]
  have hUse : ∀ {Δ} {v t x n vs o : Term}, TermBelow 700 v → TermBelow 700 t → TermBelow 705 x → TermBelow 705 n → TermBelow 705 vs → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (SubL v (consL (.var 705) (.var 707)))
        (.imp (InstT (.var 705) (.var 706) t (.var 708)) (TermOk (.var 707) (.var 708)))))))) →
      Prov Δ (SubL v (consL x vs)) → Prov Δ (InstT x n t o) → Prov Δ (TermOk vs o) := fun {Δ v t x n vs o} hv ht hx hn hvs ho hall hs hi => by
    have a1 := allE 705 x _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))))))
      (termBelow_mono (by omega) hx)) hall
    simp only [Form.subst, consT_subst, subL_subst (z := 705) (by omega) (Or.inl (by omega)), instT_subst (z := 705) (Or.inl (by omega)), termOk_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, show (708 : Nat) ≠ 705 by omega,
      term_subst_of_not_free v 705 x (termBelow_not_mem hv (by omega)), term_subst_of_not_free t 705 x (termBelow_not_mem ht (by omega))] at a1
    have a2 := allE 706 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _))))))
      (termBelow_mono (by omega) hn)) a1
    simp only [Form.subst, consT_subst, subL_subst (z := 706) (by omega) (Or.inl (by omega)), instT_subst (z := 706) (Or.inl (by omega)), termOk_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, show (708 : Nat) ≠ 706 by omega,
      term_subst_of_not_free v 706 n (termBelow_not_mem hv (by omega)), term_subst_of_not_free t 706 n (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free x 706 n (termBelow_not_mem hx (by omega))] at a2
    have a3 := allE 707 vs _ (safe_of_boundIn_below (allBoundIn_all (lo := 708) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))))
      (termBelow_mono (by omega) hvs)) a2
    simp only [Form.subst, consT_subst, subL_subst (z := 707) (by omega) (Or.inl (by omega)), instT_subst (z := 707) (Or.inl (by omega)), termOk_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (708 : Nat) ≠ 707 by omega,
      term_subst_of_not_free v 707 vs (termBelow_not_mem hv (by omega)), term_subst_of_not_free t 707 vs (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free x 707 vs (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 707 vs (termBelow_not_mem hn (by omega))] at a3
    have a4 := allE 708 o _ (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (termOk_boundIn _ _))) ho) a3
    simp only [Form.subst, consT_subst, subL_subst (z := 708) (by omega) (Or.inl (by omega)), instT_subst (z := 708) (Or.inl (by omega)), termOk_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free v 708 o (termBelow_not_mem hv (by omega)), term_subst_of_not_free t 708 o (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free x 708 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 708 o (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free vs 708 o (termBelow_not_mem hvs (by omega))] at a4
    exact impE (impE a4 hs) hi
  have hUseSelf : ∀ {Δ} {v t o : Term}, TermBelow 700 v → TermBelow 700 t → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (SubL v (consL (.var 705) (.var 707)))
        (.imp (InstT (.var 705) (.var 706) t (.var 708)) (TermOk (.var 707) (.var 708)))))))) →
      Prov Δ (SubL v (consL (.var 705) (.var 707))) → Prov Δ (InstT (.var 705) (.var 706) t o) → Prov Δ (TermOk (.var 707) o) := fun {Δ v t o} hv ht ho hall hs hi => by
    have a3 := allE_self 707 _ (allE_self 706 _ (allE_self 705 _ hall))
    have a4 := allE 708 o _ (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (termOk_boundIn _ _))) ho) a3
    simp only [Form.subst, consT_subst, subL_subst (z := 708) (by omega) (Or.inl (by omega)), instT_subst (z := 708) (Or.inl (by omega)), termOk_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 708 by omega, show (706 : Nat) ≠ 708 by omega, show (707 : Nat) ≠ 708 by omega,
      term_subst_of_not_free v 708 o (termBelow_not_mem hv (by omega)), term_subst_of_not_free t 708 o (termBelow_not_mem ht (by omega))] at a4
    exact impE (impE a4 hs) hi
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
    have hBinStep : ∀ (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true))
        (hFoldOk : ∀ {Δ} {vs a b out}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b → TermBelow 800 out →
          Prov Δ (TermOk vs a) → Prov Δ (TermOk vs b) → Prov Δ (FoldBinT k isMul a b out) → Prov Δ (TermOk vs out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
          (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2))))
          (.and (.and (TermOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (TermOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))] ((P2 Q).subst 0 (.var 1)) := fun k isMul hk hFoldOk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isConstF_boundIn _))))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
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
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 10) (by omega)) (termBelow_consL (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx13))
      refine exE2_low fb2 fb3 710 711 (instT_bin_inv k isMul hk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 708) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinT_boundIn k isMul _ _ _)))
        hCtx709 (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 708) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact hFoldOk (tbV8 707) (tbV8 710) (tbV8 711) (tbV8 708)
        (hUseSelf (tbV7 10) (tbV7 11) (tbV8 710) (weakHead (weakHead (weakHead hIH1))) (weakHead (weakHead assumeHead)) (andEL assumeHead))
        (hUseSelf (tbV7 10) (tbV7 12) (tbV8 711) (weakHead (weakHead (weakHead hIH2))) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead)))
        (andER (andER assumeHead))
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_ ?_ ?_
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_constF (tbV7 11)) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_constF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_)))))
      exact termOk_congr (tbV8 707) (termBelow_constF (tbV8 11)) (tbV8 707) (tbV8 708) (eqRefl _)
        (eqSymm (instT_const_inv (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 708) assumeHead)) (termOk_const (tbV8 707) (tbV8 11))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (memL_boundIn _ _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, memL_subst (z := hv0) (Or.inl (by omega)), memL_subst (z := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_varF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI (orE (em (.eq (.var 11) (.var 705))) ?_ ?_))))))
      · exact termOk_congr (tbV8 707) (termBelow_constF (tbV8 706)) (tbV8 707) (tbV8 708) (eqRefl _)
          (eqSymm (instT_var_eq_inv (tbV8 705) (tbV8 706) (tbV8 708)
            (instT_congr (tbV8 705) (tbV8 706) (termBelow_varF (tbV8 11)) (tbV8 708) (tbV8 705) (tbV8 706) (termBelow_varF (tbV8 705)) (tbV8 708)
              (eqRefl _) (eqRefl _) (tag_congr 1 assumeHead) (eqRefl _) (weakHead assumeHead))))
          (termOk_const (tbV8 707) (tbV8 706))
      · refine termOk_congr (tbV8 707) (termBelow_varF (tbV8 11)) (tbV8 707) (tbV8 708) (eqRefl _)
          (eqSymm (instT_var_ne_inv (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 708) assumeHead (weakHead assumeHead))) (termOk_var (tbV8 707) (tbV8 11) ?_)
        exact orE (memL_cons_inv (tbV8 11) (tbV8 705) (tbV8 707)
          (subL_mem (tbV8 11) (tbV8 10) (termBelow_consL (tbV8 705) (tbV8 707)) (weakHead (weakHead assumeHead)) (andER (weakHead (weakHead (weakHead assumeHead))))))
          (botE (negE (weakHead assumeHead) assumeHead)) assumeHead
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
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_succF (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 10) (by omega)) (termBelow_consL (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx12))
      refine exE1_low fb2 710 (instT_succ_inv (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 708) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (foldSucc_boundIn _ _))
        hCtx709 (allFreeBelow_horn termOkBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · rcases foldSucc_freeVars (.var fb2) (.var 708) z h2 with h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact Or.inr (by omega)) fun _ => ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
      exact foldSucc_termOk (tbV8 707) (tbV8 710) (tbV8 708)
        (hUseSelf (tbV7 10) (tbV7 11) (tbV8 710) (weakHead (weakHead (weakHead hIH))) (weakHead (weakHead assumeHead)) (andEL assumeHead))
        (andER assumeHead)
    · exact hBinStep 3 false (Or.inl ⟨rfl, rfl⟩) foldAdd_termOk (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
    · exact hBinStep 4 true (Or.inr ⟨rfl, rfl⟩) foldMul_termOk (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
  have h0 := allE (Γ := [InstT (.var 2) (.var 3) (.var 1) (.var 5), SubL (.var 0) (consL (.var 2) (.var 4)), TermOk (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  exact hUse (tbV7 0) (tbV7 1) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)) (tbV8 5)
    (impE h1 (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead

theorem instT_termOk {Γ : List Form} {vs' t x n vs out : Term}
    (hvs' : TermBelow 800 vs') (ht : TermBelow 800 t) (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hvs : TermBelow 800 vs) (ho : TermBelow 800 out)
    (hok : Prov Γ (TermOk vs' t)) (hsub : Prov Γ (SubL vs' (consL x vs))) (hi : Prov Γ (InstT x n t out)) : Prov Γ (TermOk vs out) := by
  have h := inst012345 (Γ := Γ) instT_termOk_closed
    (allBoundIn_imp (termOk_boundIn _ _) (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (termOk_boundIn _ _)))) hvs' ht hx hn hvs ho
  simp only [Form.subst, consT_subst,
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)),
    termOk_subst (z := 3) (Or.inl (by omega)), termOk_subst (z := 4) (Or.inl (by omega)), termOk_subst (z := 5) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)),
    termOk_subst (z := 909) (Or.inr (by omega)), termOk_subst (z := 910) (Or.inr (by omega)), termOk_subst (z := 911) (Or.inr (by omega)),
    subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)), subL_subst (z := 2) (by omega) (Or.inl (by omega)),
    subL_subst (z := 3) (by omega) (Or.inl (by omega)), subL_subst (z := 4) (by omega) (Or.inl (by omega)), subL_subst (z := 5) (by omega) (Or.inl (by omega)),
    subL_subst (z := 906) (by omega) (Or.inr (by omega)), subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    subL_subst (z := 909) (by omega) (Or.inr (by omega)), subL_subst (z := 910) (by omega) (Or.inr (by omega)), subL_subst (z := 911) (by omega) (Or.inr (by omega)),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)),
    instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)), instT_subst (z := 5) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)),
    instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)), instT_subst (z := 911) (Or.inr (by omega)),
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
    term_subst_of_not_free vs' 907 t (termBelow_not_mem hvs' (by omega)), term_subst_of_not_free vs' 908 x (termBelow_not_mem hvs' (by omega)),
    term_subst_of_not_free vs' 909 n (termBelow_not_mem hvs' (by omega)), term_subst_of_not_free vs' 910 vs (termBelow_not_mem hvs' (by omega)),
    term_subst_of_not_free vs' 911 out (termBelow_not_mem hvs' (by omega)), term_subst_of_not_free t 908 x (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 909 n (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 910 vs (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 911 out (termBelow_not_mem ht (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 vs (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 910 vs (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 911 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free vs 911 out (termBelow_not_mem hvs (by omega))] at h
  exact impE (impE (impE h hok) hsub) hi


end PAKit.Buchholz
