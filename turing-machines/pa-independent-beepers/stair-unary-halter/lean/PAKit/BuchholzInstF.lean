import PAKit.BuchholzInstT

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Peel


/-- `InstF x n A out`: substitute numeral `n` for free occurrences of `x` in NNF formula `A`, eagerly folding atoms. -/
def instFBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) trueF trueF)))))
  (.or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) falseF falseF)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (eqF (.var hv2) (.var hv3)) (.var hv6))))
        (.and (.pure (FoldEq (.var hv4) (.var hv5) (.var hv6)))
        (.and (.pure (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.pure (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (neqF (.var hv2) (.var hv3)) (.var hv6))))
        (.and (.pure (FoldNeq (.var hv4) (.var hv5) (.var hv6)))
        (.and (.pure (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.pure (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (ltF (.var hv2) (.var hv3)) (.var hv6))))
        (.and (.pure (FoldLt (.var hv4) (.var hv5) (.var hv6)))
        (.and (.pure (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.pure (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (geF (.var hv2) (.var hv3)) (.var hv6))))
        (.and (.pure (FoldGe (.var hv4) (.var hv5) (.var hv6)))
        (.and (.pure (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.pure (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (andF (.var hv2) (.var hv3)) (andF (.var hv4) (.var hv5)))))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (orF (.var hv2) (.var hv3)) (orF (.var hv4) (.var hv5)))))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (allF (.var hv0) (.var hv2)) (allF (.var hv0) (.var hv2))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (allF (.var hv2) (.var hv3)) (allF (.var hv2) (.var hv4)))))
        (.and (.pure (.neg (.eq (.var hv2) (.var hv0)))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (exF (.var hv0) (.var hv2)) (exF (.var hv0) (.var hv2))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (exF (.var hv2) (.var hv3)) (exF (.var hv2) (.var hv4)))))
        (.and (.pure (.neg (.eq (.var hv2) (.var hv0)))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))))))))))))

theorem instFBody_valid : instFBody.Valid [] := by
  have hAt : ∀ k isLt negPol, HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6))))
        (.and (.pure (FoldBinR k isLt negPol (.var hv4) (.var hv5) (.var hv6)))
        (.and (.pure (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.pure (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))) := fun k isLt negPol =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_foldBinR k isLt negPol (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        ⟨valid_pure_horn instTBody_valid (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
         valid_pure_horn instTBody_valid (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hBin : ∀ k, HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5))))))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩
  have hQEq : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv0) (.var hv2))) (tagT k (pairT (.var hv0) (.var hv2))))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
        (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
        (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))))⟩⟩⟩
  have hQNe : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv2) (.var hv4))))))
      (.and (.pure (.neg (.eq (.var hv2) (.var hv0)))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4)))))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
        valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩
  exact ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 valid_term_zero) (valid_term_tag 0 valid_term_zero))⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 valid_term_zero) (valid_term_tag 1 valid_term_zero))⟩⟩,
    ⟨hAt 2 false false, ⟨hAt 3 false true, ⟨hAt 4 true false, ⟨hAt 5 true true, ⟨hBin 6, ⟨hBin 7, ⟨hQEq 8, ⟨hQNe 8, ⟨hQEq 9, hQNe 9⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def InstF (x n a out : Term) : Form := hornDerivable instFBody (pair4T x n a out)

theorem instF_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (x n a out s : Term) :
    (InstF x n a out).subst z s = InstF (x.subst z s) (n.subst z s) (a.subst z s) (out.subst z s) := by
  simp only [InstF, horn_subst instFBody_valid hz, Code.pairT_subst]
theorem instF_boundIn (x n a out : Term) : AllBoundIn 800 906 (InstF x n a out) := hornDerivable_boundIn instFBody_valid _
theorem instF_congr {Γ : List Form} {x1 n1 a1 o1 x2 n2 a2 o2 : Term}
    (hx1 : TermBelow 800 x1) (hn1 : TermBelow 800 n1) (ha1 : TermBelow 800 a1) (ho1 : TermBelow 800 o1)
    (hx2 : TermBelow 800 x2) (hn2 : TermBelow 800 n2) (ha2 : TermBelow 800 a2) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (.eq x1 x2)) (h2 : Prov Γ (.eq n1 n2)) (h3 : Prov Γ (.eq a1 a2)) (h4 : Prov Γ (.eq o1 o2))
    (h : Prov Γ (InstF x1 n1 a1 o1)) : Prov Γ (InstF x2 n2 a2 o2) :=
  hornDerivable_congr instFBody_valid (termBelow_pair4T hx1 hn1 ha1 ho1) (termBelow_pair4T hx2 hn2 ha2 ho2) (pair4_congr h1 h2 h3 h4) h

theorem instF_eval_subst (u : Term) :
    (instFBody.eval (hornDerivable instFBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.eq u (pair4T (.var hv0) (.var hv1) trueF trueF))))
    (.or (.ex hv0 (.ex hv1 (.eq u (pair4T (.var hv0) (.var hv1) falseF falseF))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq u (pair4T (.var hv0) (.var hv1) (eqF (.var hv2) (.var hv3)) (.var hv6)))
          (.and (FoldEq (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq u (pair4T (.var hv0) (.var hv1) (neqF (.var hv2) (.var hv3)) (.var hv6)))
          (.and (FoldNeq (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq u (pair4T (.var hv0) (.var hv1) (ltF (.var hv2) (.var hv3)) (.var hv6)))
          (.and (FoldLt (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq u (pair4T (.var hv0) (.var hv1) (geF (.var hv2) (.var hv3)) (.var hv6)))
          (.and (FoldGe (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.var hv0) (.var hv1) (andF (.var hv2) (.var hv3)) (andF (.var hv4) (.var hv5))))
          (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.var hv0) (.var hv1) (orF (.var hv2) (.var hv3)) (orF (.var hv4) (.var hv5))))
          (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq u (pair4T (.var hv0) (.var hv1) (allF (.var hv0) (.var hv2)) (allF (.var hv0) (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pair4T (.var hv0) (.var hv1) (allF (.var hv2) (.var hv3)) (allF (.var hv2) (.var hv4))))
          (.and (.neg (.eq (.var hv2) (.var hv0))) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4)))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq u (pair4T (.var hv0) (.var hv1) (exF (.var hv0) (.var hv2)) (exF (.var hv0) (.var hv2)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq u (pair4T (.var hv0) (.var hv1) (exF (.var hv2) (.var hv3)) (exF (.var hv2) (.var hv4))))
          (.and (.neg (.eq (.var hv2) (.var hv0))) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold instFBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    form_subst_ex_ne (show hv6 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst,
    foldBinR_subst (z := hornV) (by omega) (by omega), instT_subst (z := hornV) (Or.inl (by omega)),
    horn_subst instFBody_valid (x := hornV) (Or.inl (by omega)), InstF, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega, show hv6 ≠ hornV by omega]

theorem instF_true {Γ : List Form} {x n : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) :
    Prov Γ (InstF x n trueF trueF) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_trueF 800) (termBelow_trueF 800)) ?_
  rw [instF_eval_subst]; refine orIL ?_
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega))]
  refine exI_b hv1 n _ (allBoundIn_eq _ _ _ _) hn ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega))]
  exact eqRefl _

theorem instF_false {Γ : List Form} {x n : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) :
    Prov Γ (InstF x n falseF falseF) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_falseF 800) (termBelow_falseF 800)) ?_
  rw [instF_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega))]
  refine exI_b hv1 n _ (allBoundIn_eq _ _ _ _) hn ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega))]
  exact eqRefl _

private theorem instF_atom_mk {Γ : List Form} (k : Nat) (isLt negPol : Bool) {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldBinR k isLt negPol a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (pair4T x n (tagT k (pairT a b)) out)
      (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
      (.and (FoldBinR k isLt negPol (.var hv4) (.var hv5) (.var hv6))
      (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_ex_ne (show hv6 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinR_subst (z := hv0) (by omega) (by omega), instT_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega, show hv6 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv0 x (termBelow_not_mem ho (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _))))))))) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega), form_subst_ex_ne (show hv6 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinR_subst (z := hv1) (by omega) (by omega), instT_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega, show hv6 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv1 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 n (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv1 n (termBelow_not_mem ho (by omega))]
  refine exI_b hv2 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))))))) ha ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega), form_subst_ex_ne (show hv6 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinR_subst (z := hv2) (by omega) (by omega), instT_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv6 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv2 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv2 a (termBelow_not_mem ho (by omega))]
  refine exI_b hv3 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _))))))) hb ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega), form_subst_ex_ne (show hv6 ≠ hv3 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinR_subst (z := hv3) (by omega) (by omega), instT_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv6 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv3 b (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv3 b (termBelow_not_mem ho (by omega))]
  refine exI_b hv4 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))))) ha' ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_ex_ne (show hv6 ≠ hv4 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinR_subst (z := hv4) (by omega) (by omega), instT_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv5 ≠ hv4 by omega, show hv6 ≠ hv4 by omega,
    term_subst_of_not_free x hv4 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv4 a' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv4 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv4 a' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv4 a' (termBelow_not_mem ho (by omega))]
  refine exI_b hv5 b' _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _))))) hb' ?_
  simp only [form_subst_ex_ne (show hv6 ≠ hv5 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldBinR_subst (z := hv5) (by omega) (by omega), instT_subst (z := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv6 ≠ hv5 by omega,
    term_subst_of_not_free x hv5 b' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv5 b' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv5 b' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv5 b' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv5 b' (termBelow_not_mem ha' (by omega)), term_subst_of_not_free out hv5 b' (termBelow_not_mem ho (by omega))]
  refine exI_b hv6 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (instT_boundIn _ _ _ _)))) ho ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinR_subst (z := hv6) (by omega) (by omega), instT_subst (z := hv6) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv6 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv6 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv6 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv6 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv6 out (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv6 out (termBelow_not_mem hb' (by omega)),
    term_subst_of_not_free out hv6 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) (andI hf (andI h1 h2))

theorem instF_eq {Γ : List Form} {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldEq a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) : Prov Γ (InstF x n (eqF a b) out) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_eqF ha hb) ho) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIL (instF_atom_mk 2 false false hx hn ha hb ha' hb' ho hf h1 h2)))

theorem instF_neq {Γ : List Form} {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldNeq a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) : Prov Γ (InstF x n (neqF a b) out) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_neqF ha hb) ho) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIL (instF_atom_mk 3 false true hx hn ha hb ha' hb' ho hf h1 h2))))

theorem instF_lt {Γ : List Form} {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldLt a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) : Prov Γ (InstF x n (ltF a b) out) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_ltF ha hb) ho) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (instF_atom_mk 4 true false hx hn ha hb ha' hb' ho hf h1 h2)))))

theorem instF_ge {Γ : List Form} {x n a b a' b' out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldGe a' b' out)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) : Prov Γ (InstF x n (geF a b) out) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_geF ha hb) ho) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIL (instF_atom_mk 5 true true hx hn ha hb ha' hb' ho hf h1 h2))))))

private theorem instF_bin_mk {Γ : List Form} (k : Nat) {x n a b a' b' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (InstF x n a a')) (h2 : Prov Γ (InstF x n b b')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (pair4T x n (tagT k (pairT a b)) (tagT k (pairT a' b')))
      (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
      (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (instF_boundIn _ _ _ _)))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv0 x (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv0 x (termBelow_not_mem hb' (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (instF_boundIn _ _ _ _))))))) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv1 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 n (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv1 n (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv1 n (termBelow_not_mem hb' (by omega))]
  refine exI_b hv2 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (instF_boundIn _ _ _ _)))))) ha ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv2 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv2 a (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv2 a (termBelow_not_mem hb' (by omega))]
  refine exI_b hv3 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (instF_boundIn _ _ _ _))))) hb ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv3 b (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv3 b (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv3 b (termBelow_not_mem hb' (by omega))]
  refine exI_b hv4 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (instF_boundIn _ _ _ _)))) ha' ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    instF_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv5 ≠ hv4 by omega,
    term_subst_of_not_free x hv4 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv4 a' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv4 a' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv4 a' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv4 a' (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv4 a' (termBelow_not_mem hb' (by omega))]
  refine exI_b hv5 b' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (instF_boundIn _ _ _ _))) hb' ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv5 b' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv5 b' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv5 b' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv5 b' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' hv5 b' (termBelow_not_mem ha' (by omega)), term_subst_of_not_free b' hv5 b' (termBelow_not_mem hb' (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem instF_and {Γ : List Form} {x n a b a' b' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (InstF x n a a')) (h2 : Prov Γ (InstF x n b b')) : Prov Γ (InstF x n (andF a b) (andF a' b')) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_andF ha hb) (termBelow_andF ha' hb')) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIL (instF_bin_mk 6 hx hn ha hb ha' hb' h1 h2)))))))

theorem instF_or {Γ : List Form} {x n a b a' b' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (h1 : Prov Γ (InstF x n a a')) (h2 : Prov Γ (InstF x n b b')) : Prov Γ (InstF x n (orF a b) (orF a' b')) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_orF ha hb) (termBelow_orF ha' hb')) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (instF_bin_mk 7 hx hn ha hb ha' hb' h1 h2))))))))

private theorem instF_q_eq_mk {Γ : List Form} (k : Nat) {x n a : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.eq (pair4T x n (tagT k (pairT x a)) (tagT k (pairT x a)))
      (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv0) (.var hv2))) (tagT k (pairT (.var hv0) (.var hv2)))))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv1 n (termBelow_not_mem ha (by omega))]
  refine exI_b hv2 a _ (allBoundIn_eq _ _ _ _) ha ?_
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv2 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega))]
  exact eqRefl _

private theorem instF_q_ne_mk {Γ : List Form} (k : Nat) {x n y a a' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hy : TermBelow 800 y) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (hne : Prov Γ (.neg (.eq y x))) (hi : Prov Γ (InstF x n a a')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pair4T x n (tagT k (pairT y a)) (tagT k (pairT y a')))
      (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv2) (.var hv4)))))
      (.and (.neg (.eq (.var hv2) (.var hv0))) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (instF_boundIn _ _ _ _))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv0 x (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv0 x (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv0 x (termBelow_not_mem ha' (by omega))]
  refine exI_b hv1 n _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (instF_boundIn _ _ _ _)))))) hn ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv1 n (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv1 n (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv1 n (termBelow_not_mem ha' (by omega))]
  refine exI_b hv2 y _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (instF_boundIn _ _ _ _))))) hy ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_and, Form.subst,
    tagT_subst, Code.pairT_subst, instF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 y (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv2 y (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv2 y (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv2 y (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv2 y (termBelow_not_mem ha' (by omega))]
  refine exI_b hv3 a _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (instF_boundIn _ _ _ _)))) ha ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    instF_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv3 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv3 a (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv3 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv3 a (termBelow_not_mem ha' (by omega))]
  refine exI_b hv4 a' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (instF_boundIn _ _ _ _))) ha' ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv4 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free n hv4 a' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free y hv4 a' (termBelow_not_mem hy (by omega)), term_subst_of_not_free a hv4 a' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a' hv4 a' (termBelow_not_mem ha' (by omega))]
  exact andI (eqRefl _) (andI hne hi)

theorem instF_all_eq {Γ : List Form} {x n a : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) :
    Prov Γ (InstF x n (allF x a) (allF x a)) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_allF hx ha) (termBelow_allF hx ha)) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (instF_q_eq_mk 8 hx hn ha)))))))))

theorem instF_all_ne {Γ : List Form} {x n y a a' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hy : TermBelow 800 y) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (hne : Prov Γ (.neg (.eq y x))) (hi : Prov Γ (InstF x n a a')) : Prov Γ (InstF x n (allF y a) (allF y a')) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_allF hy ha) (termBelow_allF hy ha')) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (instF_q_ne_mk 8 hx hn hy ha ha' hne hi))))))))))

theorem instF_ex_eq {Γ : List Form} {x n a : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) :
    Prov Γ (InstF x n (exF x a) (exF x a)) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_exF hx ha) (termBelow_exF hx ha)) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIL (instF_q_eq_mk 9 hx hn ha)))))))))))

theorem instF_ex_ne {Γ : List Form} {x n y a a' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hy : TermBelow 800 y) (ha : TermBelow 800 a) (ha' : TermBelow 800 a')
    (hne : Prov Γ (.neg (.eq y x))) (hi : Prov Γ (InstF x n a a')) : Prov Γ (InstF x n (exF y a) (exF y a')) := by
  refine horn_intro instFBody_valid (termBelow_pair4T hx hn (termBelow_exF hy ha) (termBelow_exF hy ha')) ?_
  rw [instF_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (orIR (instF_q_ne_mk 9 hx hn hy ha ha' hne hi)))))))))))

/-! ### Clean Generic Inversion Lemmas for `InstF` -/

private theorem instF_d2 {Γ : List Form} {k1 k2 : Nat} {x n u o w1 w2 : Term} {g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 w1) w2))) :: Γ) g :=
  exE2_high_head hv0 hv1 (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj assumeHead))))

private theorem instF_d3 {Γ : List Form} {k1 k2 : Nat} {x n u o w1 w2 : Term} {g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 w1) w2)))) :: Γ) g :=
  exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj assumeHead))))

private theorem instF_d5 {Γ : List Form} {k1 k2 : Nat} {x n u o w1 w2 : Term} {r g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 w1) w2)) r))))) :: Γ) g :=
  exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj (andEL assumeHead)))))

private theorem instF_d6 {Γ : List Form} {k1 k2 : Nat} {x n u o w1 w2 : Term} {r g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 w1) w2)) r)))))) :: Γ) g :=
  exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj (andEL assumeHead)))))

private theorem instF_d7 {Γ : List Form} {k1 k2 : Nat} {x n u o w1 w2 : Term} {r g : Form}
    (hne : k1 ≠ k2) (hΓ : CtxFreeBelow 800 Γ) (hg : AllFreeBelow 800 g) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (pair4T x n (tagT k1 u) o) (pair4T (.var hv0) (.var hv1) (tagT k2 w1) w2)) r))))))) :: Γ) g :=
  exE7_high_head hv0 hv1 hv2 hv3 hv4 hv5 hv6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hΓ hg (tag_contra hne (andER (andEL (pair4_inj (andEL assumeHead)))))

theorem instF_const_inv {Γ : List Form} (k : Nat) (hk : k = 0 ∨ k = 1) {x n out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstF x n (tagT k .zero) out)) : Prov Γ (.eq out (tagT k .zero)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (InstF (.var 0) (.var 1) (tagT k .zero) (.var 2)) (.eq (.var 2) (tagT k .zero)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hG8 : AllFreeBelow 800 (.eq (.var 2) (tagT k .zero)) := allFreeBelow_eq (tbV8 2) (termBelow_tagT k (termBelow_zero 800))
    refine horn_elim_head instFBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_zero 800)) (tbV8 2)) ?_
    rw [instF_eval_subst]
    rcases hk with rfl | rfl
    · refine orE12_head (exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hG8 (andER (pair4_inj assumeHead)))
        (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
    · refine orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hG8 (andER (pair4_inj assumeHead)))
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
  have h := inst012 (Γ := Γ) hClosed (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) hx hn ho
  simp only [Form.subst, tagT_subst,
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 908 out (termBelow_not_mem hn (by omega))] at h
  exact impE h hi

theorem instF_atom_inv {Γ : List Form} (k : Nat) (isLt negPol : Bool)
    (hk : (k = 2 ∧ isLt = false ∧ negPol = false) ∨ (k = 3 ∧ isLt = false ∧ negPol = true) ∨ (k = 4 ∧ isLt = true ∧ negPol = false) ∨ (k = 5 ∧ isLt = true ∧ negPol = true))
    {x n a b out : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstF x n (tagT k (pairT a b)) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (InstT x n a (.var fb2)) (.and (InstT x n b (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) out))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (InstF (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))
      (.ex fb2 (.ex fb3 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstT (.var 0) (.var 1) (.var 3) (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) (.var 4)))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI ?_)))))
    have hG5 : AllFreeBelow 5 (.ex fb2 (.ex fb3 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstT (.var 0) (.var 1) (.var 3) (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) (.var 4)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
        rcases hz.1 with h1 | h2 | h3
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 3) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
        · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 4) z h3 with h | h | h
          · simp [Term.vars] at h; exact Or.inl h
          · simp [Term.vars] at h; exact absurd h hz.2
          · simp [Term.vars] at h; exact Or.inr (by omega)
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG5
    have hEv : AllFreeBelow 5 ((instFBody.eval (hornDerivable instFBody)).subst hornV (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))) :=
      allFreeBelow_horn_eval instFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
        (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) (termBelow_var (x := 4) (by omega)))
    refine horn_elim_head instFBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_pairT (tbV8 2) (tbV8 3))) (tbV8 4)) ?_
    rw [instF_eval_subst] at hEv ⊢
    have hLive : AllFreeBelow 5 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
        (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4)) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
        (.and (FoldBinR k isLt negPol (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
          (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4)) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
          (.and (FoldBinR k isLt negPol (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))]
        (.ex fb2 (.ex fb3 (.and (InstT (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstT (.var 0) (.var 1) (.var 3) (.var fb3)) (FoldBinR k isLt negPol (.var fb2) (.var fb3) (.var 4)))))) := fun hEvL => by
      refine exE7_700_head hv0 hv1 hv2 hv3 hv4 hv5 hv6 10 11 12 13 14 15 16 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)))))
        (ctxFreeBelow_nil 5) hG5 hEvL fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
        foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega), foldBinR_subst (z := hv6) (by omega) (by omega),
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
      refine exI_b fb2 (.var 14) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))) (tbV8 14) ?_
      simp only [form_subst_ex_ne (show fb3 ≠ fb2 by omega), form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), foldBinR_subst (z := fb2) (by omega) (by omega),
        Term.subst, ↓reduceIte, show fb3 ≠ fb2 by omega, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (4 : Nat) ≠ fb2 by omega]
      refine exI_b fb3 (.var 15) _ (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))) (tbV8 15) ?_
      simp only [form_subst_and, instT_subst (z := fb3) (Or.inl (by omega)), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (4 : Nat) ≠ fb3 by omega, show (14 : Nat) ≠ fb3 by omega]
      exact andI
        (instT_congr (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 14) (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 14)
          (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))) (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
          (eqSymm (pair_injL (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _) (andEL (andER (andER assumeHead))))
        (andI
          (instT_congr (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 15) (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 15)
            (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))) (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
            (eqSymm (pair_injR (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _) (andER (andER (andER assumeHead))))
          (foldBinR_congr k isLt negPol (tbV8 14) (tbV8 15) (tbV8 16) (tbV8 14) (tbV8 15) (tbV8 4)
            (eqRefl _) (eqRefl _) (eqSymm (andER (pair4_inj (andEL assumeHead)))) (andEL (andER assumeHead))))
    rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv))))
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))))
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))))))
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
  have h := inst01234 (Γ := Γ) hClosed (allBoundIn_imp (instF_boundIn _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))))))
    hx hn ha hb ho
  simp only [Form.subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega), form_subst_ex_ne (show fb2 ≠ 4 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega), form_subst_ex_ne (show fb2 ≠ 910 by omega),
    form_subst_ex_ne (show fb3 ≠ 0 by omega), form_subst_ex_ne (show fb3 ≠ 1 by omega), form_subst_ex_ne (show fb3 ≠ 2 by omega), form_subst_ex_ne (show fb3 ≠ 3 by omega), form_subst_ex_ne (show fb3 ≠ 4 by omega),
    form_subst_ex_ne (show fb3 ≠ 906 by omega), form_subst_ex_ne (show fb3 ≠ 907 by omega), form_subst_ex_ne (show fb3 ≠ 908 by omega), form_subst_ex_ne (show fb3 ≠ 909 by omega), form_subst_ex_ne (show fb3 ≠ 910 by omega),
    form_subst_and, tagT_subst, Code.pairT_subst,
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)), instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)),
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega), foldBinR_subst (z := 3) (by omega) (by omega), foldBinR_subst (z := 4) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega), foldBinR_subst (z := 909) (by omega) (by omega), foldBinR_subst (z := 910) (by omega) (by omega),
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

theorem instF_bin_inv {Γ : List Form} (k : Nat) (hk : k = 6 ∨ k = 7)
    {x n a b out : Term} (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstF x n (tagT k (pairT a b)) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (InstF x n a (.var fb2)) (.and (InstF x n b (.var fb3)) (.eq out (tagT k (pairT (.var fb2) (.var fb3)))))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (InstF (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))
      (.ex fb2 (.ex fb3 (.and (InstF (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstF (.var 0) (.var 1) (.var 3) (.var fb3)) (.eq (.var 4) (tagT k (pairT (.var fb2) (.var fb3)))))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI ?_)))))
    have hG5 : AllFreeBelow 5 (.ex fb2 (.ex fb3 (.and (InstF (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstF (.var 0) (.var 1) (.var 3) (.var fb3)) (.eq (.var 4) (tagT k (pairT (.var fb2) (.var fb3)))))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz.1 with h1 | h2 | rfl | rfl | rfl
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 3) (.var fb3) z).mp (hornDerivable_freeVars instFBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
        · exact Or.inr (by omega)
        · exact Or.inl rfl
        · exact absurd rfl hz.2
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG5
    have hEv : AllFreeBelow 5 ((instFBody.eval (hornDerivable instFBody)).subst hornV (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))) :=
      allFreeBelow_horn_eval instFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
        (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) (termBelow_var (x := 4) (by omega)))
    refine horn_elim_head instFBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_pairT (tbV8 2) (tbV8 3))) (tbV8 4)) ?_
    rw [instF_eval_subst] at hEv ⊢
    have hLive : AllFreeBelow 5 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4)) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
        (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
          (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4)) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
          (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))]
        (.ex fb2 (.ex fb3 (.and (InstF (.var 0) (.var 1) (.var 2) (.var fb2)) (.and (InstF (.var 0) (.var 1) (.var 3) (.var fb3)) (.eq (.var 4) (tagT k (pairT (.var fb2) (.var fb3)))))))) := fun hEvL => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _))))
        (ctxFreeBelow_nil 5) hG5 hEvL fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := hv0) (Or.inl (by omega)), instF_subst (z := hv1) (Or.inl (by omega)), instF_subst (z := hv2) (Or.inl (by omega)),
        instF_subst (z := hv3) (Or.inl (by omega)), instF_subst (z := hv4) (Or.inl (by omega)), instF_subst (z := hv5) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega, show (0 : Nat) ≠ hv5 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega, show (2 : Nat) ≠ hv5 by omega,
        show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv4 by omega, show (3 : Nat) ≠ hv5 by omega,
        show (4 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv1 by omega, show (4 : Nat) ≠ hv2 by omega, show (4 : Nat) ≠ hv3 by omega, show (4 : Nat) ≠ hv4 by omega, show (4 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega]
      refine exI_b fb2 (.var 14) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))) (tbV8 14) ?_
      simp only [form_subst_ex_ne (show fb3 ≠ fb2 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show fb3 ≠ fb2 by omega, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (4 : Nat) ≠ fb2 by omega]
      refine exI_b fb3 (.var 15) _ (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) (tbV8 15) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (4 : Nat) ≠ fb3 by omega, show (14 : Nat) ≠ fb3 by omega]
      exact andI
        (instF_congr (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 14) (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 14)
          (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))) (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
          (eqSymm (pair_injL (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _) (andEL (andER assumeHead)))
        (andI
          (instF_congr (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 15) (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 15)
            (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))) (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
            (eqSymm (pair_injR (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _) (andER (andER assumeHead)))
          (andER (pair4_inj (andEL assumeHead))))
    rcases hk with rfl | rfl
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))))
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))))))))
        (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
  have h := inst01234 (Γ := Γ) hClosed (allBoundIn_imp (instF_boundIn _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))))))
    hx hn ha hb ho
  simp only [Form.subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega), form_subst_ex_ne (show fb2 ≠ 4 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega), form_subst_ex_ne (show fb2 ≠ 910 by omega),
    form_subst_ex_ne (show fb3 ≠ 0 by omega), form_subst_ex_ne (show fb3 ≠ 1 by omega), form_subst_ex_ne (show fb3 ≠ 2 by omega), form_subst_ex_ne (show fb3 ≠ 3 by omega), form_subst_ex_ne (show fb3 ≠ 4 by omega),
    form_subst_ex_ne (show fb3 ≠ 906 by omega), form_subst_ex_ne (show fb3 ≠ 907 by omega), form_subst_ex_ne (show fb3 ≠ 908 by omega), form_subst_ex_ne (show fb3 ≠ 909 by omega), form_subst_ex_ne (show fb3 ≠ 910 by omega),
    form_subst_and, tagT_subst, Code.pairT_subst,
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)), instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)),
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

theorem instF_q_eq_inv {Γ : List Form} (k : Nat) (hk : k = 8 ∨ k = 9) {x n a out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (hi : Prov Γ (InstF x n (tagT k (pairT x a)) out)) : Prov Γ (.eq out (tagT k (pairT x a))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (InstF (.var 0) (.var 1) (tagT k (pairT (.var 0) (.var 2))) (.var 3)) (.eq (.var 3) (tagT k (pairT (.var 0) (.var 2))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hG8 : AllFreeBelow 800 (.eq (.var 3) (tagT k (pairT (.var 0) (.var 2)))) := allFreeBelow_eq (tbV8 3) (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 2)))
    refine horn_elim_head instFBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 2))) (tbV8 3)) ?_
    rw [instF_eval_subst]
    have hEqBr : Prov [.ex hv0 (.ex hv1 (.ex hv2 (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 0) (.var 2))) (.var 3))
        (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv0) (.var hv2))) (tagT k (pairT (.var hv0) (.var hv2)))))))] (.eq (.var 3) (tagT k (pairT (.var 0) (.var 2)))) :=
      exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hG8
        (eqTrans (andER (pair4_inj assumeHead)) (eqSymm (andER (andEL (pair4_inj assumeHead)))))
    have hNeBr : Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 0) (.var 2))) (.var 3))
        (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv2) (.var hv4)))))
        (.and (.neg (.eq (.var hv2) (.var hv0))) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))] (.eq (.var 3) (tagT k (pairT (.var 0) (.var 2)))) :=
      exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hG8
        (botE (negE (andEL (andER assumeHead))
          (eqTrans (eqSymm (pair_injL (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (andEL (andEL (andEL (pair4_inj (andEL assumeHead))))))))
    rcases hk with rfl | rfl
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) hEqBr hNeBr
        (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8)
    · exact orE12_head (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d2 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d7 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
        (instF_d3 (by omega) (ctxFreeBelow_nil 800) hG8) (instF_d5 (by omega) (ctxFreeBelow_nil 800) hG8) hEqBr hNeBr
  have h := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) hx hn ha ho
  simp only [Form.subst, tagT_subst, Code.pairT_subst,
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)), instF_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 908 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 909 out (termBelow_not_mem hn (by omega)), term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega))] at h
  exact impE h hi

theorem instF_q_ne_inv {Γ : List Form} (k : Nat) (hk : k = 8 ∨ k = 9) {x n y a out : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hy : TermBelow 800 y) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (hne : Prov Γ (.neg (.eq y x))) (hi : Prov Γ (InstF x n (tagT k (pairT y a)) out)) :
    Prov Γ (.ex fb2 (.and (InstF x n a (.var fb2)) (.eq out (tagT k (pairT y (.var fb2)))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (.neg (.eq (.var 2) (.var 0)))
      (.imp (InstF (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))
        (.ex fb2 (.and (InstF (.var 0) (.var 1) (.var 3) (.var fb2)) (.eq (.var 4) (tagT k (pairT (.var 2) (.var fb2))))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
    have hΓ5 : CtxFreeBelow 5 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 0) (by omega)))) (ctxFreeBelow_nil 5)
    have hC8 : CtxFreeBelow 800 _ := ctxFreeBelow_mono (by omega) hΓ5
    have hG5 : AllFreeBelow 5 (.ex fb2 (.and (InstF (.var 0) (.var 1) (.var 3) (.var fb2)) (.eq (.var 4) (tagT k (pairT (.var 2) (.var fb2)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
        rcases hz with h1 | rfl | rfl | rfl
        · have h := (pair4T_vars (.var 0) (.var 1) (.var 3) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG5
    have hEv : AllFreeBelow 5 ((instFBody.eval (hornDerivable instFBody)).subst hornV (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))) :=
      allFreeBelow_horn_eval instFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
        (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)))) (termBelow_var (x := 4) (by omega)))
    refine horn_elim_head instFBody_valid (termBelow_pair4T (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_pairT (tbV8 2) (tbV8 3))) (tbV8 4)) ?_
    rw [instF_eval_subst] at hEv ⊢
    have hEqBr : Prov [.ex hv0 (.ex hv1 (.ex hv2 (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))
        (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv0) (.var hv2))) (tagT k (pairT (.var hv0) (.var hv2))))))),
        .neg (.eq (.var 2) (.var 0))] (.ex fb2 (.and (InstF (.var 0) (.var 1) (.var 3) (.var fb2)) (.eq (.var 4) (tagT k (pairT (.var 2) (.var fb2)))))) :=
      exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hC8 hG8
        (botE (negE (weakHead assumeHead) (eqTrans (pair_injL (tag_inj (andER (andEL (pair4_inj assumeHead))))) (eqSymm (andEL (andEL (andEL (pair4_inj assumeHead))))))))
    have hNeBr : AllFreeBelow 5 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))
        (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv2) (.var hv4)))))
        (.and (.neg (.eq (.var hv2) (.var hv0))) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pair4T (.var 0) (.var 1) (tagT k (pairT (.var 2) (.var 3))) (.var 4))
          (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv2) (.var hv4)))))
          (.and (.neg (.eq (.var hv2) (.var hv0))) (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4)))))))),
          .neg (.eq (.var 2) (.var 0))] (.ex fb2 (.and (InstF (.var 0) (.var 1) (.var 3) (.var fb2)) (.eq (.var 4) (tagT k (pairT (.var 2) (.var fb2)))))) := fun hEvL => by
      refine exE5_low_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (instF_boundIn _ _ _ _))) hΓ5 hG5 hEvL ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := hv0) (Or.inl (by omega)), instF_subst (z := hv1) (Or.inl (by omega)), instF_subst (z := hv2) (Or.inl (by omega)),
        instF_subst (z := hv3) (Or.inl (by omega)), instF_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega,
        show (3 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv4 by omega,
        show (4 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv1 by omega, show (4 : Nat) ≠ hv2 by omega, show (4 : Nat) ≠ hv3 by omega, show (4 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega]
      refine exI_b fb2 (.var 14) _ (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) (tbV8 14) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (4 : Nat) ≠ fb2 by omega]
      exact andI
        (instF_congr (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 14) (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 14)
          (eqSymm (andEL (andEL (andEL (pair4_inj (andEL assumeHead)))))) (eqSymm (andER (andEL (andEL (pair4_inj (andEL assumeHead))))))
          (eqSymm (pair_injR (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _) (andER (andER assumeHead)))
        (eqTrans (andER (pair4_inj (andEL assumeHead)))
          (tag_congr k (pair_congr (eqSymm (pair_injL (tag_inj (andER (andEL (pair4_inj (andEL assumeHead))))))) (eqRefl _))))
    rcases hk with rfl | rfl
    · exact orE12_head (instF_d2 (by omega) hC8 hG8) (instF_d2 (by omega) hC8 hG8)
        (instF_d7 (by omega) hC8 hG8) (instF_d7 (by omega) hC8 hG8) (instF_d7 (by omega) hC8 hG8) (instF_d7 (by omega) hC8 hG8)
        (instF_d6 (by omega) hC8 hG8) (instF_d6 (by omega) hC8 hG8) hEqBr
        (hNeBr (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))))))))))
        (instF_d3 (by omega) hC8 hG8) (instF_d5 (by omega) hC8 hG8)
    · exact orE12_head (instF_d2 (by omega) hC8 hG8) (instF_d2 (by omega) hC8 hG8)
        (instF_d7 (by omega) hC8 hG8) (instF_d7 (by omega) hC8 hG8) (instF_d7 (by omega) hC8 hG8) (instF_d7 (by omega) hC8 hG8)
        (instF_d6 (by omega) hC8 hG8) (instF_d6 (by omega) hC8 hG8) (instF_d3 (by omega) hC8 hG8) (instF_d5 (by omega) hC8 hG8) hEqBr
        (hNeBr (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))))))))
  have h := inst01234 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (instF_boundIn _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))))) hx hn hy ha ho
  simp only [Form.subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega), form_subst_ex_ne (show fb2 ≠ 4 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega), form_subst_ex_ne (show fb2 ≠ 910 by omega),
    form_subst_and, tagT_subst, Code.pairT_subst,
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)), instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega, show fb2 ≠ 4 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega, show fb2 ≠ 910 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free x 907 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 y (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 908 y (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 909 a (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 910 out (termBelow_not_mem hn (by omega)), term_subst_of_not_free y 909 a (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free y 910 out (termBelow_not_mem hy (by omega)), term_subst_of_not_free a 910 out (termBelow_not_mem ha (by omega))] at h
  exact impE (impE h hne) hi

/-! ### `InstF` Folding, Uniqueness, Totality, `FormOk`, `NegF`, and `RankF` Preservation -/

theorem instF_foldBinR {Γ : List Form} (k : Nat) (isLt negPol : Bool)
    (hk : (k = 2 ∧ isLt = false ∧ negPol = false) ∨ (k = 3 ∧ isLt = false ∧ negPol = true) ∨ (k = 4 ∧ isLt = true ∧ negPol = false) ∨ (k = 5 ∧ isLt = true ∧ negPol = true))
    {x n a b c a' b' c' : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (hc' : TermBelow 800 c')
    (hf : Prov Γ (FoldBinR k isLt negPol a b c)) (h1 : Prov Γ (InstT x n a a')) (h2 : Prov Γ (InstT x n b b')) (h3 : Prov Γ (InstF x n c c')) :
    Prov Γ (FoldBinR k isLt negPol a' b' c') := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
      (.imp (FoldBinR k isLt negPol (.var 2) (.var 3) (.var 4))
      (.imp (InstT (.var 0) (.var 1) (.var 2) (.var 5))
      (.imp (InstT (.var 0) (.var 1) (.var 3) (.var 6))
      (.imp (InstF (.var 0) (.var 1) (.var 4) (.var 7)) (FoldBinR k isLt negPol (.var 5) (.var 6) (.var 7)))))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _)
      (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (allI 7 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))))))
    have hΓ8 : CtxFreeBelow 8 _ :=
      ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 7) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 6) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 5) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega))) (ctxFreeBelow_nil 8))))
    refine orE (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · refine exE2_low_head fb0 fb1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
          (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _))
            (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))
        hΓ8 (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 5) (by omega)) (termBelow_var (x := 6) (by omega)) (termBelow_var (x := 7) (by omega)))
        (allFreeBelow_or_left (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)))) ?_
      simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
        show (2 : Nat) ≠ fb0 by omega, show (3 : Nat) ≠ fb0 by omega, show (4 : Nat) ≠ fb0 by omega,
        show (2 : Nat) ≠ fb1 by omega, show (3 : Nat) ≠ fb1 by omega, show (4 : Nat) ≠ fb1 by omega,
        show fb1 ≠ fb0 by omega, show (10 : Nat) ≠ fb1 by omega]
      refine orE (andER (andER assumeHead)) ?_ ?_
      · refine foldBinR_congr k isLt negPol (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (termBelow_polTrue 800 negPol) (tbV8 5) (tbV8 6) (tbV8 7)
          (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 5)
            (instT_congr (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 5) (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 10)) (tbV8 5)
              (eqRefl _) (eqRefl _) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (tbV8 11) (tbV8 6)
            (instT_congr (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 6) (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 11)) (tbV8 6)
              (eqRefl _) (eqRefl _) (andEL (andER (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))))
          ?_ (foldBinR_const_pos k isLt negPol (tbV8 10) (tbV8 11) (andEL assumeHead))
        cases negPol
        · exact eqSymm (instF_const_inv 0 (Or.inl rfl) (tbV8 0) (tbV8 1) (tbV8 7)
            (instF_congr (tbV8 0) (tbV8 1) (tbV8 4) (tbV8 7) (tbV8 0) (tbV8 1) (termBelow_trueF 800) (tbV8 7)
              (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead (weakHead assumeHead))))
        · exact eqSymm (instF_const_inv 1 (Or.inr rfl) (tbV8 0) (tbV8 1) (tbV8 7)
            (instF_congr (tbV8 0) (tbV8 1) (tbV8 4) (tbV8 7) (tbV8 0) (tbV8 1) (termBelow_falseF 800) (tbV8 7)
              (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead (weakHead assumeHead))))
      · refine foldBinR_congr k isLt negPol (termBelow_constF (tbV8 10)) (termBelow_constF (tbV8 11)) (termBelow_polFalse 800 negPol) (tbV8 5) (tbV8 6) (tbV8 7)
          (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 5)
            (instT_congr (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 5) (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 10)) (tbV8 5)
              (eqRefl _) (eqRefl _) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (eqSymm (instT_const_inv (tbV8 0) (tbV8 1) (tbV8 11) (tbV8 6)
            (instT_congr (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 6) (tbV8 0) (tbV8 1) (termBelow_constF (tbV8 11)) (tbV8 6)
              (eqRefl _) (eqRefl _) (andEL (andER (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))))
          ?_ (foldBinR_const_neg k isLt negPol (tbV8 10) (tbV8 11) (andEL assumeHead))
        cases negPol
        · exact eqSymm (instF_const_inv 1 (Or.inr rfl) (tbV8 0) (tbV8 1) (tbV8 7)
            (instF_congr (tbV8 0) (tbV8 1) (tbV8 4) (tbV8 7) (tbV8 0) (tbV8 1) (termBelow_falseF 800) (tbV8 7)
              (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead (weakHead assumeHead))))
        · exact eqSymm (instF_const_inv 0 (Or.inl rfl) (tbV8 0) (tbV8 1) (tbV8 7)
            (instF_congr (tbV8 0) (tbV8 1) (tbV8 4) (tbV8 7) (tbV8 0) (tbV8 1) (termBelow_trueF 800) (tbV8 7)
              (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead (weakHead assumeHead))))
    · refine exE2_low fb2 fb3 10 11 (instF_atom_inv k isLt negPol hk (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 7)
          (instF_congr (tbV8 0) (tbV8 1) (tbV8 4) (tbV8 7) (tbV8 0) (tbV8 1) (termBelow_tagT k (termBelow_pairT (tbV8 2) (tbV8 3))) (tbV8 7)
            (eqRefl _) (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
        (ctxFreeBelow_cons (allFreeBelow_or_right (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)))) hΓ8)
        (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 5) (by omega)) (termBelow_var (x := 6) (by omega)) (termBelow_var (x := 7) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 0) (.var 1) (.var 3) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 7) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (7 : Nat) ≠ fb2 by omega,
        show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (7 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega]
      exact foldBinR_congr k isLt negPol (tbV8 10) (tbV8 11) (tbV8 7) (tbV8 5) (tbV8 6) (tbV8 7)
        (instT_unique (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 5) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (instT_unique (tbV8 0) (tbV8 1) (tbV8 3) (tbV8 11) (tbV8 6) (andEL (andER assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
        (eqRefl _) (andER (andER assumeHead))
  have hi := inst01234567 (Γ := Γ) hClosed
    (allBoundIn_imp (foldBinR_boundIn k isLt negPol _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _)
      (allBoundIn_imp (instF_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))))) hx hn ha hb hc ha' hb' hc'
  simp only [Form.subst,
    foldBinR_subst (z := 0) (by omega) (by omega), foldBinR_subst (z := 1) (by omega) (by omega), foldBinR_subst (z := 2) (by omega) (by omega), foldBinR_subst (z := 3) (by omega) (by omega),
    foldBinR_subst (z := 4) (by omega) (by omega), foldBinR_subst (z := 5) (by omega) (by omega), foldBinR_subst (z := 6) (by omega) (by omega), foldBinR_subst (z := 7) (by omega) (by omega),
    foldBinR_subst (z := 906) (by omega) (by omega), foldBinR_subst (z := 907) (by omega) (by omega), foldBinR_subst (z := 908) (by omega) (by omega), foldBinR_subst (z := 909) (by omega) (by omega),
    foldBinR_subst (z := 910) (by omega) (by omega), foldBinR_subst (z := 911) (by omega) (by omega), foldBinR_subst (z := 912) (by omega) (by omega), foldBinR_subst (z := 913) (by omega) (by omega),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)),
    instT_subst (z := 4) (Or.inl (by omega)), instT_subst (z := 5) (Or.inl (by omega)), instT_subst (z := 6) (Or.inl (by omega)), instT_subst (z := 7) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)),
    instT_subst (z := 910) (Or.inr (by omega)), instT_subst (z := 911) (Or.inr (by omega)), instT_subst (z := 912) (Or.inr (by omega)), instT_subst (z := 913) (Or.inr (by omega)),
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)),
    instF_subst (z := 4) (Or.inl (by omega)), instF_subst (z := 5) (Or.inl (by omega)), instF_subst (z := 6) (Or.inl (by omega)), instF_subst (z := 7) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)), instF_subst (z := 909) (Or.inr (by omega)),
    instF_subst (z := 910) (Or.inr (by omega)), instF_subst (z := 911) (Or.inr (by omega)), instF_subst (z := 912) (Or.inr (by omega)), instF_subst (z := 913) (Or.inr (by omega)),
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

theorem instF_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (InstF (.var 0) (.var 1) (.var 2) (.var 3))
      (.imp (InstF (.var 0) (.var 1) (.var 2) (.var 4)) (.eq (.var 3) (.var 4))))))))) := by
  let Q : Form := .all 705 (.imp (InstF (.var 0) (.var 1) (.var 2) (.var 705)) (.eq (.var 3) (.var 705)))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h; omega; have := instF_boundIn (.var 0) (.var 1) (.var 2) (.var 705) 795 h; omega; exact h
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with hi | (rfl | rfl)
    · have h := (pair4T_vars (.var 0) (.var 1) (.var 2) (.var 705) z).mp (hornDerivable_freeVars instFBody_valid _ z hi)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ4AtEq : ∀ x n a o, TermBelow 700 x → TermBelow 700 n → TermBelow 700 a → TermBelow 700 o →
      Q4At Q x n a o = .all 705 (.imp (InstF x n a (.var 705)) (.eq o (.var 705))) := fun x n a o hx hn ha ho => by
    simp only [Q4At, Q, Form.subst,
      instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)),
      instF_subst (z := 700) (Or.inl (by omega)), instF_subst (z := 701) (Or.inl (by omega)), instF_subst (z := 702) (Or.inl (by omega)), instF_subst (z := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
      show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (700 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 3 by omega, show (702 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
      show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free x 701 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 702 a (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free x 703 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 702 a (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free n 703 o (termBelow_not_mem hn (by omega)), term_subst_of_not_free a 703 o (termBelow_not_mem ha (by omega))]
  have hUse : ∀ {Δ} {x n a o1 o2 : Term}, TermBelow 700 x → TermBelow 700 n → TermBelow 700 a → TermBelow 700 o1 → TermBelow 800 o2 →
      Prov Δ (.all 705 (.imp (InstF x n a (.var 705)) (.eq o1 (.var 705)))) → Prov Δ (InstF x n a o2) → Prov Δ (.eq o1 o2) := fun {Δ x n a o1 o2} hx hn ha ho1 ho2 hall hi => by
    have h := allE 705 o2 _ (safe_of_boundIn_below (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) ho2) hall
    simp only [Form.subst, instF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free x 705 o2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 705 o2 (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free a 705 o2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free o1 705 o2 (termBelow_not_mem ho1 (by omega))] at h
    exact impE h hi
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (InstF (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed instFBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval instFBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z →
        (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by
          rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb
          · have := p4_freeBelow1 hQ4 z ha.1; omega
          · simp [Term.vars] at hb; omega)]
    have hEvEq : ((instFBody.eval (fun u => .and (hornDerivable instFBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) trueF trueF))))
        (.or (.ex hv0 (.ex hv1 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) falseF falseF))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (eqF (.var hv2) (.var hv3)) (.var hv6)))
              (.and (FoldEq (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (neqF (.var hv2) (.var hv3)) (.var hv6)))
              (.and (FoldNeq (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (ltF (.var hv2) (.var hv3)) (.var hv6)))
              (.and (FoldLt (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (geF (.var hv2) (.var hv3)) (.var hv6)))
              (.and (FoldGe (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (andF (.var hv2) (.var hv3)) (andF (.var hv4) (.var hv5))))
              (.and (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                    (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (orF (.var hv2) (.var hv3)) (orF (.var hv4) (.var hv5))))
              (.and (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                    (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (allF (.var hv0) (.var hv2)) (allF (.var hv0) (.var hv2)))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (allF (.var hv2) (.var hv3)) (allF (.var hv2) (.var hv4))))
              (.and (.neg (.eq (.var hv2) (.var hv0))) (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (exF (.var hv0) (.var hv2)) (exF (.var hv0) (.var hv2)))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (exF (.var hv2) (.var hv3)) (exF (.var hv2) (.var hv4))))
              (.and (.neg (.eq (.var hv2) (.var hv0))) (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold instFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        form_subst_ex_ne (show hv6 ≠ hornV by omega), Form.subst, tagT_subst, Code.pairT_subst,
        foldBinR_subst (z := hornV) (by omega) (by omega), instT_subst (z := hornV) (Or.inl (by omega)),
        horn_subst instFBody_valid (x := hornV) (Or.inl (by omega)), InstF, hPAtSub (show hornV ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega, show hv6 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) :=
      allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hConstStep : ∀ (k : Nat) (hk : k = 0 ∨ k = 1),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k .zero) (tagT k .zero))))) →
        Prov [.ex hv0 (.ex hv1 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k .zero) (tagT k .zero))))] ((P4 Q).subst 0 (.var 1)) := fun k hk hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_zero 700)) (termBelow_tagT k (termBelow_zero 700)) assumeHead ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_zero 700)) (termBelow_tagT k (termBelow_zero 700))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)
      exact eqSymm (instF_const_inv k hk (tbV8 10) (tbV8 11) (tbV8 705) assumeHead)
    have hAtomStep : ∀ (k : Nat) (isLt negPol : Bool)
        (hk : (k = 2 ∧ isLt = false ∧ negPol = false) ∨ (k = 3 ∧ isLt = false ∧ negPol = true) ∨ (k = 4 ∧ isLt = true ∧ negPol = false) ∨ (k = 5 ∧ isLt = true ∧ negPol = true)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
          (.and (FoldBinR k isLt negPol (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (.var hv6)))
          (.and (FoldBinR k isLt negPol (.var hv4) (.var hv5) (.var hv6)) (.and (InstT (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (InstT (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))]
        ((P4 Q).subst 0 (.var 1)) := fun k isLt negPol hk hEvk => by
      refine exE7_700_head hv0 hv1 hv2 hv3 hv4 hv5 hv6 10 11 12 13 14 15 16 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx17 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
        foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega), foldBinR_subst (z := hv6) (by omega) (by omega),
        instT_subst (z := hv0) (Or.inl (by omega)), instT_subst (z := hv1) (Or.inl (by omega)), instT_subst (z := hv2) (Or.inl (by omega)),
        instT_subst (z := hv3) (Or.inl (by omega)), instT_subst (z := hv4) (Or.inl (by omega)), instT_subst (z := hv5) (Or.inl (by omega)), instT_subst (z := hv6) (Or.inl (by omega)),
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
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx17) (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (tbV7 16) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (tbV7 16)]
      refine allI 705 (ctxFreeBelow_fresh hCtx17 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx17)
      refine exE2_low fb2 fb3 710 711 (instF_atom_inv k isLt negPol hk (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
        hCtx706 (allFreeBelow_eq (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 13) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 705) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega,
        show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega, show (705 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact foldBinR_unique k isLt negPol (tbV8 14) (tbV8 15) (tbV8 16) (tbV8 705)
        (andEL (andER (weakHead (weakHead assumeHead))))
        (foldBinR_congr k isLt negPol (tbV8 710) (tbV8 711) (tbV8 705) (tbV8 14) (tbV8 15) (tbV8 705)
          (instT_unique (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 14) (andEL assumeHead) (andEL (andER (andER (weakHead (weakHead assumeHead))))))
          (instT_unique (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 711) (tbV8 15) (andEL (andER assumeHead)) (andER (andER (andER (weakHead (weakHead assumeHead))))))
          (eqRefl _) (andER (andER assumeHead)))
    have hBinStep : ∀ (k : Nat) (hk : k = 6 ∨ k = 7),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
          (.and (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
          (.and (.and (InstF (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))]
        ((P4 Q).subst 0 (.var 1)) := fun k hk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := hv0) (Or.inl (by omega)), instF_subst (z := hv1) (Or.inl (by omega)), instF_subst (z := hv2) (Or.inl (by omega)),
        instF_subst (z := hv3) (Or.inl (by omega)), instF_subst (z := hv4) (Or.inl (by omega)), instF_subst (z := hv5) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      have hIH1 := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14)] at hIH1
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15)] at hIH2
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (tbV7 11)
        (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT k (termBelow_pairT (tbV7 14) (tbV7 15))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT k (termBelow_pairT (tbV7 14) (tbV7 15)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx16)
      refine exE2_low fb2 fb3 710 711 (instF_bin_inv k hk (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hCtx706 (allFreeBelow_eq (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 13) (.var fb3) z).mp (hornDerivable_freeVars instFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := fb2) (Or.inl (by omega)), instF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega,
        show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega, show (705 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact eqTrans (tag_congr k (pair_congr
        (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (tbV8 710) (weakHead (weakHead hIH1)) (andEL assumeHead))
        (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (tbV8 711) (weakHead (weakHead hIH2)) (andEL (andER assumeHead)))))
        (eqSymm (andER (andER assumeHead)))
    have hQEqStep : ∀ (k : Nat) (hk : k = 8 ∨ k = 9),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv0) (.var hv2))) (tagT k (pairT (.var hv0) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv0) (.var hv2))) (tagT k (pairT (.var hv0) (.var hv2)))))))] ((P4 Q).subst 0 (.var 1)) := fun k hk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (tbV7 11)
        (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 12))) (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 12))) assumeHead ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 12))) (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact eqSymm (instF_q_eq_inv k hk (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) assumeHead)
    have hQNeStep : ∀ (k : Nat) (hk : k = 8 ∨ k = 9),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv2) (.var hv4)))))
          (.and (.neg (.eq (.var hv2) (.var hv0))) (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv2) (.var hv4)))))
          (.and (.neg (.eq (.var hv2) (.var hv0))) (.and (InstF (.var hv0) (.var hv1) (.var hv3) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))] ((P4 Q).subst 0 (.var 1)) := fun k hk hEvk => by
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := hv0) (Or.inl (by omega)), instF_subst (z := hv1) (Or.inl (by omega)), instF_subst (z := hv2) (Or.inl (by omega)),
        instF_subst (z := hv3) (Or.inl (by omega)), instF_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 14)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (tbV7 10) (tbV7 11)
        (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 14))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 14)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      have hCtx706 : CtxFreeBelow 706 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx15)
      refine exE1_low fb2 710 (instF_q_ne_inv k hk (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 705) (andEL (andER (weakHead assumeHead))) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
        hCtx706 (allFreeBelow_eq (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 14) (by omega)))) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with h1 | rfl | rfl | rfl
          · have h := (pair4T_vars (.var 10) (.var 11) (.var 13) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega]
      exact eqTrans (tag_congr k (pair_congr (eqRefl _) (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 14) (tbV8 710) (weakHead (weakHead hIH)) (andEL assumeHead))))
        (eqSymm (andER assumeHead))
    rw [hEvEq] at hEv2 ⊢
    refine orE12_head
      (hConstStep 0 (Or.inl rfl) (allFreeBelow_or_left hEv2))
      (hConstStep 1 (Or.inr rfl) (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      (hAtomStep 2 false false (Or.inl ⟨rfl, rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtomStep 3 false true (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hAtomStep 4 true false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hAtomStep 5 true true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hBinStep 6 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hBinStep 7 (Or.inr rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hQEqStep 8 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hQNeStep 8 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))))
      (hQEqStep 9 (Or.inr rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))))
      (hQNeStep 9 (Or.inr rfl) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [InstF (.var 0) (.var 1) (.var 2) (.var 4), InstF (.var 0) (.var 1) (.var 2) (.var 3)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (tbV8 4) (impE h3 (weakHead assumeHead)) assumeHead

theorem instF_unique {Γ : List Form} {x n a o1 o2 : Term}
    (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha : TermBelow 800 a) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (InstF x n a o1)) (h2 : Prov Γ (InstF x n a o2)) : Prov Γ (.eq o1 o2) := by
  have hi := inst01234 (Γ := Γ) instF_unique_closed (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) hx hn ha ho1 ho2
  simp only [Form.subst,
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)),
    instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)),
    instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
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
    term_subst_of_not_free x 909 o1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 o2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 908 a (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 909 o1 (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 910 o2 (termBelow_not_mem hn (by omega)), term_subst_of_not_free a 909 o1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 o2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free o1 910 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem instF_total_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (FormOk (.var 0) (.var 1)) (.ex fb2 (InstF (.var 2) (.var 3) (.var 1) (.var fb2)))))))) := by
  let Q : Form := .all 705 (.all 706 (.ex fb2 (InstF (.var 705) (.var 706) (.var 1) (.var fb2))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.ex, boundVars, List.mem_cons] at hm
    rcases hm with h | h | h | h; omega; omega; omega; have := instF_boundIn (.var 705) (.var 706) (.var 1) (.var fb2) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    have h := (pair4T_vars (.var 705) (.var 706) (.var 1) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz.1.1)
    simp only [Term.vars, List.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.2
  have hQ2AtEq : ∀ v a, TermBelow 700 v → TermBelow 700 a →
      Q2At Q v a = .all 705 (.all 706 (.ex fb2 (InstF (.var 705) (.var 706) a (.var fb2)))) := fun v a hv ha => by
    simp only [Q2At, Q, Form.subst,
      form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega),
      form_subst_ex_ne (show fb2 ≠ 700 by omega), form_subst_ex_ne (show fb2 ≠ 701 by omega),
      instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)),
      instF_subst (z := 700) (Or.inl (by omega)), instF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 700 by omega, show fb2 ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 700 by omega]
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
    have hAtomCase : ∀ (k : Nat) (isLt negPol : Bool)
        (hMk : ∀ {Δ} {x n a b a' b' out}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinR k isLt negPol a' b' out) → Prov Δ (InstT x n a a') → Prov Δ (InstT x n b b') → Prov Δ (InstF x n (tagT k (pairT a b)) out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k isLt negPol hMk hEvk => by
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
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) ?_)
      have hG707 : AllFreeBelow 707 (.ex fb2 (InstF (.var 705) (.var 706) (tagT k (pairT (.var 11) (.var 12))) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (tagT k (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz)
          simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
          rcases h with rfl | rfl | (rfl | rfl) | rfl
          exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb2 710 (instT_total (tbV8 10) (tbV8 11) (tbV8 705) (tbV8 706) (andEL (andER (andER assumeHead)))) (by omega) ⟨by omega, by omega⟩ (instT_boundIn _ _ _ _)
        (ctxFreeBelow_mono (by omega) hCtx13) hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
        fun hCtx711 => ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (instT_total (tbV8 10) (tbV8 12) (tbV8 705) (tbV8 706) (andER (andER (andER (weakHead assumeHead))))) (by omega) ⟨by omega, by omega⟩ (instT_boundIn _ _ _ _)
        hCtx711 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
        fun hCtx712 => ?_
      simp only [instT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega] at hCtx712 ⊢
      refine exE1_low fb2 712 (foldBinR_total k isLt negPol (tbV8 710) (tbV8 711)) (by omega) ⟨by omega, by omega⟩ (foldBinR_boundIn k isLt negPol _ _ _)
        hCtx712 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          rcases foldBinR_freeVars k isLt negPol (.var 710) (.var 711) (.var fb2) z hz with h | h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h) fun _ => ?_
      simp only [foldBinR_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega]
      refine exI_b fb2 (.var 712) _ (instF_boundIn _ _ _ _) (tbV8 712) ?_
      simp only [instF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
      exact hMk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 711) (tbV8 712) assumeHead (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    have hBinCase : ∀ (k : Nat)
        (hMk : ∀ {Δ} {x n a b a' b'}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
          Prov Δ (InstF x n a a') → Prov Δ (InstF x n b b') → Prov Δ (InstF x n (tagT k (pairT a b)) (tagT k (pairT a' b')))),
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
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) ?_)
      have hG707 : AllFreeBelow 707 (.ex fb2 (InstF (.var 705) (.var 706) (tagT k (pairT (.var 11) (.var 12))) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (tagT k (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz)
          simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
          rcases h with rfl | rfl | (rfl | rfl) | rfl
          exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb2 710 (allE_self 706 _ (allE_self 705 _ hIH1)) (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _)
        (ctxFreeBelow_mono (by omega) hCtx13) hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
        fun hCtx711 => ?_
      simp only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (allE_self 706 _ (allE_self 705 _ (weakHead hIH2))) (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _)
        hCtx711 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
        fun _ => ?_
      simp only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
      refine exI_b fb2 (tagT k (pairT (.var 710) (.var 711))) _ (instF_boundIn _ _ _ _) (termBelow_tagT k (termBelow_pairT (tbV8 710) (tbV8 711))) ?_
      simp only [instF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
      exact hMk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 711) (weakHead assumeHead) assumeHead
    have hQCase : ∀ (k : Nat)
        (hEq : ∀ {Δ} {x n a}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → Prov Δ (InstF x n (tagT k (pairT x a)) (tagT k (pairT x a))))
        (hNe : ∀ {Δ} {x n y a a'}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 y → TermBelow 800 a → TermBelow 800 a' →
          Prov Δ (.neg (.eq y x)) → Prov Δ (InstF x n a a') → Prov Δ (InstF x n (tagT k (pairT y a)) (tagT k (pairT y a')))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k hEq hNe hEvk => by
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
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (orE (em (.eq (.var 11) (.var 705))) ?_ ?_))
      · refine exI_b fb2 (tagT k (pairT (.var 11) (.var 12))) _ (instF_boundIn _ _ _ _) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 12))) ?_
        simp only [instF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
        exact instF_congr (tbV8 705) (tbV8 706) (termBelow_tagT k (termBelow_pairT (tbV8 705) (tbV8 12))) (termBelow_tagT k (termBelow_pairT (tbV8 705) (tbV8 12)))
          (tbV8 705) (tbV8 706) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 12))) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 12)))
          (eqRefl _) (eqRefl _) (tag_congr k (pair_congr (eqSymm assumeHead) (eqRefl _))) (tag_congr k (pair_congr (eqSymm assumeHead) (eqRefl _)))
          (hEq (tbV8 705) (tbV8 706) (tbV8 12))
      · refine exE1_low fb2 710 (allE_self 706 _ (allE_self 705 _ (weakHead hIH))) (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _)
          (ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 705) (by omega)))) (ctxFreeBelow_mono (N := 707) (by omega) hCtx13))
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars (.var 705) (.var 706) (tagT k (pairT (.var 11) (.var 12))) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz)
            simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
            rcases h with rfl | rfl | (rfl | rfl) | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
          (allFreeBelow_ex fun z hz => by
            have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
          fun _ => ?_
        simp only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (tagT k (pairT (.var 11) (.var 710))) _ (instF_boundIn _ _ _ _) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 710))) ?_
        simp only [instF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega]
        exact hNe (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 710) (weakHead assumeHead) assumeHead
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_
      (hAtomCase 2 false false instF_eq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtomCase 3 false true instF_neq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hAtomCase 4 true false instF_lt (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hAtomCase 5 true true instF_ge (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hBinCase 6 instF_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hBinCase 7 instF_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hQCase 8 instF_all_eq instF_all_ne (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hQCase 9 instF_ex_eq instF_ex_ne (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_trueF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_trueF 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) ?_)
      refine exI_b fb2 trueF _ (instF_boundIn _ _ _ _) (termBelow_trueF 800) ?_
      simp only [instF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega]
      exact instF_true (tbV8 705) (tbV8 706)
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_falseF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_falseF 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) ?_)
      refine exI_b fb2 falseF _ (instF_boundIn _ _ _ _) (termBelow_falseF 800) ?_
      simp only [instF_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega]
      exact instF_false (tbV8 705) (tbV8 706)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  have h0 := allE (Γ := [FormOk (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have hQ := impE h1 assumeHead
  have h2 := allE 705 (.var 2) _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)))) (termBelow_var (x := 2) (by omega))) hQ
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 705 by omega), instF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (706 : Nat) ≠ 705 by omega, show fb2 ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega] at h2
  have h3 := allE 706 (.var 3) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (instF_boundIn _ _ _ _)) (tbV8 3)) h2
  simp only [form_subst_ex_ne (show fb2 ≠ 706 by omega), instF_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show fb2 ≠ 706 by omega, show (2 : Nat) ≠ 706 by omega, show (1 : Nat) ≠ 706 by omega] at h3
  exact h3

theorem instF_total {Γ : List Form} {vs a x n : Term}
    (hvs : TermBelow 800 vs) (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hn : TermBelow 800 n)
    (hok : Prov Γ (FormOk vs a)) : Prov Γ (.ex fb2 (InstF x n a (.var fb2))) := by
  have hi := inst0123 (Γ := Γ) instF_total_closed (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (instF_boundIn _ _ _ _))) hvs ha hx hn
  simp only [Form.subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega),
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)), formOk_subst (z := 3) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)), formOk_subst (z := 909) (Or.inr (by omega)),
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)), instF_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free vs 907 a (termBelow_not_mem hvs (by omega)), term_subst_of_not_free vs 908 x (termBelow_not_mem hvs (by omega)),
    term_subst_of_not_free vs 909 n (termBelow_not_mem hvs (by omega)), term_subst_of_not_free a 908 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega))] at hi
  exact impE hi hok

/-- `InstF` preserves `FormOk` under `SubL vs' (consL x vs)`. -/
theorem instF_formOk_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (FormOk (.var 0) (.var 1)) (.imp (SubL (.var 0) (consL (.var 2) (.var 4)))
        (.imp (InstF (.var 2) (.var 3) (.var 1) (.var 5)) (FormOk (.var 4) (.var 5))))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707 (.all 708 (.imp (SubL (.var 0) (consL (.var 705) (.var 707)))
    (.imp (InstF (.var 705) (.var 706) (.var 1) (.var 708)) (FormOk (.var 707) (.var 708)))))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | h; omega; omega; omega; omega
    · have := subL_boundIn (.var 0) (consL (.var 705) (.var 707)) 795 h; omega
    · have := instF_boundIn (.var 705) (.var 706) (.var 1) (.var 708) 795 h; omega
    · have := formOk_boundIn (.var 707) (.var 708) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1.1 with hs | hi | hf
    · rcases subL_freeVars (.var 0) (consL (.var 705) (.var 707)) z hs with h | h
      · simp [Term.vars] at h; exact Or.inr (by omega)
      · simp only [consT, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.1.2
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 1) (.var 708) z).mp (hornDerivable_freeVars instFBody_valid _ z hi)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · have h := (pairT_vars (.var 707) (.var 708) z).mp (hornDerivable_freeVars formOkBody_valid _ z hf)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact absurd rfl hz.1.2; exact absurd rfl hz.1.1.2
  have hQ2AtEq : ∀ v a, TermBelow 700 v → TermBelow 700 a →
      Q2At Q v a = .all 705 (.all 706 (.all 707 (.all 708 (.imp (SubL v (consL (.var 705) (.var 707)))
        (.imp (InstF (.var 705) (.var 706) a (.var 708)) (FormOk (.var 707) (.var 708))))))) := fun v a hv ha => by
    simp only [Q2At, Q, Form.subst, consT_subst,
      subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)),
      subL_subst (z := 700) (by omega) (Or.inl (by omega)), subL_subst (z := 701) (by omega) (Or.inl (by omega)),
      instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)),
      instF_subst (z := 700) (Or.inl (by omega)), instF_subst (z := 701) (Or.inl (by omega)),
      formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
      formOk_subst (z := 700) (Or.inl (by omega)), formOk_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega,
      show (708 : Nat) ≠ 0 by omega, show (708 : Nat) ≠ 1 by omega, show (708 : Nat) ≠ 700 by omega, show (708 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free v 701 a (termBelow_not_mem hv (by omega))]
  have hUse : ∀ {Δ} {v a x n vs o : Term}, TermBelow 700 v → TermBelow 700 a → TermBelow 706 x → TermBelow 707 n → TermBelow 708 vs → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (SubL v (consL (.var 705) (.var 707)))
        (.imp (InstF (.var 705) (.var 706) a (.var 708)) (FormOk (.var 707) (.var 708)))))))) →
      Prov Δ (SubL v (consL x vs)) → Prov Δ (InstF x n a o) → Prov Δ (FormOk vs o) := fun {Δ v a x n vs o} hv ha hx hn hvs ho hall hs hi => by
    have a1 := allE 705 x _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)))))))
      hx) hall
    simp only [Form.subst, consT_subst, subL_subst (z := 705) (by omega) (Or.inl (by omega)), instF_subst (z := 705) (Or.inl (by omega)), formOk_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, show (708 : Nat) ≠ 705 by omega,
      term_subst_of_not_free v 705 x (termBelow_not_mem hv (by omega)), term_subst_of_not_free a 705 x (termBelow_not_mem ha (by omega))] at a1
    have a2 := allE 706 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _))))))
      hn) a1
    simp only [Form.subst, consT_subst, subL_subst (z := 706) (by omega) (Or.inl (by omega)), instF_subst (z := 706) (Or.inl (by omega)), formOk_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, show (708 : Nat) ≠ 706 by omega,
      term_subst_of_not_free v 706 n (termBelow_not_mem hv (by omega)), term_subst_of_not_free a 706 n (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x 706 n (termBelow_not_mem hx (by omega))] at a2
    have a3 := allE 707 vs _ (safe_of_boundIn_below (allBoundIn_all (lo := 708) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (subL_boundIn _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)))))
      hvs) a2
    simp only [Form.subst, consT_subst, subL_subst (z := 707) (by omega) (Or.inl (by omega)), instF_subst (z := 707) (Or.inl (by omega)), formOk_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (708 : Nat) ≠ 707 by omega,
      term_subst_of_not_free v 707 vs (termBelow_not_mem hv (by omega)), term_subst_of_not_free a 707 vs (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x 707 vs (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 707 vs (termBelow_not_mem hn (by omega))] at a3
    have a4 := allE 708 o _ (safe_of_boundIn_below (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (formOk_boundIn _ _))) ho) a3
    simp only [Form.subst, consT_subst, subL_subst (z := 708) (by omega) (Or.inl (by omega)), instF_subst (z := 708) (Or.inl (by omega)), formOk_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free v 708 o (termBelow_not_mem hv (by omega)), term_subst_of_not_free a 708 o (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x 708 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 708 o (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free vs 708 o (termBelow_not_mem hvs (by omega))] at a4
    exact impE (impE a4 hs) hi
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
    have hAtomCase : ∀ (k : Nat) (isLt negPol : Bool)
        (hk : (k = 2 ∧ isLt = false ∧ negPol = false) ∨ (k = 3 ∧ isLt = false ∧ negPol = true) ∨ (k = 4 ∧ isLt = true ∧ negPol = false) ∨ (k = 5 ∧ isLt = true ∧ negPol = true)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.neg (.and (IsConstF (.var hv1)) (IsConstF (.var hv2)))) (.and (TermOk (.var hv0) (.var hv1)) (TermOk (.var hv0) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k isLt negPol hk hEvk => by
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
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 10) (by omega)) (termBelow_consL (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx13))
      refine exE2_low fb2 fb3 710 711 (instF_atom_inv k isLt negPol hk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 708) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
        hCtx709 (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 708) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      have hk4 : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by rcases hk with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [h]
      exact foldBinR_formOk k isLt negPol hk4 (tbV8 707) (tbV8 710) (tbV8 711) (tbV8 708)
        (instT_termOk (tbV8 10) (tbV8 11) (tbV8 705) (tbV8 706) (tbV8 707) (tbV8 710)
          (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead assumeHead)) (andEL assumeHead))
        (instT_termOk (tbV8 10) (tbV8 12) (tbV8 705) (tbV8 706) (tbV8 707) (tbV8 711)
          (andER (andER (andER (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead)))
        (andER (andER assumeHead))
    have hBinCase : ∀ (k : Nat) (hk : k = 6 ∨ k = 7)
        (hMk : ∀ {Δ} {vs a b}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b → Prov Δ (FormOk vs a) → Prov Δ (FormOk vs b) → Prov Δ (FormOk vs (tagT k (pairT a b)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.and (FormOk (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (FormOk (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))] ((P2 Q).subst 0 (.var 1)) := fun k hk hMk hEvk => by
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
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 10) (by omega)) (termBelow_consL (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx13))
      refine exE2_low fb2 fb3 710 711 (instF_bin_inv k hk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 708) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hCtx709 (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars instFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := fb2) (Or.inl (by omega)), instF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact formOk_congr (tbV8 707) (termBelow_tagT k (termBelow_pairT (tbV8 710) (tbV8 711))) (tbV8 707) (tbV8 708) (eqRefl _) (eqSymm (andER (andER assumeHead)))
        (hMk (tbV8 707) (tbV8 710) (tbV8 711)
          (hUse (tbV7 10) (tbV7 11) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 710)
            (weakHead (weakHead (weakHead hIH1))) (weakHead (weakHead assumeHead)) (andEL assumeHead))
          (hUse (tbV7 10) (tbV7 12) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 711)
            (weakHead (weakHead (weakHead hIH2))) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead))))
    have hQCase : ∀ (k : Nat) (hk : k = 8 ∨ k = 9)
        (hMk : ∀ {Δ} {vs y a}, TermBelow 800 vs → TermBelow 800 y → TermBelow 800 a → Prov Δ (FormOk (consL y vs) a) → Prov Δ (FormOk vs (tagT k (pairT y a)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (FormOk (consL (.var hv1) (.var hv0)) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (consL (.var hv1) (.var hv0)) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k hk hMk hEvk => by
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
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI (orE (em (.eq (.var 11) (.var 705))) ?_ ?_))))))
      · -- y = x: InstF shadows y, and SubL (consL y vs') (consL y vs) via subL_cons_mono + subL_dup!
        exact formOk_congr (tbV8 707) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 707) (tbV8 708) (eqRefl _)
          (eqSymm (eqTrans (instF_q_eq_inv k hk (tbV8 705) (tbV8 706) (tbV8 12) (tbV8 708)
            (instF_congr (tbV8 705) (tbV8 706) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 708)
              (tbV8 705) (tbV8 706) (termBelow_tagT k (termBelow_pairT (tbV8 705) (tbV8 12))) (tbV8 708)
              (eqRefl _) (eqRefl _) (tag_congr k (pair_congr assumeHead (eqRefl _))) (eqRefl _) (weakHead assumeHead)))
            (tag_congr k (pair_congr (eqSymm assumeHead) (eqRefl _)))))
          (hMk (tbV8 707) (tbV8 11) (tbV8 12)
            (formOk_mono (termBelow_consL (tbV8 11) (tbV8 10)) (termBelow_consL (tbV8 11) (tbV8 707)) (tbV8 12)
              (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))
              (subL_trans (termBelow_consL (tbV8 11) (tbV8 10)) (termBelow_consL (tbV8 11) (termBelow_consL (tbV8 11) (tbV8 707))) (termBelow_consL (tbV8 11) (tbV8 707))
                (subL_cons_mono (tbV8 11) (tbV8 10) (termBelow_consL (tbV8 11) (tbV8 707))
                  (subL_congr (tbV8 10) (termBelow_consL (tbV8 705) (tbV8 707)) (tbV8 10) (termBelow_consL (tbV8 11) (tbV8 707))
                    (eqRefl _) (cons_congr (eqSymm assumeHead) (eqRefl _)) (weakHead (weakHead assumeHead))))
                (subL_dup (tbV8 11) (tbV8 707)))))
      · -- y ≠ x: invert InstF and apply IH on (consL y vs') ⊆ consL x (consL y vs) via subL_cons_mono + subL_swap!
        have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 705) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_subL (termBelow_var (x := 10) (by omega)) (termBelow_consL (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_mono (by omega) hCtx13)))
        refine exE1_low fb2 710 (instF_q_ne_inv k hk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 708) assumeHead (weakHead assumeHead))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
          hCtx709 (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl
            · have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
        exact formOk_congr (tbV8 707) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 710))) (tbV8 707) (tbV8 708) (eqRefl _) (eqSymm (andER assumeHead))
          (hMk (tbV8 707) (tbV8 11) (tbV8 710)
            (hUse (termBelow_consL (tbV7 11) (tbV7 10)) (tbV7 12) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
              (termBelow_consL (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 707) (by omega))) (tbV8 710)
              (weakHead (weakHead (weakHead (weakHead hIH))))
              (subL_trans (termBelow_consL (tbV8 11) (tbV8 10)) (termBelow_consL (tbV8 11) (termBelow_consL (tbV8 705) (tbV8 707))) (termBelow_consL (tbV8 705) (termBelow_consL (tbV8 11) (tbV8 707)))
                (subL_cons_mono (tbV8 11) (tbV8 10) (termBelow_consL (tbV8 705) (tbV8 707)) (weakHead (weakHead (weakHead assumeHead))))
                (subL_swap (tbV8 11) (tbV8 705) (tbV8 707)))
              (andEL assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_
      (hAtomCase 2 false false (Or.inl ⟨rfl, rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtomCase 3 false true (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hAtomCase 4 true false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hAtomCase 5 true true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hBinCase 6 (Or.inl rfl) formOk_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hBinCase 7 (Or.inr rfl) formOk_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hQCase 8 (Or.inl rfl) formOk_all (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hQCase 9 (Or.inr rfl) formOk_ex (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_trueF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_trueF 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (impI ?_)))))
      exact formOk_congr (tbV8 707) (termBelow_trueF 800) (tbV8 707) (tbV8 708) (eqRefl _)
        (eqSymm (instF_const_inv 0 (Or.inl rfl) (tbV8 705) (tbV8 706) (tbV8 708) assumeHead)) (formOk_true (tbV8 707))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_falseF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_falseF 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (impI ?_)))))
      exact formOk_congr (tbV8 707) (termBelow_falseF 800) (tbV8 707) (tbV8 708) (eqRefl _)
        (eqSymm (instF_const_inv 1 (Or.inr rfl) (tbV8 705) (tbV8 706) (tbV8 708) assumeHead)) (formOk_false (tbV8 707))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
  have h0 := allE (Γ := [InstF (.var 2) (.var 3) (.var 1) (.var 5), SubL (.var 0) (consL (.var 2) (.var 4)), FormOk (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  exact hUse (tbV7 0) (tbV7 1) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)) (tbV8 5)
    (impE h1 (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead

theorem instF_formOk {Γ : List Form} {vs' a x n vs out : Term}
    (hvs' : TermBelow 800 vs') (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hn : TermBelow 800 n) (hvs : TermBelow 800 vs) (ho : TermBelow 800 out)
    (hok : Prov Γ (FormOk vs' a)) (hsub : Prov Γ (SubL vs' (consL x vs))) (hi : Prov Γ (InstF x n a out)) : Prov Γ (FormOk vs out) := by
  have h := inst012345 (Γ := Γ) instF_formOk_closed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (formOk_boundIn _ _)))) hvs' ha hx hn hvs ho
  simp only [Form.subst, consT_subst,
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 3) (Or.inl (by omega)), formOk_subst (z := 4) (Or.inl (by omega)), formOk_subst (z := 5) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    formOk_subst (z := 909) (Or.inr (by omega)), formOk_subst (z := 910) (Or.inr (by omega)), formOk_subst (z := 911) (Or.inr (by omega)),
    subL_subst (z := 0) (by omega) (Or.inl (by omega)), subL_subst (z := 1) (by omega) (Or.inl (by omega)), subL_subst (z := 2) (by omega) (Or.inl (by omega)),
    subL_subst (z := 3) (by omega) (Or.inl (by omega)), subL_subst (z := 4) (by omega) (Or.inl (by omega)), subL_subst (z := 5) (by omega) (Or.inl (by omega)),
    subL_subst (z := 906) (by omega) (Or.inr (by omega)), subL_subst (z := 907) (by omega) (Or.inr (by omega)), subL_subst (z := 908) (by omega) (Or.inr (by omega)),
    subL_subst (z := 909) (by omega) (Or.inr (by omega)), subL_subst (z := 910) (by omega) (Or.inr (by omega)), subL_subst (z := 911) (by omega) (Or.inr (by omega)),
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)),
    instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)), instF_subst (z := 5) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)),
    instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)), instF_subst (z := 911) (Or.inr (by omega)),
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
    term_subst_of_not_free vs' 907 a (termBelow_not_mem hvs' (by omega)), term_subst_of_not_free vs' 908 x (termBelow_not_mem hvs' (by omega)),
    term_subst_of_not_free vs' 909 n (termBelow_not_mem hvs' (by omega)), term_subst_of_not_free vs' 910 vs (termBelow_not_mem hvs' (by omega)),
    term_subst_of_not_free vs' 911 out (termBelow_not_mem hvs' (by omega)), term_subst_of_not_free a 908 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 910 vs (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 vs (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 910 vs (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 911 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free vs 911 out (termBelow_not_mem hvs (by omega))] at h
  exact impE (impE (impE h hok) hsub) hi

/-- `InstF` commutes with NNF negation `NegF`. -/
theorem instF_negF_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (NegF (.var 0) (.var 1)) (.imp (InstF (.var 2) (.var 3) (.var 0) (.var 4))
        (.imp (InstF (.var 2) (.var 3) (.var 1) (.var 5)) (NegF (.var 4) (.var 5))))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707 (.all 708
    (.imp (InstF (.var 705) (.var 706) (.var 0) (.var 707))
      (.imp (InstF (.var 705) (.var 706) (.var 1) (.var 708)) (NegF (.var 707) (.var 708)))))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | h; omega; omega; omega; omega
    · have := instF_boundIn (.var 705) (.var 706) (.var 0) (.var 707) 795 h; omega
    · have := instF_boundIn (.var 705) (.var 706) (.var 1) (.var 708) 795 h; omega
    · have := negF_boundIn (.var 707) (.var 708) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1.1 with h1 | h2 | h3
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 0) (.var 707) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 1) (.var 708) z).mp (hornDerivable_freeVars instFBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · have h := (pairT_vars (.var 707) (.var 708) z).mp (hornDerivable_freeVars negFBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact absurd rfl hz.1.2; exact absurd rfl hz.1.1.2
  have hQ2AtEq : ∀ a b, TermBelow 700 a → TermBelow 700 b →
      Q2At Q a b = .all 705 (.all 706 (.all 707 (.all 708
        (.imp (InstF (.var 705) (.var 706) a (.var 707)) (.imp (InstF (.var 705) (.var 706) b (.var 708)) (NegF (.var 707) (.var 708))))))) := fun a b ha hb => by
    simp only [Q2At, Q, Form.subst,
      instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)),
      instF_subst (z := 700) (Or.inl (by omega)), instF_subst (z := 701) (Or.inl (by omega)),
      negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)),
      negF_subst (z := 700) (Or.inl (by omega)), negF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega,
      show (708 : Nat) ≠ 0 by omega, show (708 : Nat) ≠ 1 by omega, show (708 : Nat) ≠ 700 by omega, show (708 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 b (termBelow_not_mem ha (by omega))]
  have hUse : ∀ {Δ} {a b x n o1 o2 : Term}, TermBelow 700 a → TermBelow 700 b → TermBelow 706 x → TermBelow 707 n → TermBelow 800 o1 → 708 ∉ o1.vars → TermBelow 800 o2 →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (InstF (.var 705) (.var 706) a (.var 707)) (.imp (InstF (.var 705) (.var 706) b (.var 708)) (NegF (.var 707) (.var 708)))))))) →
      Prov Δ (InstF x n a o1) → Prov Δ (InstF x n b o2) → Prov Δ (NegF o1 o2) := fun {Δ a b x n o1 o2} ha hb hx hn ho1 ho1_708 ho2 hall h1 h2 => by
    have a1 := allE 705 x _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _))))))) hx) hall
    simp only [Form.subst, instF_subst (z := 705) (Or.inl (by omega)), negF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, show (708 : Nat) ≠ 705 by omega,
      term_subst_of_not_free a 705 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 705 x (termBelow_not_mem hb (by omega))] at a1
    have a2 := allE 706 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)))))) hn) a1
    simp only [Form.subst, instF_subst (z := 706) (Or.inl (by omega)), negF_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, show (708 : Nat) ≠ 706 by omega,
      term_subst_of_not_free a 706 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 706 n (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free x 706 n (termBelow_not_mem hx (by omega))] at a2
    have a3 := allE 707 o1 _ (safe_of_not_bound fun z hz hm => by
      simp only [boundVars, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | h1' | h2' | h3'
      · exact ho1_708 hm
      · have := instF_boundIn x n a (.var 707) z h1'; have := ho1 z hm; omega
      · have := instF_boundIn x n b (.var 708) z h2'; have := ho1 z hm; omega
      · have := negF_boundIn (.var 707) (.var 708) z h3'; have := ho1 z hm; omega) a2
    simp only [Form.subst, instF_subst (z := 707) (Or.inl (by omega)), negF_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (708 : Nat) ≠ 707 by omega,
      term_subst_of_not_free a 707 o1 (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 707 o1 (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free x 707 o1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 707 o1 (termBelow_not_mem hn (by omega))] at a3
    have a4 := allE 708 o2 _ (safe_of_boundIn_below (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (negF_boundIn _ _))) ho2) a3
    simp only [Form.subst, instF_subst (z := 708) (Or.inl (by omega)), negF_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free a 708 o2 (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 708 o2 (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free x 708 o2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 708 o2 (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free o1 708 o2 ho1_708] at a4
    exact impE (impE a4 h1) h2
  have hUseSelf : ∀ {Δ} {a b o1 o2 : Term}, TermBelow 700 a → TermBelow 700 b → TermBelow 800 o1 → 708 ∉ o1.vars → TermBelow 800 o2 →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (InstF (.var 705) (.var 706) a (.var 707)) (.imp (InstF (.var 705) (.var 706) b (.var 708)) (NegF (.var 707) (.var 708)))))))) →
      Prov Δ (InstF (.var 705) (.var 706) a o1) → Prov Δ (InstF (.var 705) (.var 706) b o2) → Prov Δ (NegF o1 o2) := fun {Δ a b o1 o2} ha hb ho1 ho1_708 ho2 hall h1 h2 =>
    hUse ha hb (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) ho1 ho1_708 ho2 hall h1 h2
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
    have hAtStep : ∀ (k1 k2 : Nat) (isLt p1 p2 : Bool)
        (h1k : (k1 = 2 ∧ isLt = false ∧ p1 = false) ∨ (k1 = 3 ∧ isLt = false ∧ p1 = true) ∨ (k1 = 4 ∧ isLt = true ∧ p1 = false) ∨ (k1 = 5 ∧ isLt = true ∧ p1 = true))
        (h2k : (k2 = 2 ∧ isLt = false ∧ p2 = false) ∨ (k2 = 3 ∧ isLt = false ∧ p2 = true) ∨ (k2 = 4 ∧ isLt = true ∧ p2 = false) ∨ (k2 = 5 ∧ isLt = true ∧ p2 = true))
        (hDual : ∀ {Δ} {a b o1 o2}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 o1 → TermBelow 800 o2 →
          Prov Δ (FoldBinR k1 isLt p1 a b o1) → Prov Δ (FoldBinR k2 isLt p2 a b o2) → Prov Δ (NegF o1 o2)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))) →
        Prov [.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv1))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 isLt p1 p2 h1k h2k hDual hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11))) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k2 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx12))
      have hG709 : AllFreeBelow 709 (NegF (.var 707) (.var 708)) := allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)))
      refine exE2_low fb2 fb3 710 711 (instF_atom_inv k1 isLt p1 h1k (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 707) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k1 isLt p1 _ _ _)))
        hCtx709 hG709
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k1 isLt p1 (.var fb2) (.var fb3) (.var 707) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 710) (by omega))))
          (allFreeBelow_and (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 711) (by omega))))
            (allFreeBelow_foldBinR k1 isLt p1 (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)) (termBelow_var (x := 707) (by omega)))))
        (ctxFreeBelow_mono (by omega) hCtx709)
      refine exE2_low fb2 fb3 712 713 (instF_atom_inv k2 isLt p2 h2k (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 708) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k2 isLt p2 _ _ _)))
        hCtx712 (allFreeBelow_mono (by omega) hG709)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k2 isLt p2 (.var fb2) (.var fb3) (.var 708) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (712 : Nat) ≠ fb3 by omega]
      exact hDual (tbV8 710) (tbV8 711) (tbV8 707) (tbV8 708) (andER (andER (weakHead assumeHead)))
        (foldBinR_congr k2 isLt p2 (tbV8 712) (tbV8 713) (tbV8 708) (tbV8 710) (tbV8 711) (tbV8 708)
          (instT_unique (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 712) (tbV8 710) (andEL assumeHead) (andEL (weakHead assumeHead)))
          (instT_unique (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 713) (tbV8 711) (andEL (andER assumeHead)) (andEL (andER (weakHead assumeHead))))
          (eqRefl _) (andER (andER assumeHead)))
    have hBinStep : ∀ (k1 k2 : Nat) (hk1 : k1 = 6 ∨ k1 = 7) (hk2 : k2 = 6 ∨ k2 = 7)
        (hMk : ∀ {Δ} {a b a' b'}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
          Prov Δ (NegF a a') → Prov Δ (NegF b b') → Prov Δ (NegF (tagT k1 (pairT a b)) (tagT k2 (pairT a' b')))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
          (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv2) (.var hv3)))))
          (.and (.and (NegF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (NegF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hk1 hk2 hMk hEvk => by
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
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH1; rw [hQ2AtEq _ _ (tbV7 11) (tbV7 13)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 12) (tbV7 13)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx14 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k2 (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_mono (by omega) hCtx14))
      have hG709 : AllFreeBelow 709 (NegF (.var 707) (.var 708)) := allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)))
      refine exE2_low fb2 fb3 710 711 (instF_bin_inv k1 hk1 (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 707) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hCtx709 hG709
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars instFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := fb2) (Or.inl (by omega)), instF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 710) (by omega))))
          (allFreeBelow_and (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 711) (by omega))))
            (allFreeBelow_eq (termBelow_var (x := 707) (by omega)) (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)))))))
        (ctxFreeBelow_mono (by omega) hCtx709)
      refine exE2_low fb2 fb3 712 713 (instF_bin_inv k2 hk2 (tbV8 705) (tbV8 706) (tbV8 12) (tbV8 13) (tbV8 708) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hCtx712 (allFreeBelow_mono (by omega) hG709)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 13) (.var fb3) z).mp (hornDerivable_freeVars instFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := fb2) (Or.inl (by omega)), instF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (712 : Nat) ≠ fb3 by omega]
      exact negF_congr (termBelow_tagT k1 (termBelow_pairT (tbV8 710) (tbV8 711))) (termBelow_tagT k2 (termBelow_pairT (tbV8 712) (tbV8 713))) (tbV8 707) (tbV8 708)
        (eqSymm (andER (andER (weakHead assumeHead)))) (eqSymm (andER (andER assumeHead)))
        (hMk (tbV8 710) (tbV8 711) (tbV8 712) (tbV8 713)
          (hUse (tbV7 10) (tbV7 12) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (tbV8 710) (by simp [Term.vars]) (tbV8 712)
            (weakHead (weakHead (weakHead (weakHead hIH1)))) (andEL (weakHead assumeHead)) (andEL assumeHead))
          (hUse (tbV7 11) (tbV7 13) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (tbV8 711) (by simp [Term.vars]) (tbV8 713)
            (weakHead (weakHead (weakHead (weakHead hIH2)))) (andEL (andER (weakHead assumeHead))) (andEL (andER assumeHead))))
    have hQStep : ∀ (k1 k2 : Nat) (hk1 : k1 = 8 ∨ k1 = 9) (hk2 : k2 = 8 ∨ k2 = 9)
        (hMk : ∀ {Δ} {y a a'}, TermBelow 800 y → TermBelow 800 a → TermBelow 800 a' → Prov Δ (NegF a a') → Prov Δ (NegF (tagT k1 (pairT y a)) (tagT k2 (pairT y a')))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
          (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k1 (pairT (.var hv0) (.var hv1))) (tagT k2 (pairT (.var hv0) (.var hv2)))))
          (.and (NegF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k1 k2 hk1 hk2 hMk hEvk => by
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
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k1 (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_tagT k2 (termBelow_pairT (tbV7 10) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI (orE (em (.eq (.var 10) (.var 705))) ?_ ?_))))))
      · exact negF_congr (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 12))) (tbV8 707) (tbV8 708)
          (eqSymm (eqTrans (instF_q_eq_inv k1 hk1 (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 707)
            (instF_congr (tbV8 705) (tbV8 706) (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 707)
              (tbV8 705) (tbV8 706) (termBelow_tagT k1 (termBelow_pairT (tbV8 705) (tbV8 11))) (tbV8 707)
              (eqRefl _) (eqRefl _) (tag_congr k1 (pair_congr assumeHead (eqRefl _))) (eqRefl _) (weakHead (weakHead assumeHead))))
            (tag_congr k1 (pair_congr (eqSymm assumeHead) (eqRefl _)))))
          (eqSymm (eqTrans (instF_q_eq_inv k2 hk2 (tbV8 705) (tbV8 706) (tbV8 12) (tbV8 708)
            (instF_congr (tbV8 705) (tbV8 706) (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 12))) (tbV8 708)
              (tbV8 705) (tbV8 706) (termBelow_tagT k2 (termBelow_pairT (tbV8 705) (tbV8 12))) (tbV8 708)
              (eqRefl _) (eqRefl _) (tag_congr k2 (pair_congr assumeHead (eqRefl _))) (eqRefl _) (weakHead assumeHead)))
            (tag_congr k2 (pair_congr (eqSymm assumeHead) (eqRefl _)))))
          (hMk (tbV8 10) (tbV8 11) (tbV8 12) (andEL (andER (weakHead (weakHead (weakHead assumeHead))))))
      · have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (termBelow_tagT k2 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (termBelow_tagT k1 (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_mono (by omega) hCtx13)))
        have hG709 : AllFreeBelow 709 (NegF (.var 707) (.var 708)) := allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)))
        refine exE1_low fb2 710 (instF_q_ne_inv k1 hk1 (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 707) assumeHead (weakHead (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
          hCtx709 hG709
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl
            · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
        refine exE1_low fb2 711 (instF_q_ne_inv k2 hk2 (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 12) (tbV8 708) (weakHead assumeHead) (weakHead (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
          hCtx711 (allFreeBelow_mono (by omega) hG709)
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl
            · have h := (pair4T_vars (.var 705) (.var 706) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
        exact negF_congr (termBelow_tagT k1 (termBelow_pairT (tbV8 10) (tbV8 710))) (termBelow_tagT k2 (termBelow_pairT (tbV8 10) (tbV8 711))) (tbV8 707) (tbV8 708)
          (eqSymm (andER (weakHead assumeHead))) (eqSymm (andER assumeHead))
          (hMk (tbV8 10) (tbV8 710) (tbV8 711)
            (hUseSelf (tbV7 11) (tbV7 12) (tbV8 710) (by simp [Term.vars]) (tbV8 711)
              (weakHead (weakHead (weakHead (weakHead (weakHead hIH))))) (andEL (weakHead assumeHead)) (andEL assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_
      (hAtStep 2 3 false false true (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun ha hb ho1 ho2 h1 h2 => foldBinR_dual_negF 2 3 false (Or.inl ⟨rfl, rfl⟩) ha hb ho1 ho2 h1 h2) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtStep 3 2 false true false (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl, rfl⟩) (fun ha hb ho1 ho2 h1 h2 => negF_symm ho2 ho1 (foldBinR_dual_negF 2 3 false (Or.inl ⟨rfl, rfl⟩) ha hb ho2 ho1 h2 h1)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hAtStep 4 5 true false true (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (fun ha hb ho1 ho2 h1 h2 => foldBinR_dual_negF 4 5 true (Or.inr ⟨rfl, rfl⟩) ha hb ho1 ho2 h1 h2) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hAtStep 5 4 true true false (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (fun ha hb ho1 ho2 h1 h2 => negF_symm ho2 ho1 (foldBinR_dual_negF 4 5 true (Or.inr ⟨rfl, rfl⟩) ha hb ho2 ho1 h2 h1)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hBinStep 6 7 (Or.inl rfl) (Or.inr rfl) negF_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hBinStep 7 6 (Or.inr rfl) (Or.inl rfl) negF_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hQStep 8 9 (Or.inl rfl) (Or.inr rfl) negF_all (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hQStep 9 8 (Or.inr rfl) (Or.inl rfl) negF_ex (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_trueF 700) (termBelow_falseF 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_trueF 700) (termBelow_falseF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_trueF 700) (termBelow_falseF 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (allI 706 (ctxFreeBelow_fresh hC (by omega))
        (allI 707 (ctxFreeBelow_fresh hC (by omega)) (allI 708 (ctxFreeBelow_fresh hC (by omega)) (impI (impI ?_)))))
      exact negF_congr (termBelow_trueF 800) (termBelow_falseF 800) (tbV8 707) (tbV8 708)
        (eqSymm (instF_const_inv 0 (Or.inl rfl) (tbV8 705) (tbV8 706) (tbV8 707) (weakHead assumeHead)))
        (eqSymm (instF_const_inv 1 (Or.inr rfl) (tbV8 705) (tbV8 706) (tbV8 708) assumeHead)) negF_true
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_falseF 700) (termBelow_trueF 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_falseF 700) (termBelow_trueF 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_falseF 700) (termBelow_trueF 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (allI 706 (ctxFreeBelow_fresh hC (by omega))
        (allI 707 (ctxFreeBelow_fresh hC (by omega)) (allI 708 (ctxFreeBelow_fresh hC (by omega)) (impI (impI ?_)))))
      exact negF_congr (termBelow_falseF 800) (termBelow_trueF 800) (tbV8 707) (tbV8 708)
        (eqSymm (instF_const_inv 1 (Or.inr rfl) (tbV8 705) (tbV8 706) (tbV8 707) (weakHead assumeHead)))
        (eqSymm (instF_const_inv 0 (Or.inl rfl) (tbV8 705) (tbV8 706) (tbV8 708) assumeHead)) negF_false
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
  have h0 := allE (Γ := [InstF (.var 2) (.var 3) (.var 1) (.var 5), InstF (.var 2) (.var 3) (.var 0) (.var 4), NegF (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  exact hUse (tbV7 0) (tbV7 1) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (tbV8 4) (by simp [Term.vars]) (tbV8 5)
    (impE h1 (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead

theorem instF_negF {Γ : List Form} {a b x n a' b' : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (hneg : Prov Γ (NegF a b)) (h1 : Prov Γ (InstF x n a a')) (h2 : Prov Γ (InstF x n b b')) : Prov Γ (NegF a' b') := by
  have h := inst012345 (Γ := Γ) instF_negF_closed
    (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (negF_boundIn _ _)))) ha hb hx hn ha' hb'
  simp only [Form.subst,
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)),
    negF_subst (z := 3) (Or.inl (by omega)), negF_subst (z := 4) (Or.inl (by omega)), negF_subst (z := 5) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)),
    negF_subst (z := 909) (Or.inr (by omega)), negF_subst (z := 910) (Or.inr (by omega)), negF_subst (z := 911) (Or.inr (by omega)),
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)),
    instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)), instF_subst (z := 5) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)),
    instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)), instF_subst (z := 911) (Or.inr (by omega)),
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
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 910 a' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 b' (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 908 x (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 n (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 910 a' (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 911 b' (termBelow_not_mem hb (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 a' (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 b' (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free n 910 a' (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 911 b' (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free a' 911 b' (termBelow_not_mem ha' (by omega))] at h
  exact impE (impE (impE h hneg) h1) h2

/-- `InstF` preserves logical rank `RankF` identically. -/
theorem instF_rankF_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (RankF (.var 0) (.var 1)) (.imp (InstF (.var 2) (.var 3) (.var 0) (.var 4)) (RankF (.var 4) (.var 1))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707 (.imp (InstF (.var 705) (.var 706) (.var 0) (.var 707)) (RankF (.var 707) (.var 1)))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h; omega; omega; omega
    · have := instF_boundIn (.var 705) (.var 706) (.var 0) (.var 707) 795 h; omega
    · have := rankF_boundIn (.var 707) (.var 1) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1 with hi | hr
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 0) (.var 707) z).mp (hornDerivable_freeVars instFBody_valid _ z hi)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl
      exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pairT_vars (.var 707) (.var 1) z).mp (hornDerivable_freeVars rankFBody_valid _ z hr)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact absurd rfl hz.1.2; exact Or.inr (by omega)
  have hQ2AtEq : ∀ a r, TermBelow 700 a → TermBelow 700 r →
      Q2At Q a r = .all 705 (.all 706 (.all 707 (.imp (InstF (.var 705) (.var 706) a (.var 707)) (RankF (.var 707) r)))) := fun a r ha hr => by
    simp only [Q2At, Q, Form.subst,
      instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)),
      instF_subst (z := 700) (Or.inl (by omega)), instF_subst (z := 701) (Or.inl (by omega)),
      rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)),
      rankF_subst (z := 700) (Or.inl (by omega)), rankF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free a 701 r (termBelow_not_mem ha (by omega))]
  have hUse : ∀ {Δ} {a r x n o : Term}, TermBelow 700 a → TermBelow 700 r → TermBelow 706 x → TermBelow 707 n → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.imp (InstF (.var 705) (.var 706) a (.var 707)) (RankF (.var 707) r))))) →
      Prov Δ (InstF x n a o) → Prov Δ (RankF o r) := fun {Δ a r x n o} ha hr hx hn ho hall hi => by
    have a1 := allE 705 x _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _))))) hx) hall
    simp only [Form.subst, instF_subst (z := 705) (Or.inl (by omega)), rankF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega,
      term_subst_of_not_free a 705 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 705 x (termBelow_not_mem hr (by omega))] at a1
    have a2 := allE 706 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)))) hn) a1
    simp only [Form.subst, instF_subst (z := 706) (Or.inl (by omega)), rankF_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega,
      term_subst_of_not_free a 706 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 706 n (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free x 706 n (termBelow_not_mem hx (by omega))] at a2
    have a3 := allE 707 o _ (safe_of_boundIn_below (allBoundIn_imp (instF_boundIn _ _ _ _) (rankF_boundIn _ _)) ho) a2
    simp only [Form.subst, instF_subst (z := 707) (Or.inl (by omega)), rankF_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free a 707 o (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 707 o (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free x 707 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 707 o (termBelow_not_mem hn (by omega))] at a3
    exact impE a3 hi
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
    have hAtStep : ∀ (k : Nat) (isLt negPol : Bool)
        (hk : (k = 2 ∧ isLt = false ∧ negPol = false) ∨ (k = 3 ∧ isLt = false ∧ negPol = true) ∨ (k = 4 ∧ isLt = true ∧ negPol = false) ∨ (k = 5 ∧ isLt = true ∧ negPol = true)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) .zero)))) →
        Prov [.ex hv0 (.ex hv1 (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) .zero)))] ((P2 Q).subst 0 (.var 1)) := fun k isLt negPol hk hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)))
      have hCtx708 : CtxFreeBelow 708 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      refine exE2_low fb2 fb3 710 711 (instF_atom_inv k isLt negPol hk (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 707) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instT_boundIn _ _ _ _) (allBoundIn_and (instT_boundIn _ _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
        hCtx708 (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_zero 708)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars instTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 707) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), instT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      have hk4 : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by rcases hk with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [h]
      exact foldBinR_rankF_zero k isLt negPol hk4 (tbV8 710) (tbV8 711) (tbV8 707) (andER (andER assumeHead))
    have hBinStep : ∀ (k : Nat) (hk : k = 6 ∨ k = 7)
        (hMk : ∀ {Δ} {a b r1 r2 m}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 r1 → TermBelow 800 r2 → TermBelow 800 m →
          Prov Δ (MaxN r1 r2 m) → Prov Δ (RankF a r1) → Prov Δ (RankF b r2) → Prov Δ (RankF (tagT k (pairT a b)) (.succ m))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4))
          (.and (.and (RankF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (RankF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4))
          (.and (.and (RankF (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))
                (.and (RankF (.var hv1) (.var hv3)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv3)))))))))))] ((P2 Q).subst 0 (.var 1)) := fun k hk hMk hEvk => by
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
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER (andER assumeHead))))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH1; rw [hQ2AtEq _ _ (tbV7 11) (tbV7 13)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 14)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 14))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx15 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)))
      have hCtx708 : CtxFreeBelow 708 _ := ctxFreeBelow_cons
        (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx15)
      refine exE2_low fb2 fb3 710 711 (instF_bin_inv k hk (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 707) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
        hCtx708 (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_succ (termBelow_var (x := 14) (by omega)))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars instFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          exact Or.inr (by omega); exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        instF_subst (z := fb2) (Or.inl (by omega)), instF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact rankF_congr (termBelow_tagT k (termBelow_pairT (tbV8 710) (tbV8 711))) (termBelow_succ (tbV8 14)) (tbV8 707) (termBelow_succ (tbV8 14))
        (eqSymm (andER (andER assumeHead))) (eqRefl _)
        (hMk (tbV8 710) (tbV8 711) (tbV8 12) (tbV8 13) (tbV8 14) (andEL (andER (weakHead (weakHead assumeHead))))
          (hUse (tbV7 10) (tbV7 12) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710) (weakHead (weakHead hIH1)) (andEL assumeHead))
          (hUse (tbV7 11) (tbV7 13) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 711) (weakHead (weakHead hIH2)) (andEL (andER assumeHead))))
    have hQStep : ∀ (k : Nat) (hk : k = 8 ∨ k = 9)
        (hMk : ∀ {Δ} {y a r}, TermBelow 800 y → TermBelow 800 a → TermBelow 800 r → Prov Δ (RankF a r) → Prov Δ (RankF (tagT k (pairT y a)) (.succ r))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2))))
          (.and (RankF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2))))
          (.and (RankF (.var hv1) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv1) (.var hv2)))))))] ((P2 Q).subst 0 (.var 1)) := fun k hk hMk hEvk => by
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
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (termBelow_succ (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega))
        (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (orE (em (.eq (.var 10) (.var 705))) ?_ ?_))))
      · exact rankF_congr (termBelow_tagT k (termBelow_pairT (tbV8 10) (tbV8 11))) (termBelow_succ (tbV8 12)) (tbV8 707) (termBelow_succ (tbV8 12))
          (eqSymm (eqTrans (instF_q_eq_inv k hk (tbV8 705) (tbV8 706) (tbV8 11) (tbV8 707)
            (instF_congr (tbV8 705) (tbV8 706) (termBelow_tagT k (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 707)
              (tbV8 705) (tbV8 706) (termBelow_tagT k (termBelow_pairT (tbV8 705) (tbV8 11))) (tbV8 707)
              (eqRefl _) (eqRefl _) (tag_congr k (pair_congr assumeHead (eqRefl _))) (eqRefl _) (weakHead assumeHead)))
            (tag_congr k (pair_congr (eqSymm assumeHead) (eqRefl _))))) (eqRefl _)
          (hMk (tbV8 10) (tbV8 11) (tbV8 12) (andEL (andER (weakHead (weakHead assumeHead)))))
      · have hCtx708 : CtxFreeBelow 708 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_mono (by omega) hCtx13))
        refine exE1_low fb2 710 (instF_q_ne_inv k hk (tbV8 705) (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 707) assumeHead (weakHead assumeHead))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
          hCtx708 (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (x := 707) (by omega)) (termBelow_succ (termBelow_var (x := 12) (by omega)))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl
            · have h := (pair4T_vars (.var 705) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega]
        exact rankF_congr (termBelow_tagT k (termBelow_pairT (tbV8 10) (tbV8 710))) (termBelow_succ (tbV8 12)) (tbV8 707) (termBelow_succ (tbV8 12))
          (eqSymm (andER assumeHead)) (eqRefl _)
          (hMk (tbV8 10) (tbV8 710) (tbV8 12)
            (hUse (tbV7 11) (tbV7 12) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710)
              (weakHead (weakHead (weakHead hIH))) (andEL assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE10_head ?_ ?_
      (hAtStep 2 false false (Or.inl ⟨rfl, rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtStep 3 false true (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hAtStep 4 true false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hAtStep 5 true true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hBinStep 6 (Or.inl rfl) rankF_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hBinStep 7 (Or.inr rfl) rankF_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hQStep 8 (Or.inl rfl) rankF_all (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hQStep 9 (Or.inr rfl) rankF_ex (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_trueF 700) (termBelow_zero 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_trueF 700) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_trueF 700) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (allI 706 (ctxFreeBelow_fresh hC (by omega)) (allI 707 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)))
      exact rankF_congr (termBelow_trueF 800) (termBelow_zero 800) (tbV8 707) (termBelow_zero 800)
        (eqSymm (instF_const_inv 0 (Or.inl rfl) (tbV8 705) (tbV8 706) (tbV8 707) assumeHead)) (eqRefl _) rankF_true
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_pairT (termBelow_falseF 700) (termBelow_zero 700))) (ctxFreeBelow_nil 700)
      refine p2_mk hBQ hC (termBelow_falseF 700) (termBelow_zero 700) assumeHead ?_
      rw [hQ2AtEq _ _ (termBelow_falseF 700) (termBelow_zero 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (allI 706 (ctxFreeBelow_fresh hC (by omega)) (allI 707 (ctxFreeBelow_fresh hC (by omega)) (impI ?_)))
      exact rankF_congr (termBelow_falseF 800) (termBelow_zero 800) (tbV8 707) (termBelow_zero 800)
        (eqSymm (instF_const_inv 1 (Or.inr rfl) (tbV8 705) (tbV8 706) (tbV8 707) assumeHead)) (eqRefl _) rankF_false
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [InstF (.var 2) (.var 3) (.var 0) (.var 4), RankF (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  exact hUse (tbV7 0) (tbV7 1) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (tbV8 4) (impE h1 (weakHead assumeHead)) assumeHead

theorem instF_rankF {Γ : List Form} {a r x n out : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (hx : TermBelow 800 x) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hrk : Prov Γ (RankF a r)) (hi : Prov Γ (InstF x n a out)) : Prov Γ (RankF out r) := by
  have h := inst01234 (Γ := Γ) instF_rankF_closed (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (rankF_boundIn _ _))) ha hr hx hn ho
  simp only [Form.subst,
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)), rankF_subst (z := 2) (Or.inl (by omega)),
    rankF_subst (z := 3) (Or.inl (by omega)), rankF_subst (z := 4) (Or.inl (by omega)),
    rankF_subst (z := 906) (Or.inr (by omega)), rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)),
    rankF_subst (z := 909) (Or.inr (by omega)), rankF_subst (z := 910) (Or.inr (by omega)),
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)),
    instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)),
    instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free a 907 r (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 x (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 910 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free r 908 x (termBelow_not_mem hr (by omega)), term_subst_of_not_free r 909 n (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 910 out (termBelow_not_mem hr (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 out (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 910 out (termBelow_not_mem hn (by omega))] at h
  exact impE (impE h hrk) hi

end PAKit.Buchholz
