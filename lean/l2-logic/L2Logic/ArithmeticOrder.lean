import L2Logic.ArithmeticContext

/-! Object arithmetic comparison laws in the original contextual
ACA0 calculus, derived by literal arithmetic induction. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem iffIntro {p q : L2.Form} (h : D T Γ (.imp p q)) (k : D T Γ (.imp q p)) :
    D T Γ (.iff p q) := (under T Γ).and_intro h k

theorem iffTrans {p q r : L2.Form} (h : D T Γ (.iff p q)) (k : D T Γ (.iff q r)) :
    D T Γ (.iff p r) :=
  let H := under T Γ
  iffIntro (H.imp_syl (H.iff_mp h) (H.iff_mp k)) (H.imp_syl (H.iff_mpr k) (H.iff_mpr h))

theorem iffOr {p q r s : L2.Form} (a : D T Γ (.iff p q)) (b : D T Γ (.iff r s)) :
    D T Γ (.iff (.or p r) (.or q s)) := by
  let H:=under T Γ
  exact iffIntro (H.or_elim (H.imp_syl (H.iff_mp a) (H.or_inl_imp q s))
    (H.imp_syl (H.iff_mp b) (H.or_inr_imp q s)))
    (H.or_elim (H.imp_syl (H.iff_mpr a) (H.or_inl_imp p r))
      (H.imp_syl (H.iff_mpr b) (H.or_inr_imp p r)))

theorem iffNegated {p q : L2.Form} (a : D T Γ (.neg p)) (b : D T Γ (.neg q)) :
    D T Γ (.iff p q) :=
  let H:=under T Γ
  iffIntro (H.mp (H.ex_falso p q) a) (H.mp (H.ex_falso q p) b)

theorem notOr {p q : L2.Form} (a : D T Γ (.neg p)) (b : D T Γ (.neg q)) :
    D T Γ (.neg (.or p q)) := by
  let H:=under T Γ
  have k : D T Γ (.imp (.or p q) q) := H.or_elim (H.mp (H.ex_falso p q) a) (H.imp_id q)
  exact H.mp (H.contrapos k) b

theorem succEqIff (t u : Term) : D T Γ (.iff (.eq (.succ t) (.succ u)) (.eq t u)) := by
  exact iffIntro (lift (.ax (.pa2 t u))) (introImp (congrSucc (hyp (by simp))))

theorem succLtSucc (t u : Term) :
    L2Logic.ACA0.Derives T (.iff (.lt (.succ t) (.succ u)) (.lt t u)) := by
  let x:=freshVar t.vars
  have hx : x∉t.vars:=freshVar_not_mem t.vars
  let L (v : Term) := L2.Form.lt (.succ t) (.succ v)
  let R (v : Term) := L2.Form.lt t v
  let p := L2.Form.iff (L (.var x)) (R (.var x))
  have subst (v : Term) : p.subst0 x v=.iff (L v) (R v) := by
    simp [p,L,R,L2.Form.iff,L2.Form.and,L2.Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  have b : D T [] (p.subst0 x .zero) := by
    rw [subst]
    let H := under T []
    have e : D T [] (.iff (L .zero) (.or (.lt (.succ t) .zero) (.eq (.succ t) .zero))) :=
      lift (.ax (.ltSucc (.succ t) .zero))
    have bad : D T [] (.neg (L .zero)) :=
      H.mp (H.contrapos (H.iff_mp e)) (notOr (lift (.ax (.ltZero _))) (lift (.ax (.pa1 _))))
    exact iffNegated bad (lift (.ax (.ltZero t)))
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [subst]
    have h : D T [p] (.iff (L (.var x)) (R (.var x))) := hyp (by simp [p])
    have a : D T [p] (.iff (L (.succ (.var x))) (.or (L (.var x)) (.eq (.succ t) (.succ (.var x))))) :=
      lift (.ax (.ltSucc (.succ t) (.succ (.var x))))
    have b : D T [p] (.iff (.or (L (.var x)) (.eq (.succ t) (.succ (.var x))))
        (.or (R (.var x)) (.eq t (.var x)))) := iffOr h (succEqIff t (.var x))
    let H:=under T [p]
    have c : D T [p] (.iff (R (.succ (.var x))) (.or (R (.var x)) (.eq t (.var x)))) :=
      lift (.ax (.ltSucc t (.var x)))
    exact iffTrans (iffTrans a b) (iffIntro (H.iff_mpr c) (H.iff_mp c))
  have ds : D T [] (.all0 x p) := induction
    (by simp [p,L,R,L2.Form.iff,L2.Form.and,IsArith]) (by simp [p,L,R,L2.Form.iff,L2.Form.and,SafeSubst0])
    (by simp [p,L,R,L2.Form.iff,L2.Form.and,SafeSubst0]) b s (by simp)
  have f : D T [] (p.subst0 x u) := all0Elim ds u (by simp [p,L,R,L2.Form.iff,L2.Form.and,SafeSubst0])
  rw [subst] at f
  exact f

#print axioms succEqIff
#print axioms succLtSucc
end L2Logic.ACA0.Context
