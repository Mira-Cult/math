import L2Logic.ArithmeticOrder

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def compare3 (t u : Term) : L2.Form :=
  .or (.eq t u) (.or (.lt t u) (.lt u t))

theorem liftPA {p : PALogic.Spec.PA.Form} (d : PALogic.Spec.PA.Derives p) : D T Γ (L2Logic.L2.ofPA p) :=
  lift (L2Logic.pa_embeds_in_aca0 d)

theorem compareSucc {t u : Term} (d : D T Γ (compare3 t u)) :
    D T Γ (compare3 (.succ t) (.succ u)) := by
  let H:=under T Γ
  let p := L2.Form.eq (.succ t) (.succ u)
  let q := L2.Form.lt (.succ t) (.succ u)
  let r := L2.Form.lt (.succ u) (.succ t)
  have e : D T Γ (.imp (.eq t u) p) := H.iff_mpr (succEqIff t u)
  have l : D T Γ (.imp (.lt t u) q) := H.iff_mpr (lift (succLtSucc t u))
  have h : D T Γ (.imp (.lt u t) r) := H.iff_mpr (lift (succLtSucc u t))
  have both : D T Γ (.imp (.or (.lt t u) (.lt u t)) (.or q r)) :=
    H.or_elim (H.imp_syl l (H.or_inl_imp q r)) (H.imp_syl h (H.or_inr_imp q r))
  exact H.mp (H.or_elim (H.imp_syl e (H.or_inl_imp p (.or q r)))
    (H.imp_syl both (H.or_inr_imp p (.or q r)))) d

theorem compareZeroLeft (u : Term) : L2Logic.ACA0.Derives T (compare3 .zero u) := by
  let x:=freshVar u.vars
  let p:=compare3 .zero (.var x)
  have b : D T [] (p.subst0 x .zero) := by
    have e : p.subst0 x .zero=compare3 .zero .zero := by simp [p,compare3,L2.Form.or,L2.Form.subst0,Term.subst]
    rw [e]
    exact (under T []).or_inl (eqRefl .zero)
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    have e : p.subst0 x (.succ (.var x))=compare3 .zero (.succ (.var x)) := by simp [p,compare3,L2.Form.or,L2.Form.subst0,Term.subst]
    rw [e]
    exact (under T [p]).or_inr ((under T [p]).or_inl (liftPA (zero_lt_succ (.var x))))
  have proof : D T [] (.all0 x p) := induction (by
    simp [p,compare3,L2.Form.or,IsArith]) (by simp [p,compare3,L2.Form.or,SafeSubst0])
    (by simp [p,compare3,L2.Form.or,SafeSubst0]) b s (by simp)
  have h := all0Elim proof u (by simp [p,compare3,L2.Form.or,SafeSubst0])
  have e : p.subst0 x u=compare3 .zero u := by
    simp [p,compare3,L2.Form.or,L2.Form.subst0,Term.subst]
  rw [e] at h
  exact h

/-- Trichotomy of any two first-order terms, as an actual derivation in
ACA0 with arbitrary extra axioms, using only arithmetic induction. -/
theorem compareTotal (t u : Term) : L2Logic.ACA0.Derives T (compare3 t u) := by
  let x:=freshVar (t.vars++u.vars)
  let y:=x+1
  have xy : x≠y := by omega
  have yx : y≠x:=Ne.symm xy
  have hx : x∉t.vars ∧ x∉u.vars := by
    simpa [x,List.mem_append] using freshVar_not_mem (t.vars++u.vars)
  have hy : y∉t.vars ∧ y∉u.vars := by
    constructor
    · intro h
      have hx' : y≤maxVar (t.vars++u.vars) := le_maxVar (by simp [h])
      change maxVar (t.vars++u.vars)+1+1≤maxVar (t.vars++u.vars) at hx'
      omega
    · intro h
      have hx' : y≤maxVar (t.vars++u.vars) := le_maxVar (by simp [h])
      change maxVar (t.vars++u.vars)+1+1≤maxVar (t.vars++u.vars) at hx'
      omega
  let p:=L2.Form.all0 y (compare3 (.var x) (.var y))
  have sub (v : Term) : p.subst0 x v=.all0 y (compare3 v (.var y)) := by
    simp [p,compare3,L2.Form.or,L2.Form.subst0,Term.subst,yx]
  have b : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact gen0 (lift (compareZeroLeft (.var y))) (by simp)
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let q:=compare3 (.succ (.var x)) (.var y)
    have subq (v : Term) : q.subst0 y v=compare3 (.succ (.var x)) v := by
      simp [q,compare3,L2.Form.or,L2.Form.subst0,Term.subst,xy]
    have bq : D T [p] (q.subst0 y .zero) := by
      rw [subq]
      exact (under T [p]).or_inr ((under T [p]).or_inr (liftPA (zero_lt_succ (.var x))))
    have sq : D T ([p]++[q]) (q.subst0 y (.succ (.var y))) := by
      rw [subq]
      have d : D T ([p]++[q]) p:=hyp (by simp)
      exact compareSucc (all0Self d)
    have h : D T [p] (.all0 y q) := induction
      (by simp [q,compare3,L2.Form.or,IsArith]) (by simp [q,compare3,L2.Form.or,SafeSubst0])
      (by simp [q,compare3,L2.Form.or,SafeSubst0]) bq sq (by
        intro f hf; have e : f=p:=by simpa using hf
        subst f
        simp [p,L2.Form.freeNumVars])
    exact h
  have d : D T [] (.all0 x p) := induction
    (by simp [p,compare3,L2.Form.or,IsArith])
    (by simp [p,compare3,L2.Form.or,SafeSubst0,Term.vars])
    (by simp [p,compare3,L2.Form.or,SafeSubst0,Term.vars,yx]) b s (by simp)
  have e := all0Elim d t (by simp [p,compare3,L2.Form.or,SafeSubst0,hy.1])
  rw [sub] at e
  have f := all0Elim e u (by simp [compare3,L2.Form.or,SafeSubst0])
  have ef : (compare3 t (.var y)).subst0 y u=compare3 t u := by
    simp [compare3,L2.Form.or,L2.Form.subst0,Term.subst,term_subst_of_not_mem t y u hy.1]
  rw [ef] at f
  exact f

#print axioms compareSucc
#print axioms compareTotal
end L2Logic.ACA0.Context
