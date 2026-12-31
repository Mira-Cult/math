import L2Logic.ArithmeticRing

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem addMul (a b c : Term) :
    L2Logic.ACA0.Derives T (.eq (.mul (.add a b) c) (.add (.mul a c) (.mul b c))) := by
  let x:=freshVar (a.vars++c.vars)
  have hx : x∉a.vars ∧ x∉c.vars := by
    simpa [x,List.mem_append] using freshVar_not_mem (a.vars++c.vars)
  let P (v : Term) := L2.Form.eq (.mul (.add a v) c) (.add (.mul a c) (.mul v c))
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,L2.Form.subst0,Term.subst,term_subst_of_not_mem a x v hx.1,term_subst_of_not_mem c x v hx.2]
  have base : D T [] (p.subst0 x .zero) := by
    rw [sub]
    have l : D T [] (.eq (.mul (.add a .zero) c) (.mul a c)) :=
      congrMulLeft c (lift (.ax (.pa3 a)))
    have r : D T [] (.eq (.add (.mul a c) (.mul .zero c)) (.mul a c)) :=
      eqTrans (congrAddRight (.mul a c) (liftPA (zero_mul c))) (lift (.ax (.pa3 (.mul a c))))
    exact eqTrans l (eqSymm r)
  have step : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    have h : D T [p] (P v):=hyp (by simp [p,v])
    have l1 : D T [p] (.eq (.mul (.add a (.succ v)) c) (.mul (.succ (.add a v)) c)) :=
      congrMulLeft c (lift (.ax (.pa4 a v)))
    have l2 : D T [p] (.eq (.mul (.succ (.add a v)) c) (.add (.mul (.add a v) c) c)) :=
      lift (succMul (.add a v) c)
    have l3 := congrAddLeft c h
    have l4 := lift (T:=T) (Γ:=[p]) (addAssoc (.mul a c) (.mul v c) c)
    have r : D T [p] (.eq (.add (.mul a c) (.mul (.succ v) c)) (.add (.mul a c) (.add (.mul v c) c))) :=
      congrAddRight (.mul a c) (lift (succMul v c))
    exact eqTrans (eqTrans (eqTrans (eqTrans l1 l2) l3) l4) (eqSymm r)
  have d : D T [] (.all0 x p) := induction trivial trivial trivial base step (by simp)
  have f := all0Elim d b trivial
  rw [sub] at f
  exact f

theorem mulAdd (a b c : Term) :
    L2Logic.ACA0.Derives T (.eq (.mul a (.add b c)) (.add (.mul a b) (.mul a c))) := by
  exact (eqTrans (Γ:=[]) (lift (mulComm a (.add b c)))
    (eqTrans (lift (addMul b c a)) (congrAdd (lift (mulComm b a)) (lift (mulComm c a)))))

theorem addCancelLeft {a b c : Term} (h : D T Γ (.eq (.add a b) (.add a c))) : D T Γ (.eq b c) :=
  mp (lift (addCancelRight b c a)) (eqTrans (eqTrans (eqSymm (lift (addComm a b))) h) (lift (addComm a c)))

#print axioms addMul
#print axioms mulAdd
#print axioms addCancelLeft
end L2Logic.ACA0.Context
