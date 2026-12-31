import L2Logic.ArithmeticCongruence
import L2Logic.ArithmeticTrichotomy

/-! Literal semiring equations used by arithmetic coding. Each proof
uses the original object axioms and induction (not Lean's Nat algebra). -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem addAssoc (t u w : Term) :
    L2Logic.ACA0.Derives T (.eq (.add (.add t u) w) (.add t (.add u w))) := by
  let x:=freshVar (t.vars++u.vars)
  have hx : x∉t.vars ∧ x∉u.vars := by
    simpa [x,List.mem_append] using freshVar_not_mem (t.vars++u.vars)
  let P (v : Term) := L2.Form.eq (.add (.add t u) v) (.add t (.add u v))
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,L2.Form.subst0,Term.subst,term_subst_of_not_mem t x v hx.1,term_subst_of_not_mem u x v hx.2]
  have b : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact eqTrans (lift (.ax (.pa3 (.add t u)))) (eqSymm (congrAddRight t (lift (.ax (.pa3 u)))))
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    have h : D T [p] (P v) := hyp (by simp [p,v])
    have l : D T [p] (.eq (.add (.add t u) (.succ v)) (.succ (.add (.add t u) v))) :=
      lift (.ax (.pa4 (.add t u) v))
    have k : D T [p] (.eq (.add t (.add u (.succ v))) (.succ (.add t (.add u v)))) :=
      eqTrans (congrAddRight t (lift (.ax (.pa4 u v)))) (lift (.ax (.pa4 t (.add u v))))
    exact eqTrans (eqTrans l (congrSucc h)) (eqSymm k)
  have d : D T [] (.all0 x p) := induction trivial trivial trivial b s (by simp)
  have f := all0Elim d w (by trivial)
  rw [sub] at f
  exact f

theorem addComm (t u : Term) : L2Logic.ACA0.Derives T (.eq (.add t u) (.add u t)) := by
  let x:=freshVar t.vars
  have hx : x∉t.vars:=freshVar_not_mem t.vars
  let P (v : Term):=L2.Form.eq (.add t v) (.add v t)
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,L2.Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  have b : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact eqTrans (lift (.ax (.pa3 t))) (eqSymm (liftPA (zero_add t)))
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    have h : D T [p] (P v) := hyp (by simp [p,v])
    exact eqTrans (eqTrans (lift (.ax (.pa4 t v))) (congrSucc h)) (eqSymm (liftPA (succ_add v t)))
  have d : D T [] (.all0 x p) := induction trivial trivial trivial b s (by simp)
  have f := all0Elim d u trivial
  rw [sub] at f
  exact f

theorem succMul (t u : Term) :
    L2Logic.ACA0.Derives T (.eq (.mul (.succ t) u) (.add (.mul t u) u)) := by
  let x:=freshVar t.vars
  have hx : x∉t.vars:=freshVar_not_mem t.vars
  let P (v : Term):=L2.Form.eq (.mul (.succ t) v) (.add (.mul t v) v)
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,L2.Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  have b : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact eqTrans (lift (.ax (.pa5 (.succ t)))) (eqSymm (eqTrans (lift (.ax (.pa3 (.mul t .zero)))) (lift (.ax (.pa5 t)))))
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    let a:=Term.mul t v
    have h : D T [p] (P v) := hyp (by simp [p,v])
    have l1 : D T [p] (.eq (.mul (.succ t) (.succ v)) (.add (.mul (.succ t) v) (.succ t))) :=
      lift (.ax (.pa6 (.succ t) v))
    have l2 := congrAddLeft (.succ t) h
    have l3 : D T [p] (.eq (.add (.add a v) (.succ t)) (.succ (.add (.add a v) t))) :=
      lift (.ax (.pa4 (.add a v) t))
    have assoc : D T [p] (.eq (.add (.add a v) t) (.add (.add a t) v)) :=
      eqTrans (eqTrans (lift (addAssoc a v t)) (congrAddRight a (lift (addComm v t)))) (eqSymm (lift (addAssoc a t v)))
    have r1 : D T [p] (.eq (.add (.mul t (.succ v)) (.succ v)) (.add (.add a t) (.succ v))) :=
      congrAddLeft (.succ v) (lift (.ax (.pa6 t v)))
    have r2 : D T [p] (.eq (.add (.add a t) (.succ v)) (.succ (.add (.add a t) v))) :=
      lift (.ax (.pa4 (.add a t) v))
    exact eqTrans (eqTrans (eqTrans (eqTrans l1 l2) l3) (congrSucc assoc)) (eqSymm (eqTrans r1 r2))
  have d : D T [] (.all0 x p) := induction trivial trivial trivial b s (by simp)
  have f := all0Elim d u trivial
  rw [sub] at f
  exact f

theorem mulComm (t u : Term) : L2Logic.ACA0.Derives T (.eq (.mul t u) (.mul u t)) := by
  let x:=freshVar t.vars
  have hx : x∉t.vars:=freshVar_not_mem t.vars
  let P (v : Term):=L2.Form.eq (.mul t v) (.mul v t)
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,L2.Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  have b : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact eqTrans (lift (.ax (.pa5 t))) (eqSymm (liftPA (zero_mul t)))
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    have h : D T [p] (P v) := hyp (by simp [p,v])
    exact eqTrans (eqTrans (lift (.ax (.pa6 t v))) (congrAddLeft t h)) (eqSymm (lift (succMul v t)))
  have d : D T [] (.all0 x p) := induction trivial trivial trivial b s (by simp)
  have f := all0Elim d u trivial
  rw [sub] at f
  exact f

#print axioms addAssoc
#print axioms addComm
#print axioms succMul
#print axioms mulComm
end L2Logic.ACA0.Context
