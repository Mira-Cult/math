import L2Logic.ACA0Context
import L2Logic.ACA0PAEmbedding

/-! Equality transport and cancellation inside actual ACA0 contexts.
These are object derivations, with fresh variables chosen syntactically. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert

variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem eqRefl (t : Term) : D T Γ (.eq t t) := lift (.ax (.eqRefl t))

theorem eqSymm {t u : Term} (h : D T Γ (.eq t u)) : D T Γ (.eq u t) := by
  let z:=freshVar t.vars
  have hz : z∉t.vars:=freshVar_not_mem t.vars
  let p:=L2.Form.eq (.var z) t
  have d := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z t u p trivial trivial))
  have e : D T Γ (.imp (.eq t u) (.imp (.eq t t) (.eq u t))) := by
    simpa [p,L2.Form.subst0,Term.subst,term_subst_of_not_mem t z t hz,term_subst_of_not_mem t z u hz] using d
  exact mp (mp e h) (eqRefl t)

theorem eqTrans {t u v : Term} (h : D T Γ (.eq t u)) (k : D T Γ (.eq u v)) : D T Γ (.eq t v) := by
  let z:=freshVar t.vars
  have hz : z∉t.vars:=freshVar_not_mem t.vars
  let p:=L2.Form.eq t (.var z)
  have d := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z u v p trivial trivial))
  have e : D T Γ (.imp (.eq u v) (.imp (.eq t u) (.eq t v))) := by
    simpa [p,L2.Form.subst0,Term.subst,term_subst_of_not_mem t z u hz,term_subst_of_not_mem t z v hz] using d
  exact mp (mp e k) h

theorem congrSucc {t u : Term} (h : D T Γ (.eq t u)) : D T Γ (.eq (.succ t) (.succ u)) := by
  let z:=freshVar t.vars
  have hz : z∉t.vars:=freshVar_not_mem t.vars
  let p:=L2.Form.eq (.succ t) (.succ (.var z))
  have d := lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z t u p trivial trivial))
  have e : D T Γ (.imp (.eq t u) (.imp (.eq (.succ t) (.succ t)) (.eq (.succ t) (.succ u)))) := by
    simpa [p,L2.Form.subst0,Term.subst,term_subst_of_not_mem t z t hz,term_subst_of_not_mem t z u hz] using d
  exact mp (mp e h) (eqRefl _)

theorem succInject {t u : Term} (h : D T Γ (.eq (.succ t) (.succ u))) : D T Γ (.eq t u) :=
  mp (lift (.ax (.pa2 t u))) h

theorem addCancelRight (t u w : Term) :
    L2Logic.ACA0.Derives T (.imp (.eq (.add t w) (.add u w)) (.eq t u)) := by
  let x := freshVar (t.vars++u.vars)
  have hx : x∉t.vars ∧ x∉u.vars := by
    simpa [x,List.mem_append] using freshVar_not_mem (t.vars++u.vars)
  let E (v : Term) := L2.Form.eq (.add t v) (.add u v)
  let q := L2.Form.eq t u
  let p := L2.Form.imp (E (.var x)) q
  have subst (v : Term) : p.subst0 x v=.imp (E v) q := by
    simp [p,E,q,L2.Form.subst0,Term.subst,term_subst_of_not_mem t x v hx.1,
      term_subst_of_not_mem u x v hx.2]
  have b : D T [] (p.subst0 x .zero) := by
    rw [subst]
    apply introImp
    have h : D T [E .zero] (E .zero) := hyp (by simp)
    exact eqTrans (eqTrans (eqSymm (lift (.ax (.pa3 t)))) h) (lift (.ax (.pa3 u)))
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [subst]
    apply introImp
    let Γ' := [p,E (.succ (.var x))]
    have h : D T Γ' (E (.succ (.var x))) := hyp (by simp [Γ'])
    have hs : D T Γ' (.eq (.succ (.add t (.var x))) (.succ (.add u (.var x)))) :=
      eqTrans (eqTrans (eqSymm (lift (.ax (.pa4 t (.var x))))) h) (lift (.ax (.pa4 u (.var x))))
    exact mp (hyp (by simp [Γ'] : p∈Γ')) (succInject hs)
  have d : D T [] (.all0 x p) := induction ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    ⟨trivial,trivial⟩ b s (by simp)
  have final : D T [] (p.subst0 x w) := all0Elim d w ⟨trivial,trivial⟩
  rw [subst] at final
  exact final

#print axioms eqSymm
#print axioms eqTrans
#print axioms addCancelRight
end L2Logic.ACA0.Context
