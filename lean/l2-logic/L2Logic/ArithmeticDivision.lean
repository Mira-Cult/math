import L2Logic.ArithmeticRing

/-! Division with remainder in the actual object arithmetic language.
The modulus is any successor term. This proves the unbounded quotient
existence first; bounded quotient and uniqueness are separate laws. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def divBody (a m q r : Term) : L2.Form :=
  .and (.eq a (.add (.mul q m) r)) (.lt r m)
def divStatement (q r : Nat) (a m : Term) : L2.Form :=
  .ex0 q (.ex0 r (divBody a m (.var q) (.var r)))

theorem divBodySubQ (q r : Nat) (a m Q : Term) (hqa : q∉a.vars) (hqm : q∉m.vars) (qr : q≠r) :
    (divBody a m (.var q) (.var r)).subst0 q Q=divBody a m Q (.var r) := by
  simp [divBody,L2.Form.and,L2.Form.subst0,Term.subst,term_subst_of_not_mem a q Q hqa,
    term_subst_of_not_mem m q Q hqm,Ne.symm qr]

theorem divBodySubR (r : Nat) (a m Q R : Term) (hra : r∉a.vars) (hrm : r∉m.vars) (hrq : r∉Q.vars) :
    (divBody a m Q (.var r)).subst0 r R=divBody a m Q R := by
  simp [divBody,L2.Form.and,L2.Form.subst0,Term.subst,term_subst_of_not_mem a r R hra,
    term_subst_of_not_mem m r R hrm,term_subst_of_not_mem Q r R hrq]

theorem divIntro {q r : Nat} {a m Q R : Term} (qr : q≠r)
    (hqa : q∉a.vars) (hqm : q∉m.vars) (hra : r∉a.vars) (hrm : r∉m.vars) (hrq : r∉Q.vars)
    (d : D T Γ (divBody a m Q R)) : D T Γ (divStatement q r a m) := by
  have h : D T Γ ((divBody a m Q (.var r)).subst0 r R) := by rwa [divBodySubR r a m Q R hra hrm hrq]
  have e : D T Γ (.ex0 r (divBody a m Q (.var r))) :=
    ex0Intro (by simp [divBody,L2.Form.and,SafeSubst0]) h
  apply ex0Intro (s:=Q)
  · simp [L2.Form.ex0,SafeSubst0,divBody,L2.Form.and,hrq]
  · simpa [L2.Form.ex0,L2.Form.subst0,Ne.symm qr,divBodySubQ q r a m Q hqa hqm qr] using e

theorem divStatement_free (q r : Nat) (a m : Term) (v : Nat)
    (h : v∈(divStatement q r a m).freeNumVars) :
    v≠q ∧ v≠r ∧ (v∈a.vars ∨ v∈m.vars) := by
  simp [divStatement,divBody,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,Term.vars] at h
  exact h.elim (fun h=>⟨h.2.1,h.2.2,.inl h.1⟩) (fun h=>⟨h.2.1,h.2.2,.inr h.1⟩)

theorem divisionSuccessorAvoid (a s : Term) (avoid : List Nat) :
    ∃ q r : Nat, q≠r ∧ q∉a.vars ∧ r∉a.vars ∧ q∉s.vars ∧ r∉s.vars ∧ q∉avoid ∧ r∉avoid ∧
      L2Logic.ACA0.Derives T (divStatement q r a (.succ s)) := by
  let x:=freshVar (a.vars++s.vars++avoid)
  let q:=x+1
  let r:=x+2
  have hx : x∉a.vars ∧ x∉s.vars := by
    have h := freshVar_not_mem (a.vars++s.vars++avoid)
    simp only [List.mem_append,not_or] at h
    exact h.1
  have hqAll : q∉(a.vars++s.vars++avoid) := by
    intro h
    have e := le_maxVar h
    change maxVar (a.vars++s.vars++avoid)+1+1≤_ at e
    omega
  have hrAll : r∉(a.vars++s.vars++avoid) := by
    intro h
    have e := le_maxVar h
    change maxVar (a.vars++s.vars++avoid)+1+2≤_ at e
    omega
  have hq : q∉a.vars ∧ q∉s.vars := by
    simp only [List.mem_append,not_or] at hqAll
    exact hqAll.1
  have hr : r∉a.vars ∧ r∉s.vars := by
    simp only [List.mem_append,not_or] at hrAll
    exact hrAll.1
  have hqa : q∉avoid := fun h=> hqAll (by simp [h])
  have hra : r∉avoid := fun h=> hrAll (by simp [h])
  have qr : q≠r:=by omega
  have xq : x≠q:=by omega
  have xr : x≠r:=by omega
  let m := Term.succ s
  let P (v : Term) := divStatement q r v m
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,m,divStatement,divBody,L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst,
      Ne.symm xq,Ne.symm xr,term_subst_of_not_mem s x v hx.2]
  have base : D T [] (p.subst0 x .zero) := by
    rw [sub]
    apply divIntro (Q:=.zero) (R:=.zero) qr (by simp [Term.vars]) (by exact hq.2) (by simp [Term.vars]) (by exact hr.2) (by simp [Term.vars])
    have eq : D T [] (.eq .zero (.add (.mul .zero m) .zero)) :=
      eqSymm (eqTrans (lift (.ax (.pa3 (.mul .zero m)))) (liftPA (zero_mul m)))
    exact (under T []).and_intro eq (liftPA (zero_lt_succ s))
  have step : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let b := divBody (.var x) m (.var q) (.var r)
    let er := L2.Form.ex0 r b
    let goal := P (.succ (.var x))
    have hp : D T [p] p := hyp (by simp)
    have targetFresh (v : Nat) (h : v=q ∨ v=r) : v∉goal.freeNumVars := by
      intro hv
      have e:=divStatement_free q r _ _ v hv
      exact h.elim e.1 e.2.1
    have branch : D T ([p,er]++[b]) goal := by
      let Δ := [p,er]++[b]
      let H:=under T Δ
      have hb : D T Δ b := hyp (by simp [Δ])
      have eq : D T Δ (.eq (.var x) (.add (.mul (.var q) m) (.var r))) :=
        mp (H.and_left _ _) hb
      have lt : D T Δ (.lt (.var r) m) := mp (H.and_right _ _) hb
      have cases : D T Δ (.or (.lt (.var r) s) (.eq (.var r) s)) :=
        mp (H.iff_mp (lift (.ax (.ltSucc (.var r) s)))) lt
      have common : D T Δ (.eq (.succ (.var x)) (.add (.mul (.var q) m) (.succ (.var r)))) :=
        eqTrans (congrSucc eq) (eqSymm (lift (.ax (.pa4 (.mul (.var q) m) (.var r)))))
      have keep : D T Δ (.imp (.lt (.var r) s) goal) := by
        apply introImp
        let D' := Δ++[.lt (.var r) s]
        let H' := under T D'
        have eq' : D T D' (.eq (.succ (.var x)) (.add (.mul (.var q) m) (.succ (.var r)))) :=
          weaken common (by intro f hf; exact List.mem_append_left _ hf)
        have lt' : D T D' (.lt (.succ (.var r)) m) :=
          mp (H'.iff_mpr (lift (succLtSucc (.var r) s))) (hyp (by simp [D']))
        exact divIntro qr (by simp [Term.vars,Ne.symm xq]) hq.2
          (by simp [Term.vars,Ne.symm xr]) hr.2 (by simp [Term.vars,Ne.symm qr]) (H'.and_intro eq' lt')
      have roll : D T Δ (.imp (.eq (.var r) s) goal) := by
        apply introImp
        let D' := Δ++[.eq (.var r) s]
        let H' := under T D'
        have e : D T D' (.eq (.var r) s):=hyp (by simp [D'])
        have first : D T D' (.eq (.succ (.var x)) (.add (.mul (.var q) m) (.succ (.var r)))) :=
          weaken common (by intro f hf; exact List.mem_append_left _ hf)
        have second : D T D' (.eq (.add (.mul (.var q) m) (.succ (.var r))) (.add (.mul (.var q) m) m)) :=
          congrAddRight (.mul (.var q) m) (congrSucc e)
        have third : D T D' (.eq (.add (.mul (.var q) m) m) (.mul (.succ (.var q)) m)) :=
          eqSymm (lift (succMul (.var q) m))
        have fourth : D T D' (.eq (.mul (.succ (.var q)) m) (.add (.mul (.succ (.var q)) m) .zero)) :=
          eqSymm (lift (.ax (.pa3 (.mul (.succ (.var q)) m))))
        have e' := eqTrans (eqTrans (eqTrans first second) third) fourth
        have lt' : D T D' (.lt .zero m) := liftPA (zero_lt_succ s)
        exact divIntro qr (by simp [Term.vars,Ne.symm xq]) hq.2
          (by simp [Term.vars,Ne.symm xr]) hr.2 (by simp [Term.vars,Ne.symm qr]) (H'.and_intro e' lt')
      exact mp (H.or_elim keep roll) cases
    have inner : D T ([p]++[er]) goal := by
      apply ex0Elim (hyp (by simp) : D T ([p]++[er]) er)
      · exact branch
      · intro f hf; simp only [List.mem_append,List.mem_singleton] at hf
        rcases hf with rfl|rfl
        · intro h; exact (divStatement_free q r _ _ r h).2.1 rfl
        · simp [er,L2.Form.ex0,L2.Form.freeNumVars]
      · exact targetFresh r (.inr rfl)
    apply ex0Elim hp inner
    · intro f hf
      have e : f=p:=by simpa using hf
      subst f
      intro h
      exact (divStatement_free q r _ _ q h).1 rfl
    · exact targetFresh q (.inl rfl)
  have d : D T [] (.all0 x p) := induction
    (by simp [p,P,divStatement,divBody,L2.Form.ex0,L2.Form.and,IsArith])
    (by simp [p,P,divStatement,divBody,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars])
    (by simp [p,P,divStatement,divBody,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars,Ne.symm xq,Ne.symm xr])
    base step (by simp)
  have f := all0Elim d a (by simp [p,P,divStatement,divBody,L2.Form.ex0,L2.Form.and,SafeSubst0,hq.1,hr.1])
  rw [sub] at f
  exact ⟨q,r,qr,hq.1,hr.1,hq.2,hr.2,hqa,hra,f⟩

theorem divisionSuccessor (a s : Term) :
    ∃ q r : Nat, q≠r ∧ q∉a.vars ∧ r∉a.vars ∧ q∉s.vars ∧ r∉s.vars ∧
      L2Logic.ACA0.Derives T (divStatement q r a (.succ s)) := by
  obtain ⟨q,r,qr,hq,hr,hqs,hrs,_,_,d⟩:=divisionSuccessorAvoid (T:=T) a s []
  exact ⟨q,r,qr,hq,hr,hqs,hrs,d⟩

#print axioms divIntro
#print axioms divisionSuccessor
end L2Logic.ACA0.Context
