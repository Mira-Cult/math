import L2Logic.ArithmeticDivisionBound

/-! Actual source derivation of a positive additive difference from
strict inequality. This supplies the ordered-semiring reasoning needed
for uniqueness of remainders. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop}

def difference (d : Nat) (t u : Term) : L2.Form :=
  .ex0 d (.eq u (.add t (.succ (.var d))))

theorem difference_free (d : Nat) (t u : Term) (v : Nat) (h : v∈(difference d t u).freeNumVars) :
    v≠d ∧ (v∈t.vars ∨ v∈u.vars) := by
  simp [difference,L2.Form.ex0,L2.Form.freeNumVars,Term.vars] at h
  exact h.elim (fun h=>⟨h.2,.inr h.1⟩) (fun h=>⟨h.2,.inl h.1⟩)

theorem differenceIntro {T : L2.Form→Prop} {Γ : List L2.Form} {d : Nat} {t u e : Term}
    (hd : d∉t.vars ∧ d∉u.vars)
    (h : D T Γ (.eq u (.add t (.succ e)))) : D T Γ (difference d t u) := by
  apply ex0Intro (s:=e)
  · trivial
  · simpa [L2.Form.subst0,Term.subst,term_subst_of_not_mem t d e hd.1,term_subst_of_not_mem u d e hd.2] using h

theorem ltWitnessAvoid (t u : Term) (avoid : List Nat) :
    ∃ d : Nat, d∉t.vars ∧ d∉u.vars ∧ d∉avoid ∧
      L2Logic.ACA0.Derives T (.imp (.lt t u) (difference d t u)) := by
  let x:=freshVar (t.vars++u.vars++avoid)
  let d:=x+1
  have hx : x∉t.vars := by
    have h:=freshVar_not_mem (t.vars++u.vars++avoid)
    simp only [List.mem_append,not_or] at h
    exact h.1.1
  have hdAll : d∉(t.vars++u.vars++avoid) := by
    intro h
    have e:=le_maxVar h
    change maxVar (t.vars++u.vars++avoid)+1+1≤_ at e
    omega
  have hd : d∉t.vars ∧ d∉u.vars := by
    simp only [List.mem_append,not_or] at hdAll
    exact hdAll.1
  have hda : d∉avoid:=fun h=>hdAll (by simp [h])
  have xd : x≠d:=by omega
  let P (v : Term) := L2.Form.imp (.lt t v) (difference d t v)
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,difference,L2.Form.ex0,L2.Form.subst0,Term.subst,Ne.symm xd,term_subst_of_not_mem t x v hx]
  have base : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact (under T []).mp ((under T []).ex_falso _ _) (lift (.ax (.ltZero t)))
  have step : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    let L:=L2.Form.lt t v
    let E:=L2.Form.eq t v
    let goal:=difference d t (.succ v)
    let H:=under T [p]
    have a : D T [p] (.imp L goal) := by
      apply introImp
      let Δ:=[p]++[L]
      let b:=L2.Form.eq v (.add t (.succ (.var d)))
      have hp : D T Δ p:=hyp (by simp [Δ])
      have hl : D T Δ L:=hyp (by simp [Δ])
      have premise : D T Δ (.ex0 d b) := mp hp hl
      have br : D T (Δ++[b]) goal := by
        let D':=Δ++[b]
        have h : D T D' b := hyp (by simp [D'])
        have e : D T D' (.eq (.succ v) (.add t (.succ (.succ (.var d))))) :=
          eqTrans (congrSucc h) (eqSymm (lift (.ax (.pa4 t (.succ (.var d))))))
        exact differenceIntro (e:=.succ (.var d)) ⟨hd.1,by simp [v,Term.vars,Ne.symm xd]⟩ e
      exact ex0Elim premise br (by
        intro f hf
        simp only [List.mem_append,List.mem_singleton] at hf
        rcases hf with rfl|rfl
        · simp [p,P,difference,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,hd.1,Ne.symm xd]
        · simp [L,v,L2.Form.freeNumVars,Term.vars,hd.1,Ne.symm xd])
        (by intro h; exact (difference_free d _ _ d h).1 rfl)
    have b : D T [p] (.imp E goal) := by
      apply introImp
      let D' := [p]++[E]
      have h : D T D' E := hyp (by simp [D'])
      have e : D T D' (.eq (.succ v) (.add t (.succ .zero))) :=
        eqTrans (congrSucc (eqSymm h))
          (eqSymm (eqTrans (lift (.ax (.pa4 t .zero))) (congrSucc (lift (.ax (.pa3 t))))))
      exact differenceIntro (e:=.zero) ⟨hd.1,by simp [v,Term.vars,Ne.symm xd]⟩ e
    exact H.imp_syl (H.iff_mp (lift (.ax (.ltSucc t v)))) (H.or_elim a b)
  have proof : D T [] (.all0 x p) := induction
    (by simp [p,P,difference,L2.Form.ex0,IsArith])
    (by simp [p,P,difference,L2.Form.ex0,SafeSubst0,Term.vars])
    (by simp [p,P,difference,L2.Form.ex0,SafeSubst0,Term.vars,Ne.symm xd])
    base step (by simp)
  have h:=all0Elim proof u (by simp [p,P,difference,L2.Form.ex0,SafeSubst0,hd.2])
  rw [sub] at h
  exact ⟨d,hd.1,hd.2,hda,h⟩

#print axioms ltWitnessAvoid
end L2Logic.ACA0.Context
