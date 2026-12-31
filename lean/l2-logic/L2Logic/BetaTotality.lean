import L2Logic.ArithmeticDivisionBound

/-! Actual object derivability of totality of one Gödel beta lookup for
the very same bounded quotient predicate used by the PA graph compiler.
This is not yet the finite sequence extension theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop}

theorem betaTotalityAvoid (b c i : Term) (avoid : List Nat) (hb11 : 11∉b.vars) (hc11 : 11∉c.vars) (hi11 : 11∉i.vars) :
    ∃ v : Nat, v≠11 ∧ v∉b.vars ∧ v∉c.vars ∧ v∉i.vars ∧ v∉avoid ∧
      L2Logic.ACA0.Derives T (.ex0 v (L2Logic.L2.ofPA (betaForm b c i (.var v)))) := by
  let s:=Term.mul (.add i (.num 1)) c
  let m:=Term.add (.num 1) s
  have hm11 : 11∉m.vars := by simp [m,s,Term.vars,Term.num,hc11,hi11]
  have mEq : D T [] (.eq m (.succ s)) :=
    eqTrans (liftPA (succ_add .zero s)) (congrSucc (liftPA (zero_add s)))
  obtain ⟨q,v,hqv,hqb,hvb,hqs,hvs,hq11,hv11,d⟩:=boundedDivisionSuccessorAvoid (T:=T) b s (11::avoid)
  have hq11' : q≠11:=by simp at hq11; exact hq11.1
  have hv11' : v≠11:=by simp at hv11; exact hv11.1
  have hva : v∉avoid := by simp at hv11; exact hv11.2
  have hqci : q∉i.vars ∧ q∉c.vars := by simpa [s,Term.vars,Term.num,List.mem_append] using hqs
  have hvci : v∉i.vars ∧ v∉c.vars := by simpa [s,Term.vars,Term.num,List.mem_append] using hvs
  let atom:=boundedDivBody b (.succ s) (.var q) (.var v)
  let ev:=L2.Form.ex0 v atom
  let B:=L2Logic.L2.ofPA (betaForm b c i (.var v))
  let goal:=L2.Form.ex0 v B
  have freshGoal (x : Nat) (hx : x=q ∨ x=v) : x∉goal.freeNumVars := by
    intro h
    simp only [goal,L2.Form.ex0,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne] at h
    rcases hx with hx|hx
    · subst x
      have h0 : q∈(L2Logic.L2.ofPA (betaForm b c i (.var v))).freeNumVars := h.1
      rw [L2Logic.ofPA_freeNumVars] at h0
      have h' := freeVars_betaForm_subset h0
      simp [Term.vars,hqv,hqb,hqci.1,hqci.2] at h'
    · subst x; exact h.2 rfl
  have branch : D T ([ev]++[atom]) goal := by
    let Δ:=[ev]++[atom]
    let H:=under T Δ
    have ha : D T Δ atom := hyp (by simp [Δ])
    have qBound : D T Δ (.lt (.var q) (.succ b)) := H.mp (H.and_left _ _) ha
    have db : D T Δ (divBody b (.succ s) (.var q) (.var v)) := H.mp (H.and_right _ _) ha
    have eq : D T Δ (.eq b (.add (.mul (.var q) (.succ s)) (.var v))) := H.mp (H.and_left _ _) db
    have lt : D T Δ (.lt (.var v) (.succ s)) := H.mp (H.and_right _ _) db
    have mEq' : D T Δ (.eq (.succ s) m):=eqSymm (weaken mEq (by simp))
    have eq' := eqTrans eq (congrAddLeft (.var v) (congrMulRight (.var q) mEq'))
    have lt' := mp (ltRwRight (.var v) mEq') lt
    let E := L2.Form.and (.lt (.var 11) (.succ b)) (.eq b (.add (.mul (.var 11) m) (.var v)))
    have eqSub : E.subst0 11 (.var q)=.and (.lt (.var q) (.succ b))
        (.eq b (.add (.mul (.var q) m) (.var v))) := by
      simp [E,L2.Form.and,L2.Form.subst0,Term.subst,term_subst_of_not_mem b 11 _ hb11,
        term_subst_of_not_mem m 11 _ hm11,hv11']
    have dE : D T Δ (E.subst0 11 (.var q)) := by rw [eqSub]; exact H.and_intro qBound eq'
    have eE : D T Δ (.ex0 11 E) := ex0Intro (by simp [E,L2.Form.and,SafeSubst0]) dE
    have dB : D T Δ B := H.and_intro lt' eE
    exact ex0Intro (s:=.var v) (safeNumSelf _ _) (by simpa only [substNumSelf] using dB)
  have inner : D T [ev] goal := by
    apply ex0Elim (hyp (by simp) : D T [ev] ev) branch
    · intro f hf; have e : f=ev:=by simpa using hf
      subst f
      simp [ev,L2.Form.ex0,L2.Form.freeNumVars]
    · exact freshGoal v (.inr rfl)
  have outer : D T [] (.ex0 q ev):=lift d
  have final : D T [] goal :=
    ex0Elim outer inner (by intro f hf; simp at hf) (freshGoal q (.inl rfl))
  exact ⟨v,hv11',hvb,hvci.2,hvci.1,hva,final⟩

theorem betaTotality (b c i : Term) (hb11 : 11∉b.vars) (hc11 : 11∉c.vars) (hi11 : 11∉i.vars) :
    ∃ v : Nat, v≠11 ∧ v∉b.vars ∧ v∉c.vars ∧ v∉i.vars ∧
      L2Logic.ACA0.Derives T (.ex0 v (L2Logic.L2.ofPA (betaForm b c i (.var v)))) := by
  obtain ⟨v,hv11,hvb,hvc,hvi,_,d⟩:=betaTotalityAvoid (T:=T) b c i [] hb11 hc11 hi11
  exact ⟨v,hv11,hvb,hvc,hvi,d⟩

#print axioms betaTotality
end L2Logic.ACA0.Context
