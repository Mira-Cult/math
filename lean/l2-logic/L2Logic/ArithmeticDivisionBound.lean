import L2Logic.ArithmeticDivision

/-! Bounded quotient existence for the exact arithmetic form of
division by a successor term. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem ltAddSucc (t u : Term) :
  L2Logic.ACA0.Derives T (.lt t (.succ (.add t u))) := by
  let x:=freshVar t.vars
  have hx : x∉t.vars:=freshVar_not_mem t.vars
  let P (v : Term):=L2.Form.lt t (.succ (.add t v))
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,L2.Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  have b : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact mp (ltRwRight t (congrSucc (eqSymm (lift (.ax (.pa3 t)))))) (liftPA (lt_succ_self t))
  have s : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let H:=under T [p]
    let v:=Term.var x
    have h : D T [p] (P v):=hyp (by simp [p,v])
    have e : D T [p] (.eq (.succ (.succ (.add t v))) (.succ (.add t (.succ v)))) :=
      congrSucc (eqSymm (lift (.ax (.pa4 t v))))
    have step : D T [p] (.lt t (.succ (.succ (.add t v)))) :=
      mp (H.iff_mpr (lift (.ax (.ltSucc t (.succ (.add t v)))))) (H.or_inl h)
    exact mp (ltRwRight t e) step
  have d : D T [] (.all0 x p) := induction trivial trivial trivial b s (by simp)
  have f := all0Elim d u trivial
  rw [sub] at f
  exact f

theorem quotientBound {a q r s : Term} (e : D T Γ (.eq a (.add (.mul q (.succ s)) r))) :
    D T Γ (.lt q (.succ a)) := by
  let z:=Term.mul q s
  have first : D T Γ (.eq (.add (.mul q (.succ s)) r) (.add (.add z q) r)) :=
    congrAddLeft r (lift (.ax (.pa6 q s)))
  have second : D T Γ (.eq (.add (.add z q) r) (.add (.add q z) r)) :=
    congrAddLeft r (lift (addComm z q))
  have third : D T Γ (.eq (.add (.add q z) r) (.add q (.add z r))) := lift (addAssoc q z r)
  have eq := eqTrans (eqTrans (eqTrans e first) second) third
  exact mp (ltRwRight q (congrSucc (eqSymm eq))) (lift (ltAddSucc q (.add z r)))

def boundedDivBody (a m q r : Term) : L2.Form :=
  .and (.lt q (.succ a)) (divBody a m q r)
def boundedDivStatement (q r : Nat) (a m : Term) : L2.Form :=
  .ex0 q (.ex0 r (boundedDivBody a m (.var q) (.var r)))

theorem boundedDivStatement_free (q r : Nat) (a m : Term) (v : Nat)
    (h : v∈(boundedDivStatement q r a m).freeNumVars) : v≠q ∧ v≠r := by
  simp [boundedDivStatement,L2.Form.ex0,L2.Form.freeNumVars] at h
  exact ⟨h.2.1,h.2.2⟩

theorem boundDivision {q r : Nat} {a s : Term} (_qr : q≠r)
    (d : L2Logic.ACA0.Derives T (divStatement q r a (.succ s))) :
    L2Logic.ACA0.Derives T (boundedDivStatement q r a (.succ s)) := by
  let m:=Term.succ s
  let b:=divBody a m (.var q) (.var r)
  let er:=L2.Form.ex0 r b
  let goal:=boundedDivStatement q r a m
  have branch : D T ([er]++[b]) goal := by
    let Δ:=[er]++[b]
    let H:=under T Δ
    have hb : D T Δ b:=hyp (by simp [Δ])
    have he : D T Δ (.eq a (.add (.mul (.var q) m) (.var r))) := H.mp (H.and_left _ _) hb
    have hd : D T Δ (boundedDivBody a m (.var q) (.var r)) := H.and_intro (quotientBound he) hb
    have e : D T Δ (.ex0 r (boundedDivBody a m (.var q) (.var r))) :=
      ex0Intro (s:=.var r) (safeNumSelf _ _) (by simpa only [substNumSelf] using hd)
    exact ex0Intro (s:=.var q) (safeNumSelf _ _) (by simpa only [substNumSelf] using e)
  have h : D T [er] goal := by
    apply ex0Elim (hyp (by simp) : D T [er] er) branch
    · intro f hf
      have e : f=er:=by simpa using hf
      subst f
      simp [er,L2.Form.ex0,L2.Form.freeNumVars]
    · intro h; exact (boundedDivStatement_free q r _ _ r h).2 rfl
  have o : D T [] (.ex0 q er) := lift d
  exact ex0Elim o h (by intro f hf; simp at hf) (by intro hv; exact (boundedDivStatement_free q r _ _ q hv).1 rfl)

theorem boundedDivisionSuccessor (a s : Term) :
    ∃ q r : Nat, q≠r ∧ q∉a.vars ∧ r∉a.vars ∧ q∉s.vars ∧ r∉s.vars ∧
      L2Logic.ACA0.Derives T (boundedDivStatement q r a (.succ s)) := by
  obtain ⟨q,r,qr,hq,hr,hqs,hrs,d⟩:=divisionSuccessor (T:=T) a s
  exact ⟨q,r,qr,hq,hr,hqs,hrs,boundDivision qr d⟩

theorem boundedDivisionSuccessorAvoid (a s : Term) (avoid : List Nat) :
    ∃ q r : Nat, q≠r ∧ q∉a.vars ∧ r∉a.vars ∧ q∉s.vars ∧ r∉s.vars ∧ q∉avoid ∧ r∉avoid ∧
      L2Logic.ACA0.Derives T (boundedDivStatement q r a (.succ s)) := by
  obtain ⟨q,r,qr,hq,hr,hqs,hrs,hqa,hra,d⟩:=divisionSuccessorAvoid (T:=T) a s avoid
  exact ⟨q,r,qr,hq,hr,hqs,hrs,hqa,hra,boundDivision qr d⟩

#print axioms ltAddSucc
#print axioms quotientBound
#print axioms boundedDivisionSuccessor
end L2Logic.ACA0.Context
