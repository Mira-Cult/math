import L2Logic.PRRecInduction

/-! The final-value conjunct of the original PR recursion formula,
with exact existential reassembly and a fresh output specialization. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def last (F : RecFrame) (b c k out : Term) : L2.Form :=
  .ex0 F.I (.ex0 F.U (.and (.eq (.var F.I) k)
    (.and (betaL2 b c (.var F.I) (.var F.U)) (.eq (.var F.U) out))))
def fullBody (F : RecFrame) (b c k out : Term) : L2.Form :=
  .and (F.init b c) (.and (F.moves b c k) (F.last b c k out))
def full (F : RecFrame) (k out : Term) : L2.Form :=
  .ex0 F.B (.ex0 F.C (F.fullBody (.var F.B) (.var F.C) k out))

theorem lastIntro {F : RecFrame} (ready : F.Ready) {b c k out : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hk : F.Clean k) (ho : F.Clean out)
    (d : D T Γ (betaL2 b c k out)) : D T Γ (F.last b c k out) := by
  apply ex0Intro (s:=k)
  · simp [L2.Form.ex0,L2.Form.and,SafeSubst0,noU hk,betaSafe _ _ _ _ _ _ (no11 hk)]
  · have i11 : F.I≠11:=by have :=ready.1; unfold I; omega
    have ui : F.U≠F.I:=by unfold U I; omega
    have e : (L2.Form.ex0 F.U (.and (.eq (.var F.I) k)
       (.and (betaL2 b c (.var F.I) (.var F.U)) (.eq (.var F.U) out)))).subst0 F.I k =
       .ex0 F.U (.and (.eq k k) (.and (betaL2 b c k (.var F.U)) (.eq (.var F.U) out))) := by
      simp [L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst,ui,betaSubst _ _ _ _ _ _ i11,
        term_subst_of_not_mem b _ _ (noI hb),term_subst_of_not_mem c _ _ (noI hc),
        term_subst_of_not_mem k _ _ (noI hk),term_subst_of_not_mem out _ _ (noI ho)]
    rw [e]
    apply ex0Intro (s:=out)
    · simp [L2.Form.and,SafeSubst0,betaSafe _ _ _ _ _ _ (no11 ho)]
    · have u11 : F.U≠11:=by have :=ready.1; unfold U; omega
      simp [L2.Form.and,L2.Form.subst0,Term.subst,betaSubst _ _ _ _ _ _ u11,
        term_subst_of_not_mem b _ _ (noU hb),term_subst_of_not_mem c _ _ (noU hc),
        term_subst_of_not_mem k _ _ (noU hk),term_subst_of_not_mem out _ _ (noU ho)]
      exact (under T Γ).and_intro (eqRefl k) ((under T Γ).and_intro d (eqRefl out))

theorem fullSubst (F : RecFrame) (b c k out : Term) (x : Nat) (t : Term)
    (x11 : x≠11) (xi : x≠F.I) (xu : x≠F.U) (xv : x≠F.V)
    (xb : x∉F.initial.freeNumVars) (xs : x∉F.step.freeNumVars) :
    (F.fullBody b c k out).subst0 x t=F.fullBody (b.subst x t) (c.subst x t) (k.subst x t) (out.subst x t) := by
  simp [fullBody,init,initBody,moves,move,moveBody,last,L2.Form.and,L2.Form.ex0,L2.Form.subst0,Term.subst,
    betaSubst _ _ _ _ _ _ x11,Ne.symm xi,Ne.symm xu,Ne.symm xv,
    substNumFresh _ _ _ xb,substNumFresh _ _ _ xs]

theorem fullSafe (F : RecFrame) (b c k out : Term) (x : Nat) {t : Term}
    (xb : x∉F.initial.freeNumVars) (xs : x∉F.step.freeNumVars) (h : F.Clean t) :
    WeakSafe x t (F.fullBody b c k out) := by
  simp [fullBody,init,initBody,moves,move,moveBody,last,L2.Form.and,L2.Form.ex0,WeakSafe,
    noI h,noU h,noV h,weakOfFresh _ _ _ xb,weakOfFresh _ _ _ xs,
    weakOfSafe (betaSafe _ _ _ _ _ _ (no11 h))]

theorem fullIntro {F : RecFrame} (ready : F.Ready) {b c k out : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hk : F.Clean k) (ho : F.Clean out)
    (st : StateProof T Γ F b c k) (d : D T Γ (betaL2 b c k out)) :
    D T Γ (F.full k out) := by
  let H:=under T Γ
  have body : D T Γ (F.fullBody b c k out):=H.and_intro st.init (H.and_intro st.moves (lastIntro ready hb hc hk ho d))
  have subC : (F.fullBody b (.var F.C) k out).subst0 F.C c=F.fullBody b c k out := by
    rw [fullSubst F _ _ _ _ _ _ (by have :=ready.1; unfold C; omega)
      (by unfold C I; omega) (by unfold C U; omega) (by unfold C V; omega)
      ready.2.2.1 ready.2.2.2.2.2.2.1]
    simp [Term.subst,term_subst_of_not_mem b _ _ (noC hb),
      term_subst_of_not_mem k _ _ (noC hk),term_subst_of_not_mem out _ _ (noC ho)]
  have inner : D T Γ (.ex0 F.C (F.fullBody b (.var F.C) k out)) :=
    ex0IntroWeak (t:=c) (fullSafe F _ _ _ _ _ ready.2.2.1 ready.2.2.2.2.2.2.1 hc)
      (by rw [subC]; exact body)
  apply ex0IntroWeak (t:=b)
  · simp [L2.Form.ex0,WeakSafe,noC hb,fullSafe F _ _ _ _ _ ready.2.1 ready.2.2.2.2.2.1 hb]
  · have subB : (L2.Form.ex0 F.C (F.fullBody (.var F.B) (.var F.C) k out)).subst0 F.B b=
        .ex0 F.C (F.fullBody b (.var F.C) k out) := by
      simp only [L2.Form.ex0,L2.Form.subst0,ite_eq_right (by simp [B,C] : F.C≠F.B)]
      rw [fullSubst F _ _ _ _ _ _ (by have :=ready.1; unfold B; omega)
        (by simp [B,I]) (by simp [B,U]) (by simp [B,V]) ready.2.1 ready.2.2.2.2.2.1]
      simp only [Term.subst,ite_true,term_subst_of_not_mem k _ _ (noB hk),term_subst_of_not_mem out _ _ (noB ho)]
      rw [ite_eq_right (by simp [B,C] : F.C≠F.B)]
    rwa [subB]

theorem betaNoFree {b c i r : Term} {x : Nat}
    (hb : x∉b.vars) (hc : x∉c.vars) (hi : x∉i.vars) (hr : x∉r.vars) :
    x∉(betaL2 b c i r).freeNumVars := by
  intro h
  rcases betaFreeSubset h with e|e|e|e
  · exact hb e
  · exact hc e
  · exact hi e
  · exact hr e

theorem fullOutSubst (F : RecFrame) {k v : Term} {y : Nat}
    (yk : y∉k.vars) (yb : y∉F.initial.freeNumVars) (ys : y∉F.step.freeNumVars)
    (yn : y<F.lo) :
    (F.full k (.var y)).subst0 y v=F.full k v := by
  have yB : F.B≠y:=by unfold B; omega
  have yC : F.C≠y:=by unfold C; omega
  have yI : F.I≠y:=by unfold I; omega
  have yU : F.U≠y:=by unfold U; omega
  have yV : F.V≠y:=by unfold V; omega
  have fB : y∉(Term.var F.B).vars:=by simp [Term.vars,Ne.symm yB]
  have fC : y∉(Term.var F.C).vars:=by simp [Term.vars,Ne.symm yC]
  have fI : y∉(Term.var F.I).vars:=by simp [Term.vars,Ne.symm yI]
  have fU : y∉(Term.var F.U).vars:=by simp [Term.vars,Ne.symm yU]
  have fV : y∉(Term.var F.V).vars:=by simp [Term.vars,Ne.symm yV]
  have f0 := betaNoFree (b:=.var F.B) (c:=.var F.C) (i:=.zero) (r:=.var F.U) fB fC (by simp [Term.vars]) fU
  have f1 := betaNoFree (b:=.var F.B) (c:=.var F.C) (i:=.var F.I) (r:=.var F.U) fB fC fI fU
  have f2 := betaNoFree (b:=.var F.B) (c:=.var F.C) (i:=.succ (.var F.I)) (r:=.var F.V) fB fC fI fV
  simp [full,fullBody,init,initBody,moves,move,moveBody,last,L2.Form.ex0,L2.Form.and,L2.Form.subst0,
    Term.subst,yB,yC,yI,yU,yV,term_subst_of_not_mem k _ _ yk,
    substNumFresh _ _ _ f0,substNumFresh _ _ _ f1,substNumFresh _ _ _ f2,
    substNumFresh _ _ _ yb,substNumFresh _ _ _ ys]

theorem fullOutSafe (F : RecFrame) {k v : Term} {y : Nat}
    (yb : y∉F.initial.freeNumVars) (ys : y∉F.step.freeNumVars) (hv : F.Clean v) :
    WeakSafe y v (F.full k (.var y)) := by
  simp [full,L2.Form.ex0,WeakSafe,noB hv,noC hv,fullSafe F _ _ _ _ _ yb ys hv]

theorem fullAtStage {F : RecFrame} (ready : F.Ready) {k : Term} (hk : F.WitnessClean k)
    {y : Nat} (yn : y<F.lo) (yk : y∉k.vars) (yb : y∉F.initial.freeNumVars) (ys : y∉F.step.freeNumVars)
    (d : D T Γ (F.stateEx k)) :
    D T Γ (.ex0 y (F.full k (.var y))) := by
  apply withState ready hk.1 d F.witnessAvoid
  intro b c _ _ hb hc st
  apply withBetaValue (no11 hb) (no11 hc) (no11 hk.1) F.witnessAvoid
  intro v _ fv
  have cv:=witnessVar F fv
  have st' := st.weaken (fun f hf=>List.mem_append_left [betaL2 (.var b) (.var c) k (.var v)] hf)
  have d := fullIntro ready hb hc hk.1 cv.1 st' (hyp (by simp))
  apply ex0IntroWeak (t:=.var v) (fullOutSafe F yb ys cv.1)
  rwa [fullOutSubst F yk yb ys yn]

#print axioms fullIntro
#print axioms fullAtStage
end L2Logic.ACA0.Context.RecFrame
