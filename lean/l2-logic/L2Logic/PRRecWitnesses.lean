import L2Logic.PRRecScope

/-! Fresh actual witnesses for base and step graph formulas, and
reassembly of the unchanged target recursion trace syntax. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem safeTermNoBind (p : L2.Form) (x : Nat) (t : Term)
    (h : ∀ v∈boundNums p,v∉t.vars) : SafeSubst0 x t p := by
  induction p with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih (fun v hv=>h v (List.mem_append_left _ hv)),jh (fun v hv=>h v (List.mem_append_right _ hv))⟩
  | neg p ih=>exact ih h
  | all1 X p ih=>exact ih h
  | all0 z p ih=>exact .inr ⟨h z (by simp [boundNums]),ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))⟩

namespace RecFrame

def WitnessClean (F : RecFrame) (t : Term) : Prop :=
  F.Clean t ∧ (∀ x∈boundNums F.initial,x∉t.vars) ∧ (∀ x∈boundNums F.step,x∉t.vars)

def witnessAvoid (F : RecFrame) := F.names++boundNums F.initial++boundNums F.step

theorem witnessVar (F : RecFrame) {x : Nat} (hx : x∉F.witnessAvoid) : F.WitnessClean (.var x) := by
  refine ⟨cleanVar F (fun h=>hx (by simp [witnessAvoid,h])),?_,?_⟩
  · intro v hv h
    have e : v=x:=by simpa [Term.vars] using h
    exact hx (by simp [witnessAvoid,e.symm ▸ hv])
  · intro v hv h
    have e : v=x:=by simpa [Term.vars] using h
    exact hx (by simp [witnessAvoid,e.symm ▸ hv])

theorem witnessSucc {F : RecFrame} {x : Term} (h : F.WitnessClean x) : F.WitnessClean (.succ x):=h

def stepAt (F : RecFrame) (k u v : Term) : L2.Form :=
  (((F.step.subst0 F.I k).subst0 F.U u).subst0 F.V v)

theorem initAtIntro {F : RecFrame} (ready : F.Ready) {b c u : Term} (hb : F.Clean b) (hc : F.Clean c)
    (hu : F.WitnessClean u) (beta : D T Γ (betaL2 b c .zero u))
    (base : D T Γ (F.initial.subst0 F.U u)) : D T Γ (F.init b c) := by
  have e : (F.initBody b c).subst0 F.U u =
      .and (betaL2 b c .zero u) (F.initial.subst0 F.U u) := by
    have e11 : F.U≠11:=by have :=ready.1; unfold U; omega
    simp [initBody,L2.Form.and,L2.Form.subst0,Term.subst,betaSubst _ _ _ _ _ _ e11,
      term_subst_of_not_mem b _ _ (noU hb),term_subst_of_not_mem c _ _ (noU hc)]
  apply ex0Intro (s:=u)
  · simp [initBody,L2.Form.and,SafeSubst0,betaSafe _ _ _ _ _ _ (no11 hu.1),safeTermNoBind F.initial F.U u hu.2.1]
  · rw [e]; exact (under T Γ).and_intro beta base

theorem moveSubI {F : RecFrame} (ready : F.Ready) {b c k : Term} (hb : F.Clean b) (hc : F.Clean c) :
    (F.move b c).subst0 F.I k = .ex0 F.U (.ex0 F.V
      (.and (betaL2 b c k (.var F.U)) (.and (betaL2 b c (.succ k) (.var F.V)) (F.step.subst0 F.I k)))) := by
  have i11 : F.I≠11:=by have :=ready.1; unfold I; omega
  have ui : F.U≠F.I:=by unfold U I; omega
  have vi : F.V≠F.I:=by unfold V I; omega
  simp [move,moveBody,L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst,ui,vi,
    betaSubst _ _ _ _ _ _ i11,term_subst_of_not_mem b _ _ (noI hb),term_subst_of_not_mem c _ _ (noI hc)]

theorem moveAtIntro {F : RecFrame} (ready : F.Ready) {b c k u v : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hk : F.WitnessClean k)
    (hu : F.WitnessClean u) (hv : F.WitnessClean v)
    (beta : D T Γ (betaL2 b c k u)) (next : D T Γ (betaL2 b c (.succ k) v))
    (step : D T Γ (F.stepAt k u v)) : D T Γ ((F.move b c).subst0 F.I k) := by
  rw [moveSubI ready hb hc]
  let p:=L2.Form.and (betaL2 b c k u) (.and (betaL2 b c (.succ k) (.var F.V)) ((F.step.subst0 F.I k).subst0 F.U u))
  have u11 : F.U≠11:=by have :=ready.1; unfold U; omega
  have v11 : F.V≠11:=by have :=ready.1; unfold V; omega
  have vu : F.V≠F.U:=by unfold V U; omega
  have eU : (L2.Form.ex0 F.V (.and (betaL2 b c k (.var F.U))
      (.and (betaL2 b c (.succ k) (.var F.V)) (F.step.subst0 F.I k)))).subst0 F.U u=.ex0 F.V p := by
    simp [p,L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst,vu,betaSubst _ _ _ _ _ _ u11,
      term_subst_of_not_mem b _ _ (noU hb),term_subst_of_not_mem c _ _ (noU hc),
      term_subst_of_not_mem k _ _ (noU hk.1)]
  have eV : p.subst0 F.V v=
      .and (betaL2 b c k u) (.and (betaL2 b c (.succ k) v) (F.stepAt k u v)) := by
    simp [p,stepAt,L2.Form.and,L2.Form.subst0,Term.subst,betaSubst _ _ _ _ _ _ v11,
      term_subst_of_not_mem b _ _ (noV hb),term_subst_of_not_mem c _ _ (noV hc),
      term_subst_of_not_mem k _ _ (noV hk.1),term_subst_of_not_mem u _ _ (noV hu.1)]
  apply ex0Intro (s:=u)
  · have su : SafeSubst0 F.U u (F.step.subst0 F.I k) := by
      apply safeTermNoBind; rw [boundNums_subst]; exact hu.2.2
    simp [L2.Form.ex0,L2.Form.and,SafeSubst0,noV hu.1,betaSafe _ _ _ _ _ _ (no11 hu.1),su]
  · rw [eU]
    apply ex0Intro (s:=v)
    · have sv : SafeSubst0 F.V v ((F.step.subst0 F.I k).subst0 F.U u):=by
        apply safeTermNoBind; rw [boundNums_subst,boundNums_subst]; exact hv.2.2
      simp [p,L2.Form.and,SafeSubst0,betaSafe _ _ _ _ _ _ (no11 hv.1),sv]
    · rw [eV]
      exact (under T Γ).and_intro beta ((under T Γ).and_intro next step)

theorem moveIndexSafe {F : RecFrame} {b c k : Term} (hk : F.WitnessClean k) :
    SafeSubst0 F.I k (F.move b c) := by
  simp [move,moveBody,L2.Form.ex0,L2.Form.and,SafeSubst0,noU hk.1,noV hk.1,
    betaSafe _ _ _ _ _ _ (no11 hk.1),safeTermNoBind F.step F.I k hk.2.2]

theorem moveAtEqual {F : RecFrame} {b c k : Term} (hk : F.WitnessClean k)
    (eq : D T Γ (.eq k (.var F.I))) (d : D T Γ ((F.move b c).subst0 F.I k)) :
    D T Γ (F.move b c) := by
  have rule : D T Γ (.imp (.eq k (.var F.I)) (.imp ((F.move b c).subst0 F.I k)
    ((F.move b c).subst0 F.I (.var F.I)))) :=
      lift (.ax (.eqSubst F.I k (.var F.I) (F.move b c) (moveIndexSafe hk) (safeNumSelf _ _)))
  rw [substNumSelf] at rule
  exact mp (mp rule eq) d

#print axioms moveAtIntro
end RecFrame
end L2Logic.ACA0.Context
