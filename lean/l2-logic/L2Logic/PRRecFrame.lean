import L2Logic.PRTotalityComposition
import L2Logic.BetaExtensionAccess
import L2Logic.WeakSubstitution

/-! Literal prefix trace of the existing primitive recursion graph.
Only its final-value conjunct is omitted from the induction invariant. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert

structure RecFrame where
  lo : Nat
  initial : L2.Form
  step : L2.Form

namespace RecFrame
variable {T : L2.Form→Prop} {Γ : List L2.Form}
def B (F : RecFrame) := F.lo
def C (F : RecFrame) := F.lo+1
def I (F : RecFrame) := F.lo+2
def U (F : RecFrame) := F.lo+3
def V (F : RecFrame) := F.lo+4
def names (F : RecFrame) := [11,F.B,F.C,F.I,F.U,F.V]
def Clean (F : RecFrame) (t : Term) := ∀ x∈F.names,x∉t.vars
def Ready (F : RecFrame) :=
  11<F.lo ∧ F.B∉F.initial.freeNumVars ∧ F.C∉F.initial.freeNumVars ∧
    F.I∉F.initial.freeNumVars ∧ F.V∉F.initial.freeNumVars ∧
    F.B∉F.step.freeNumVars ∧ F.C∉F.step.freeNumVars ∧
    IsArith F.initial ∧ IsArith F.step

def initBody (F : RecFrame) (b c : Term) : L2.Form :=
  .and (betaL2 b c .zero (.var F.U)) F.initial
def init (F : RecFrame) (b c : Term) : L2.Form :=
  .ex0 F.U (F.initBody b c)
def moveBody (F : RecFrame) (b c : Term) : L2.Form :=
  .and (betaL2 b c (.var F.I) (.var F.U))
    (.and (betaL2 b c (.succ (.var F.I)) (.var F.V)) F.step)
def move (F : RecFrame) (b c : Term) : L2.Form :=
  .ex0 F.U (.ex0 F.V (F.moveBody b c))
def moves (F : RecFrame) (b c k : Term) : L2.Form :=
  .all0 F.I (.imp (.lt (.var F.I) k) (F.move b c))
def state (F : RecFrame) (b c k : Term) : L2.Form :=
  .and (F.init b c) (F.moves b c k)
def stateEx (F : RecFrame) (k : Term) : L2.Form :=
  .ex0 F.B (.ex0 F.C (F.state (.var F.B) (.var F.C) k))

theorem cleanVar (F : RecFrame) {x : Nat} (hx : x∉F.names) : F.Clean (.var x) := by
  intro y hy
  simp [Term.vars]
  intro e; subst y; exact hx hy
theorem cleanZero (F : RecFrame) : F.Clean .zero := by intro x hx; simp [Term.vars]
theorem cleanSucc {F : RecFrame} {t : Term} (h : F.Clean t) : F.Clean (.succ t) := h
theorem no11 {F : RecFrame} {t : Term} (h : F.Clean t) : 11∉t.vars := h _ (by simp [names])
theorem noB {F : RecFrame} {t : Term} (h : F.Clean t) : F.B∉t.vars := h _ (by simp [names])
theorem noC {F : RecFrame} {t : Term} (h : F.Clean t) : F.C∉t.vars := h _ (by simp [names])
theorem noI {F : RecFrame} {t : Term} (h : F.Clean t) : F.I∉t.vars := h _ (by simp [names])
theorem noU {F : RecFrame} {t : Term} (h : F.Clean t) : F.U∉t.vars := h _ (by simp [names])
theorem noV {F : RecFrame} {t : Term} (h : F.Clean t) : F.V∉t.vars := h _ (by simp [names])

theorem stateArith (F : RecFrame) (ready : F.Ready) (b c k : Term) :
    IsArith (F.state b c k) := by
  simp [state,init,initBody,moves,move,moveBody,betaL2,PALogic.Spec.TraceEncoding.betaForm,
    PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,ofPA,
    L2.Form.ex0,L2.Form.and,IsArith,ready.2.2.2.2.2.2.2]

theorem stateSubst (F : RecFrame) (b c k : Term) (x : Nat) (t : Term)
    (x11 : x≠11) (xi : x≠F.I) (xu : x≠F.U) (xv : x≠F.V)
    (xb : x∉F.initial.freeNumVars) (xs : x∉F.step.freeNumVars) :
    (F.state b c k).subst0 x t=F.state (b.subst x t) (c.subst x t) (k.subst x t) := by
  simp [state,init,initBody,moves,move,moveBody,L2.Form.and,L2.Form.ex0,L2.Form.subst0,Term.subst,
    betaSubst _ _ _ _ _ _ x11,Ne.symm xi,Ne.symm xu,Ne.symm xv,
    substNumFresh _ _ _ xb,substNumFresh _ _ _ xs]

theorem stateSafe (F : RecFrame) (b c k : Term) (x : Nat) {t : Term}
    (xb : x∉F.initial.freeNumVars) (xs : x∉F.step.freeNumVars)
    (h : F.Clean t) : WeakSafe x t (F.state b c k) := by
  simp [state,init,initBody,moves,move,moveBody,L2.Form.and,L2.Form.ex0,WeakSafe,
    noI h,noU h,noV h,weakOfFresh _ _ _ xb,weakOfFresh _ _ _ xs,
    weakOfSafe (betaSafe _ _ _ _ _ _ (no11 h))]

theorem stateSubB (F : RecFrame) (ready : F.Ready) (c k b : Term) (hc : F.B∉c.vars) (hk : F.B∉k.vars) :
    (F.state (.var F.B) c k).subst0 F.B b=F.state b c k := by
  rw [stateSubst F _ _ _ _ _ (by have :=ready.1; unfold B; omega)
    (by simp [B,I]) (by simp [B,U]) (by simp [B,V]) ready.2.1 ready.2.2.2.2.2.1]
  simp [Term.subst,term_subst_of_not_mem c _ _ hc,term_subst_of_not_mem k _ _ hk]

theorem stateSubC (F : RecFrame) (ready : F.Ready) (b k c : Term) (hb : F.Clean b) (hk : F.Clean k) :
    (F.state b (.var F.C) k).subst0 F.C c=F.state b c k := by
  rw [stateSubst F _ _ _ _ _ (by have :=ready.1; unfold C; omega)
    (by unfold C I; omega) (by unfold C U; omega) (by unfold C V; omega)
    ready.2.2.1 ready.2.2.2.2.2.2.1]
  simp [Term.subst,term_subst_of_not_mem b _ _ (noC hb),term_subst_of_not_mem k _ _ (noC hk)]

structure StateProof (T : L2.Form→Prop) (Γ : List L2.Form) (F : RecFrame) (b c k : Term) : Prop where
  init : D T Γ (F.init b c)
  moves : D T Γ (F.moves b c k)

theorem StateProof.ofDerives {F : RecFrame} {b c k : Term} (d : D T Γ (F.state b c k)) :
    StateProof T Γ F b c k :=
  ⟨(under T Γ).mp ((under T Γ).and_left _ _) d,(under T Γ).mp ((under T Γ).and_right _ _) d⟩

theorem StateProof.toDerives {F : RecFrame} {b c k : Term} (d : StateProof T Γ F b c k) :
    D T Γ (F.state b c k) := (under T Γ).and_intro d.init d.moves

theorem StateProof.weaken {F : RecFrame} {b c k : Term} {Δ : List L2.Form}
    (d : StateProof T Γ F b c k) (h : ∀ p∈Γ,p∈Δ) : StateProof T Δ F b c k :=
  ⟨Context.weaken d.init h,Context.weaken d.moves h⟩

theorem stateIntro {F : RecFrame} (ready : F.Ready) {b c k : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hk : F.Clean k)
    (d : StateProof T Γ F b c k) : D T Γ (F.stateEx k) := by
  have e : D T Γ (.ex0 F.C (F.state b (.var F.C) k)) := by
    apply ex0IntroWeak (t:=c) (stateSafe F _ _ _ _ ready.2.2.1 ready.2.2.2.2.2.2.1 hc)
    rw [stateSubC F ready b k c hb hk]
    exact d.toDerives
  apply ex0IntroWeak (t:=b)
  · simp [L2.Form.ex0,WeakSafe,noC hb,stateSafe F _ _ _ _ ready.2.1 ready.2.2.2.2.2.1 hb]
  · have hs : (L2.Form.ex0 F.C (F.state (.var F.B) (.var F.C) k)).subst0 F.B b=
        .ex0 F.C (F.state b (.var F.C) k) := by
      simp only [L2.Form.ex0,L2.Form.subst0,ite_eq_right (by simp [B,C] : F.C≠F.B)]
      rw [stateSubB F ready _ k b (by simp [Term.vars,B,C]) (noB hk)]
    rwa [hs]

theorem withState {F : RecFrame} (ready : F.Ready) {k : Term} (hk : F.Clean k)
    {goal : L2.Form} (d : D T Γ (F.stateEx k)) (avoid : List Nat)
    (branch : ∀ b c, b∉avoid → c∉avoid → F.Clean (.var b) → F.Clean (.var c) →
      StateProof T (Γ++[.ex0 F.C (F.state (.var b) (.var F.C) k)]++[F.state (.var b) (.var c) k])
        F (.var b) (.var c) k →
      D T (Γ++[.ex0 F.C (F.state (.var b) (.var F.C) k)]++[F.state (.var b) (.var c) k]) goal) :
    D T Γ goal := by
  apply withExistsFreshShadow d (F.names++avoid)
  intro b _ fb _ _
  have cb:=cleanVar F (fun h=>fb (List.mem_append_left _ h))
  have eB : (L2.Form.ex0 F.C (F.state (.var F.B) (.var F.C) k)).subst0 F.B (.var b)=
      .ex0 F.C (F.state (.var b) (.var F.C) k) := by
    simp only [L2.Form.ex0,L2.Form.subst0,ite_eq_right (by simp [B,C] : F.C≠F.B)]
    rw [stateSubB F ready _ k _ (by simp [Term.vars,B,C]) (noB hk)]
  rw [eB]
  let E:=L2.Form.ex0 F.C (F.state (.var b) (.var F.C) k)
  have de : D T (Γ++[E]) E:=hyp (by simp)
  apply withExistsFreshShadow de (F.names++avoid)
  intro c _ fc _ _
  have cc:=cleanVar F (fun h=>fc (List.mem_append_left _ h))
  rw [stateSubC F ready (.var b) k (.var c) cb hk]
  exact branch b c (fun h=>fb (List.mem_append_right _ h)) (fun h=>fc (List.mem_append_right _ h)) cb cc
    (.ofDerives (hyp (by simp)))

#print axioms stateIntro
#print axioms withState
end RecFrame
end L2Logic.ACA0.Context
