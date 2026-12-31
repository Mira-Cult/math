import L2Logic.PRRecFrameCompiler

/-! Eliminate original recursion trace blocks using fresh numeric
witnesses, retaining the literal base and step graph hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem movesAt {F : RecFrame} {b c k i : Term} (hk : F.I∉k.vars) (hi : F.WitnessClean i)
    (d : D T Γ (F.moves b c k)) (lt : D T Γ (.lt i k)) :
    D T Γ ((F.move b c).subst0 F.I i) := by
  have h := all0Elim d i (by simp [SafeSubst0,moveIndexSafe hi])
  have e : (L2.Form.imp (.lt (.var F.I) k) (F.move b c)).subst0 F.I i=
      .imp (.lt i k) ((F.move b c).subst0 F.I i) := by
    simp [L2.Form.subst0,Term.subst,term_subst_of_not_mem k _ _ hk]
  rw [e] at h
  exact mp h lt

def initAt (F : RecFrame) (b c u : Term) : L2.Form :=
  .and (betaL2 b c .zero u) (F.initial.subst0 F.U u)

def openedMove (F : RecFrame) (b c i u v : Term) : L2.Form :=
  .and (betaL2 b c i u) (.and (betaL2 b c (.succ i) v) (F.stepAt i u v))
def moveInner (F : RecFrame) (b c i u : Term) : L2.Form :=
  .ex0 F.V (F.openedMove b c i u (.var F.V))

theorem withInit {F : RecFrame} (ready : F.Ready) {b c : Term} (hb : F.Clean b) (hc : F.Clean c)
    {goal : L2.Form} (d : D T Γ (F.init b c)) (avoid : List Nat)
    (branch : ∀ u, u∉avoid → F.WitnessClean (.var u) →
      D T (Γ++[F.initAt b c (.var u)]) (betaL2 b c .zero (.var u)) →
      D T (Γ++[F.initAt b c (.var u)]) (F.initial.subst0 F.U (.var u)) →
      D T (Γ++[F.initAt b c (.var u)]) goal) : D T Γ goal := by
  apply withExistsFreshShadow d (F.witnessAvoid++avoid)
  intro u _ hu _ _
  have hU := witnessVar F (fun h=>hu (List.mem_append_left _ h))
  have eu : (F.initBody b c).subst0 F.U (.var u)=F.initAt b c (.var u) := by
    have h11 : F.U≠11:=by have :=ready.1; unfold U; omega
    simp [initBody,initAt,L2.Form.and,L2.Form.subst0,Term.subst,betaSubst _ _ _ _ _ _ h11,
      term_subst_of_not_mem b _ _ (noU hb),term_subst_of_not_mem c _ _ (noU hc)]
  rw [eu]
  let Δ:=Γ++[F.initAt b c (.var u)]
  let H:=under T Δ
  have body : D T Δ (F.initAt b c (.var u)):=hyp (by simp [Δ])
  exact branch u (fun h=>hu (List.mem_append_right _ h)) hU
    (H.mp (H.and_left _ _) body) (H.mp (H.and_right _ _) body)

theorem withMove {F : RecFrame} (ready : F.Ready) {b c i : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hi : F.WitnessClean i)
    {goal : L2.Form} (d : D T Γ ((F.move b c).subst0 F.I i)) (avoid : List Nat)
    (branch : ∀ u v,u∉avoid → v∉avoid → F.WitnessClean (.var u) → F.WitnessClean (.var v) →
      D T (Γ++[F.moveInner b c i (.var u)]++[F.openedMove b c i (.var u) (.var v)]) (betaL2 b c i (.var u)) →
      D T (Γ++[F.moveInner b c i (.var u)]++[F.openedMove b c i (.var u) (.var v)]) (betaL2 b c (.succ i) (.var v)) →
      D T (Γ++[F.moveInner b c i (.var u)]++[F.openedMove b c i (.var u) (.var v)]) (F.stepAt i (.var u) (.var v)) →
      D T (Γ++[F.moveInner b c i (.var u)]++[F.openedMove b c i (.var u) (.var v)]) goal) : D T Γ goal := by
  rw [moveSubI ready hb hc] at d
  apply withExistsFreshShadow d (F.witnessAvoid++avoid)
  intro u _ hu _ _
  have cu:=witnessVar F (fun h=>hu (List.mem_append_left _ h))
  have u11 : F.U≠11:=by have :=ready.1; unfold U; omega
  have v11 : F.V≠11:=by have :=ready.1; unfold V; omega
  have vu : F.V≠F.U:=by unfold V U; omega
  have eU : (L2.Form.ex0 F.V (.and (betaL2 b c i (.var F.U))
      (.and (betaL2 b c (.succ i) (.var F.V)) (F.step.subst0 F.I i)))).subst0 F.U (.var u)=
      F.moveInner b c i (.var u) := by
    unfold moveInner openedMove stepAt
    simp [L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst,vu,betaSubst _ _ _ _ _ _ u11,
      term_subst_of_not_mem b _ _ (noU hb),term_subst_of_not_mem c _ _ (noU hc),
      term_subst_of_not_mem i _ _ (noU hi.1),substNumSelf]
  rw [eU]
  let Δ:=Γ++[F.moveInner b c i (.var u)]
  have ex : D T Δ (F.moveInner b c i (.var u)):=hyp (by simp [Δ])
  apply withExistsFreshShadow ex (F.witnessAvoid++avoid)
  intro v _ hv _ _
  have cv:=witnessVar F (fun h=>hv (List.mem_append_left _ h))
  have eV : (F.openedMove b c i (.var u) (.var F.V)).subst0 F.V (.var v)=
      F.openedMove b c i (.var u) (.var v) := by
    unfold openedMove stepAt
    have un : u≠F.V:=Ne.symm (by simpa [Term.vars] using noV cu.1)
    simp [L2.Form.and,L2.Form.subst0,Term.subst,betaSubst _ _ _ _ _ _ v11,
      term_subst_of_not_mem b _ _ (noV hb),term_subst_of_not_mem c _ _ (noV hc),
      term_subst_of_not_mem i _ _ (noV hi.1),un,substNumSelf]
  rw [eV]
  let Φ:=Δ++[F.openedMove b c i (.var u) (.var v)]
  let H:=under T Φ
  have body : D T Φ (F.openedMove b c i (.var u) (.var v)):=hyp (by simp [Φ])
  have h1 : D T Φ (betaL2 b c i (.var u)):= H.mp (H.and_left _ _) body
  have rest : D T Φ (.and (betaL2 b c (.succ i) (.var v)) (F.stepAt i (.var u) (.var v))) :=
    H.mp (H.and_right _ _) body
  exact branch u v (fun h=>hu (List.mem_append_right _ h)) (fun h=>hv (List.mem_append_right _ h)) cu cv
    h1 (H.mp (H.and_left _ _) rest) (H.mp (H.and_right _ _) rest)

#print axioms withInit
#print axioms withMove
end L2Logic.ACA0.Context.RecFrame
