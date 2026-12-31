import L2Logic.PRRecBase

/-! Constructive successor of the exact finite recursion trace.
The current beta row and a total step graph supply the next value;
the finite CRT beta-extension theorem retains all earlier rows. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem stepExists {F : RecFrame} {k u : Term}
    (hk : F.WitnessClean k) (hu : F.WitnessClean u)
    (total : D T [] (.all0 F.I (.all0 F.U (.ex0 F.V F.step)))) :
    D T Γ (.ex0 F.V ((F.step.subst0 F.I k).subst0 F.U u)) := by
  have d := all0Elim (lift (Γ:=Γ) (show L2Logic.ACA0.Derives T (.all0 F.I (.all0 F.U (.ex0 F.V F.step))) from total)) k (by
    simp [L2.Form.ex0,SafeSubst0,noU hk.1,noV hk.1,safeTermNoBind F.step F.I k hk.2.2])
  have e : (L2.Form.all0 F.U (.ex0 F.V F.step)).subst0 F.I k=
      .all0 F.U (.ex0 F.V (F.step.subst0 F.I k)) := by
    have ui : F.U≠F.I:=by unfold U I; omega
    have vi : F.V≠F.I:=by unfold V I; omega
    simp [L2.Form.ex0,L2.Form.subst0,ui,vi]
  rw [e] at d
  have h := all0Elim d u (by
    have su : SafeSubst0 F.U u (F.step.subst0 F.I k):=by
      apply safeTermNoBind; rw [boundNums_subst]; exact hu.2.2
    simp [L2.Form.ex0,SafeSubst0,noV hu.1,su])
  have e' : (L2.Form.ex0 F.V (F.step.subst0 F.I k)).subst0 F.U u=
      .ex0 F.V ((F.step.subst0 F.I k).subst0 F.U u) := by
    have vu : F.V≠F.U:=by unfold V U; omega
    simp [L2.Form.ex0,L2.Form.subst0,vu]
  rwa [e'] at h

theorem nextState {F : RecFrame} (ready : F.Ready) {k : Term} (hk : F.WitnessClean k)
    (total : D T [] (.all0 F.I (.all0 F.U (.ex0 F.V F.step))))
    (fresh : F.ContextClean Γ) (d : D T Γ (F.stateEx k)) :
    D T Γ (F.stateEx (.succ k)) := by
  apply withState ready hk.1 d F.witnessAvoid
  intro b c _ _ hb hc old
  let Δ:=Γ++[.ex0 F.C (F.state (.var b) (.var F.C) k)]++[F.state (.var b) (.var c) k]
  have fΔ : F.ContextClean Δ:=contextAppend
    (contextAppend fresh (contextOne (innerStateClean ready hb hk.1)))
    (contextOne (stateClean ready hb hc hk.1))
  apply withBetaValue (no11 hb) (no11 hc) (no11 hk.1) F.witnessAvoid
  intro u _ hu
  have cu:=witnessVar F hu
  let E:=Δ++[betaL2 (.var b) (.var c) k (.var u)]
  have fE : F.ContextClean E:=contextAppend fΔ (contextOne (cleanBeta hb hc hk.1 cu.1))
  have current : D T E (betaL2 (.var b) (.var c) k (.var u)):=hyp (by simp [E])
  have existsStep : D T E (.ex0 F.V ((F.step.subst0 F.I k).subst0 F.U (.var u))) :=
    stepExists hk cu total
  apply withExistsFreshShadow existsStep F.witnessAvoid
  intro v _ hv _ _
  have cv:=witnessVar F hv
  let E2:=E++[F.stepAt k (.var u) (.var v)]
  have fE2 : F.ContextClean E2:=contextAppend fE (contextOne (cleanStepAt ready hk.1 cu.1 cv.1))
  have step : D T E2 (F.stepAt k (.var u) (.var v)):=hyp (by simp [E2])
  have cur : D T E2 (betaL2 (.var b) (.var c) k (.var u)):=weaken current (fun f hf=>List.mem_append_left _ hf)
  have old' := old.weaken (Δ:=E2) (fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf))
  apply withBetaExtension (b:=.var b) (c:=.var c) (n:=.succ k) (w:=.var v)
    (no11 hb) (no11 hc) (no11 hk.1) (no11 cv.1) (F.stateEx (.succ k)) F.names
  intro N dist freshN
  let Φ:=N.ctx E2 (.var b) (.var c) (.succ k) (.var v)
  have fΦ : F.ContextClean Φ:=extensionContextClean fE2 hb hc (cleanSucc hk.1) cv.1 freshN
  have dN : D T Φ (N.body (.var b) (.var c) (.succ k) (.var v)):=hyp (by simp [Φ,ExtensionNames.ctx])
  let proof := ExtensionProof.ofDerives dN
  let carry : Carry T Φ F N (.var b) (.var c) k (.var v):=⟨dist,freshN,proof⟩
  have hA:=carry.cleanA
  have hC:=carry.cleanC
  have hR:=carry.freshParts (x:=N.r) (by simp [ExtensionNames.names])
  have oldNow := carry.oldAt (no11 hk.1) (no11 cu.1) hR.2.2.2.1
    (liftPA (lt_succ_self k)) (weaken cur (N.ctxExt _ _ _ _))
  have new := moveAtIntro ready hA hC hk cu cv oldNow proof.endValue (weaken step (N.ctxExt _ _ _ _))
  have st := old'.weaken (Δ:=Φ) (N.ctxExt _ _ _ _)
  exact stateIntro ready hA hC (cleanSucc hk.1)
    ⟨promoteInit ready fΦ carry st.init,promoteMoves ready fΦ hk carry st.moves new⟩

#print axioms nextState
end L2Logic.ACA0.Context.RecFrame
