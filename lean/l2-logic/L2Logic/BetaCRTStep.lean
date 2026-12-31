import L2Logic.BetaCRTInversesStep

/-! Induction step for the literal finite CRT state. The witnesses of
the object existential are opened with dynamically fresh variables. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem invContextClean {F : CRTData} (ready : F.Ready) {P i X U V : Term}
    (hP : F.Clean P) (hi : F.Clean i) (hX : F.Clean X) (hU : F.Clean U) (hV : F.Clean V)
    (fresh : F.ContextClean Γ) : F.ContextClean (F.invContext Γ P i X U V) := by
  apply contextAppend
  · apply contextAppend
    · apply contextAppend fresh
      apply contextOne
      intro z hz
      simp [invCong,congFormula,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,
        hP z hz,hX z hz,modulusClean ready hi z hz,cleanNum (F:=F) 1 z hz]
    · apply contextOne
      intro z hz
      simp [invBody,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,
        hP z hz,hX z hz,hU z hz,modulusClean ready hi z hz,cleanNum (F:=F) 1 z hz]
  · exact contextOne (formCleanEq (cleanAdd (cleanMul hP hX) (cleanMul (modulusClean ready hi) hU))
      (cleanAdd (cleanNum 1) (cleanMul (modulusClean ready hi) hV)))

theorem residueBoundSub {F : CRTData} (ready : F.Ready) {k : Term} (hk : F.Clean k) (r : Term) :
    (L2.Form.and (F.residueAt k (.var F.rName)) (.lt (.var F.rName) (F.modulusAt k))).subst0 F.rName r =
      .and (F.residueAt k r) (.lt r (F.modulusAt k)) := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have h11 : F.rName≠11:=by unfold rName; omega
  simp [residueAt,residue,L2.Form.and,L2.Form.or,L2.Form.subst0,Term.subst,
    betaSubstValue _ _ _ _ _ h11 ⟨noR hb,noR hc,noR hk⟩,
    term_subst_of_not_mem F.n _ _ (noR hn),term_subst_of_not_mem F.w _ _ (noR hw),
    term_subst_of_not_mem k _ _ (noR hk),
    term_subst_of_not_mem (F.modulusAt k) _ _ (noR (modulusClean ⟨big,hb,hc,hn,hw,hC⟩ hk))]

theorem nextState {F : CRTData} (ready : F.Ready) (common : F.CommonReady) {k : Term}
    (hk : F.Clean k) (fresh : F.ContextClean Γ)
    (hcommon : D T Γ (allMultiples F.jCommon F.kCommon (.succ F.n) F.C))
    (bigB : D T Γ (.lt F.b F.C)) (bigW : D T Γ (.lt F.w F.C))
    (bound : D T Γ (.lt k (.succ F.n))) (d : D T Γ (F.stateEx k)) :
    D T Γ (F.stateEx (.succ k)) := by
  apply withState ready hk d []
  intro a p _ _ ha hp st
  let E:=Γ++[.ex0 F.pName (F.state (.var a) (.var F.pName) k)]++[F.state (.var a) (.var p) k]
  have fE : F.ContextClean E :=
    contextAppend (contextAppend fresh (contextOne (innerStateClean ready ha hk)))
      (contextOne (stateClean ready ha hp hk))
  have ext : ∀ f∈Γ,f∈E := fun f h=>List.mem_append_left _ (List.mem_append_left _ h)
  have bd := weaken (Δ:=E) bound ext
  let P:=Term.var p
  have hn:=ready.2.2.2.1
  obtain ⟨big,hb,hc,hn',hw,hC⟩:=ready
  have read : F.Ready:=⟨big,hb,hc,hn',hw,hC⟩
  have j11 : F.rName≠11:=by unfold rName; omega
  have res := residueAvailable (j:=F.rName) j11
    ⟨noR hb,noR hc,noR hn,noR hw,noR hk,noR hC⟩ (no11 hb) (no11 hc) (no11 hk) (no11 hn) (no11 hw)
    (contextNo11 fE) (weaken bigB ext) (weaken bigW ext) bd
  have noshadow : F.rName∉boundNums (.and (F.residueAt k (.var F.rName)) (.lt (.var F.rName) (F.modulusAt k))) := by
    simp [residueAt,residue,L2.Form.and,L2.Form.or,boundNums,rName]
    omega
  apply withExistsFresh res noshadow F.names
  intro r _ fr _ _
  change D T (E++[(L2.Form.and (F.residueAt k (.var F.rName)) (.lt (.var F.rName) (F.modulusAt k))).subst0 F.rName (.var r)]) (F.stateEx (.succ k))
  rw [residueBoundSub read hk]
  let R:=L2.Form.and (F.residueAt k (.var r)) (.lt (.var r) (F.modulusAt k))
  let E2:=E++[R]
  let J:=under T E2
  have hr := cleanVar F fr
  have hrD : D T E2 R:=hyp (by simp [E2])
  have resD := J.mp (J.and_left _ _) hrD
  have rb := J.mp (J.and_right _ _) hrD
  have fE2 : F.ContextClean E2:=contextAppend fE (contextOne
    (formCleanAnd (formCleanResidue read hk hr) (formCleanLt hr (modulusClean read hk))))
  have st' := st.weaken (Δ:=E2) (fun f h=>List.mem_append_left _ h)
  have inv := futureAt read hp hk (indexOfClean hk) st'.inv (notLtSelf _) (weaken bd (fun f h=>List.mem_append_left _ h))
  apply withInverse read hp (indexOfClean hk) inv []
  intro x u v _ _ _ hx hu hv
  let Φ:=F.invContext E2 P k (.var x) (.var u) (.var v)
  let invR:=inverseRecord (T:=T) (Γ:=E2) F P k (.var x) (.var u) (.var v)
  have fΦ : F.ContextClean Φ:=invContextClean read hp hk hx hu hv fE2
  have ex2 : ∀ f∈E2,f∈Φ:=inverseContextExt P k (.var x) (.var u) (.var v)
  have st'' := st'.weaken ex2
  have hcom := weaken (Δ:=Φ) hcommon (fun f hf=>ex2 f (List.mem_append_left _ (ext f hf)))
  apply stateIntro read (cleanPromote read ha hp hx hr hk) (cleanMul hp (modulusClean read hk)) (cleanSucc hk)
  exact ⟨promotePrefix read ha hp hx hr hk fΦ st'' (weaken resD ex2) (weaken rb ex2) invR,
    promoteMultiples read hp hk fΦ st''.mult,
    promoteInverses read common hp hk fΦ st''.inv hcom⟩

#print axioms nextState
end L2Logic.ACA0.Context.CRTData
