import L2Logic.BetaCRTExtension

/-! Gödel beta sequence extension in the original arithmetic fragment
of ACA0. The final existential binders are fresh for arbitrary supplied
names; every previous beta value is retained, and the specified new
value occupies the next slot. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem extensionSubA (F : CRTData) (ready : F.Ready) (A : Term) :
    (F.extensionBody (.var F.aName)).subst0 F.aName A=F.extensionBody A := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have a11 : F.aName≠11:=by unfold aName; omega
  have ai : F.aName≠F.iName:=by unfold aName iName; omega
  have ar : F.aName≠F.rName:=by unfold aName rName; omega
  simp [extensionBody,L2.Form.and,L2.Form.subst0,Term.subst,Ne.symm ai,Ne.symm ar,
    betaSubst _ _ _ _ _ _ a11,term_subst_of_not_mem F.b _ _ (noA hb),
    term_subst_of_not_mem F.c _ _ (noA hc),term_subst_of_not_mem F.n _ _ (noA hn),
    term_subst_of_not_mem F.w _ _ (noA hw),term_subst_of_not_mem F.C _ _ (noA hC)]

theorem extensionExists (F : CRTData) (ready : F.Ready) (common : F.CommonReady)
    (fresh : F.ContextClean Γ)
    (hcommon : D T Γ (allMultiples F.jCommon F.kCommon (.succ F.n) F.C))
    (bigB : D T Γ (.lt F.b F.C)) (bigW : D T Γ (.lt F.w F.C)) :
    D T Γ (.ex0 F.aName (F.extensionBody (.var F.aName))) := by
  have state := finalState F ready common fresh hcommon bigB bigW
  apply withState ready (cleanSucc ready.2.2.2.1) state []
  intro a p _ _ ha hp st
  let Δ:=Γ++[.ex0 F.pName (F.state (.var a) (.var F.pName) (.succ F.n))]++
    [F.state (.var a) (.var p) (.succ F.n)]
  have fΔ : F.ContextClean Δ:=contextAppend
    (contextAppend fresh (contextOne (innerStateClean ready ha (cleanSucc ready.2.2.2.1))))
    (contextOne (stateClean ready ha hp (cleanSucc ready.2.2.2.1)))
  have out := extensionFromPrefix ready ha fΔ st.pref
  apply ex0Intro (s:=.var a)
  · simp [extensionBody,L2.Form.and,SafeSubst0,betaSafe _ _ _ _ _ _ (no11 ha),noI ha,noR ha]
  · rwa [extensionSubA F ready]

end L2Logic.ACA0.Context.CRTData

namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls LogicCommon.Hilbert CRTData
variable {T : L2.Form→Prop}

/-- The actual beta-extension formula; the four binder numbers are
chosen externally to avoid capture. -/
def betaExtensionFormula (a z i r : Nat) (b c n w : Term) : L2.Form :=
  .ex0 z (.ex0 a (.and (betaL2 (.var a) (.var z) n w)
    (.all0 i (.imp (.lt (.var i) n)
      (.all0 r (.imp (betaL2 b c (.var i) (.var r))
        (betaL2 (.var a) (.var z) (.var i) (.var r))))))))

theorem betaExtension (b c n w : Term)
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hn : 11∉n.vars) (hw : 11∉w.vars)
    (avoid : List Nat) :
    ∃ a z i r : Nat, a≠z ∧ a≠i ∧ a≠r ∧ z≠i ∧ z≠r ∧ i≠r ∧
      a∉11::(b.vars++c.vars++n.vars++w.vars++avoid) ∧
      z∉11::(b.vars++c.vars++n.vars++w.vars++avoid) ∧
      i∉11::(b.vars++c.vars++n.vars++w.vars++avoid) ∧
      r∉11::(b.vars++c.vars++n.vars++w.vars++avoid) ∧
      L2Logic.ACA0.Derives T (betaExtensionFormula a z i r b c n w) := by
  let vs:=11::(b.vars++c.vars++n.vars++w.vars++avoid)
  obtain ⟨z,j,k,zj,zk,jk,fz,fj,fk,d⟩ := commonMultiple (T:=T) (.add b w) (.succ n) vs
  let base:=freshVar (z::j::k::vs)
  let F : CRTData:=⟨b,c,n,w,.var z,base,j,k⟩
  have big (u : Nat) (h : u∈z::j::k::vs) : u<base := by
    have h' := le_maxVar h
    change u < maxVar (z::j::k::vs)+1
    omega
  have jb : j<base:=big _ (by simp)
  have kb : k<base:=big _ (by simp)
  have zb : z<base:=big _ (by simp)
  have b11 : 11<base:=big _ (by simp [vs])
  have freshAt (u : Nat) (h : base≤u) : u∉vs := by
    intro hu
    have :=big u (by simp [hu])
    omega
  have cleanInput (t : Term) (ht : ∀ u∈t.vars,u∈vs) (h11 : 11∉t.vars) : F.Clean t := by
    intro u hu h
    have hv:=ht u h
    simp only [CRTData.names,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with h0|ha|hp|hi|hr|hd|hx|hu|hv'|hj|hk
    · exact h11 (h0 ▸ h)
    all_goals first
    | exact fj (by simpa [F,hj] using hv)
    | exact fk (by simpa [F,hk] using hv)
    | exact freshAt u (by simp_all [F,CRTData.aName,CRTData.pName,CRTData.iName,CRTData.rName,
          CRTData.dName,CRTData.xName,CRTData.uName,CRTData.vName]) hv
  have cb := cleanInput b (fun u h=>by simp [vs,h]) hb
  have cc := cleanInput c (fun u h=>by simp [vs,h]) hc
  have cn := cleanInput n (fun u h=>by simp [vs,h]) hn
  have cw := cleanInput w (fun u h=>by simp [vs,h]) hw
  have cz : F.Clean (.var z) := by
    intro u hu hv
    have e : u=z:=by simpa [Term.vars] using hv
    subst u
    simp [F,CRTData.names,CRTData.aName,CRTData.pName,CRTData.iName,CRTData.rName,
      CRTData.dName,CRTData.xName,CRTData.uName,CRTData.vName] at hu
    have z11 : z≠11:=fun e'=>fz (by simp [vs,e'])
    omega
  have ready : F.Ready:=⟨b11,cb,cc,cn,cw,cz⟩
  have common : F.CommonReady:=⟨jb,kb,jk⟩
  refine ⟨F.aName,z,F.iName,F.rName,?_,?_,?_,?_,?_,?_,?_,fz,?_,?_,?_⟩
  · simpa [F,CRTData.aName] using (Ne.symm (Nat.ne_of_lt zb))
  · simp [CRTData.aName,CRTData.iName]
  · simp [CRTData.aName,CRTData.rName]
  · unfold CRTData.iName; change z≠base+2; omega
  · unfold CRTData.rName; change z≠base+3; omega
  · unfold CRTData.iName CRTData.rName; omega
  · exact freshAt _ (by simp [F,CRTData.aName])
  · exact freshAt _ (by simp [F,CRTData.iName])
  · exact freshAt _ (by simp [F,CRTData.rName])
  change D T [] (betaExtensionFormula F.aName z F.iName F.rName b c n w)
  apply ex0Elim (lift d)
  · let g:=commonBody j k (.add b w) (.succ n) (.var z)
    let Δ:=[g]
    have h : D T Δ g:=hyp (by simp [Δ])
    let H:=under T Δ
    have hbig : D T Δ (.lt (.add b w) (.var z)) := H.mp (H.and_left _ _) h
    have hcom : D T Δ (allMultiples F.jCommon F.kCommon (.succ F.n) F.C) :=
      H.mp (H.and_right _ _) h
    have fΔ : F.ContextClean Δ := by
      apply contextOne
      intro u hu
      have hbu:=cb u hu
      have hwu:=cw u hu
      have hnu:=cn u hu
      have hzu:=cz u hu
      simp [g,commonBody,divides,L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,
        hbu,hwu,hnu] at *
      refine ⟨hzu,?_⟩
      intro e ne
      rcases e with e|e|e
      · exact False.elim (hzu e)
      · exact False.elim (ne e)
      · exact e
    have out := extensionExists F ready common fΔ hcom (ltAddElimLeft hbig) (ltAddElimRight hbig)
    change D T Δ (.ex0 z (.ex0 F.aName (F.extensionBody (.var F.aName))))
    apply ex0Intro (s:=.var z)
    · apply safeVarOfNoBind
      have z11 : z≠11:=fun e=>fz (by simp [vs,e])
      simp [extensionBody,L2.Form.ex0,L2.Form.and,boundNums,F,CRTData.aName,CRTData.iName,CRTData.rName,z11]
      omega
    · rwa [substNumSelf]
  · simp
  · have hzb : z∉b.vars := fun e=>fz (by simp [vs,e])
    have hzc : z∉c.vars := fun e=>fz (by simp [vs,e])
    have hzn : z∉n.vars := fun e=>fz (by simp [vs,e])
    have hzw : z∉w.vars := fun e=>fz (by simp [vs,e])
    simp [betaExtensionFormula,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,betaL2,betaForm,
      PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,ofPA,
      Term.vars,Term.num,hzb,hzc,hzn,hzw]

#print axioms betaExtension
end L2Logic.ACA0.Context
