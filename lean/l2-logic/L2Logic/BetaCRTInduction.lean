import L2Logic.BetaCRTStep

/-! Actual arithmetic induction proves existence of a common beta
solution over the entire finite prefix, including in nonstandard
models. No finite-sequence coding or CRT completeness premise remains. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem invariantSubst (F : CRTData) {x : Nat} {k t : Term} (fx : x∉F.names)
    (hb : x∉F.b.vars) (hc : x∉F.c.vars) (hn : x∉F.n.vars)
    (hw : x∉F.w.vars) (hC : x∉F.C.vars) :
    (F.invariant k).subst0 x t=F.invariant (k.subst x t) := by
  have ne (z : Nat) (hz : z∈F.names) : x≠z := fun h=>fx (h.symm ▸ hz)
  have h11:=ne 11 (by simp [names])
  have hi:=ne F.iName (by simp [names])
  have hr:=ne F.rName (by simp [names])
  have hd:=ne F.dName (by simp [names])
  have hX:=ne F.xName (by simp [names])
  have hu:=ne F.uName (by simp [names])
  have hv:=ne F.vName (by simp [names])
  have ha:=ne F.aName (by simp [names])
  have hp:=ne F.pName (by simp [names])
  simp only [invariant,stateEx,L2.Form.ex0,L2.Form.subst0,ite_eq_right (Ne.symm ha),
    ite_eq_right (Ne.symm hp),stateSubst F _ _ _ _ _ h11 hi hr hd hX hu hv hb hc hn hw hC,
    Term.subst,term_subst_of_not_mem F.n _ _ hn]

theorem invariantSafe (F : CRTData) (x : Nat) (k : Term) {t : Term} (h : F.Clean t) :
    SafeSubst0 x t (F.invariant k) := by
  simp [invariant,stateEx,L2.Form.ex0,SafeSubst0,noA h,noP h,stateSafe F _ _ _ _ h]

theorem finalState (F : CRTData) (ready : F.Ready) (common : F.CommonReady)
    (fresh : F.ContextClean Γ)
    (hcommon : D T Γ (allMultiples F.jCommon F.kCommon (.succ F.n) F.C))
    (bigB : D T Γ (.lt F.b F.C)) (bigW : D T Γ (.lt F.w F.C)) :
    D T Γ (F.stateEx (.succ F.n)) := by
  let used:=F.names++F.b.vars++F.c.vars++F.n.vars++F.w.vars++F.C.vars++Γ.flatMap L2.Form.freeNumVars
  let x:=freshVar used
  have fx : x∉used:=freshVar_not_mem used
  have noNames : x∉F.names:=fun h=>fx (by simp [used,h])
  have hb : x∉F.b.vars:=fun h=>fx (by simp [used,h])
  have hc : x∉F.c.vars:=fun h=>fx (by simp [used,h])
  have hn : x∉F.n.vars:=fun h=>fx (by simp [used,h])
  have hw : x∉F.w.vars:=fun h=>fx (by simp [used,h])
  have hC : x∉F.C.vars:=fun h=>fx (by simp [used,h])
  have fΓ : ∀ f∈Γ,x∉f.freeNumVars := by
    intro f hf hxf
    exact fx (by simp [used,List.mem_flatMap.mpr ⟨f,hf,hxf⟩])
  have hx:=cleanVar F noNames
  let k:=Term.var x
  let p:=F.invariant k
  have sub (s : Term) : p.subst0 x s=F.invariant s := by
    rw [invariantSubst F noNames hb hc hn hw hC]
    simp [k,Term.subst]
  have b : D T Γ (p.subst0 x .zero) := by
    rw [sub]; exact baseInvariant F ready
  have step : D T (Γ++[p]) (p.subst0 x (.succ k)) := by
    rw [sub]
    apply introImp
    let guard:=L2.Form.lt (.succ k) (.succ (.succ F.n))
    let Δ:=Γ++[p]++[guard]
    have hguard : D T Δ guard:=hyp (by simp [Δ])
    have hlt : D T Δ (.lt k (.succ F.n)) :=
      (under T Δ).mp ((under T Δ).iff_mp (lift (succLtSucc k (.succ F.n)))) hguard
    have d : D T Δ p:=hyp (by simp [Δ])
    have old : D T Δ (F.stateEx k):=mp d (ltSuccRight hlt)
    have fΔ : F.ContextClean Δ:= contextAppend
      (contextAppend fresh (contextOne (invariantClean ready hx)))
      (contextOne (formCleanLt (cleanSucc hx) (cleanSucc (cleanSucc ready.2.2.2.1))))
    have ext : ∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ (List.mem_append_left _ h)
    exact nextState ready common hx fΔ (weaken hcommon ext) (weaken bigB ext) (weaken bigW ext) hlt old
  have h : D T Γ (.all0 x p) := induction (invariantArith F k)
    (invariantSafe F x k cleanZero) (invariantSafe F x k (cleanSucc hx)) b step fΓ
  have h' := all0Elim h (.succ F.n) (invariantSafe F x k (cleanSucc ready.2.2.2.1))
  rw [sub] at h'
  exact mp h' (liftPA (lt_succ_self (.succ F.n)))

#print axioms finalState
end L2Logic.ACA0.Context.CRTData
