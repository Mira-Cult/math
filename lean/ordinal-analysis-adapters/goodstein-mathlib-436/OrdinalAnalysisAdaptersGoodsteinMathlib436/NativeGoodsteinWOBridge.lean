import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWODefs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.CodedOmega L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}

theorem nativeMarkerGraphTotal : D T [nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec] totalGraph := by
  let Γ:List L2Logic.L2.Form:=[nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec]
  change D T Γ (.all0 0 (.ex0 1 (g 0 1)))
  apply gen0
  · apply withGraphValue markerProgram (v2 (.var 4) (.var 0)) _ [3]
    intro y hy p
    let Δ:=Γ++[graph markerProgram (v2 (.var 4) (.var 0)) (.var y)]
    have spec:D T Δ nativeMarkerSpec:=hyp (by simp [Γ,Δ])
    have b:D T Δ (graphMember 0 3 (.var 0) (.var y)):=
      (graphMemberFiber markerProgram (.var 4) (.var 0) (.var y) 0 10 3 spec
        (by decide) (by decide) (by simpa [Term.vars] using fun e : 3=y => hy (by simp [←e]))).mpr p
    have hsafe:SafeSubst0 1 (.var y) (g 0 1):=
      safeVarOfNoBind 1 y _ (by simpa [g,graphMember,pairFormula,boundNums,L2Logic.L2.Form.and,L2Logic.L2.Form.ex0] using hy)
    apply ex0Intro hsafe
    simpa [g,graphMember,pairFormula,L2Logic.L2.Form.and,L2Logic.L2.Form.ex0,L2Logic.L2.Form.subst0,
      Term.subst] using b
  · intro f hf
    exact nativeCtxFresh 0 (by decide) f hf

theorem nativeMarkerGraphSingle : D T [nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec] singleGraph := by
  let Γ:List L2Logic.L2.Form:=[nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec]
  change D T Γ (.all0 0 (.all0 1 (.all0 2 (.imp (g 0 1) (.imp (g 0 2) (.eq (.var 1) (.var 2)))))))
  apply gen0
  · apply gen0
    · apply gen0
      · apply introImp
        apply introImp
        let Δ:=Γ++[g 0 1]++[g 0 2]
        have spec:D T Δ nativeMarkerSpec:=hyp (by simp [Γ,Δ])
        have a:D T Δ (graph markerProgram (v2 (.var 4) (.var 0)) (.var 1)):=
          (graphMemberFiber markerProgram (.var 4) (.var 0) (.var 1) 0 10 3 spec (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
        have b:D T Δ (graph markerProgram (v2 (.var 4) (.var 0)) (.var 2)):=
          (graphMemberFiber markerProgram (.var 4) (.var 0) (.var 2) 0 10 3 spec (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
        exact compileFunctional markerProgram Δ _ _ _ a b
      · intro f hf;exact nativeCtxFresh 2 (by decide) f hf
    · intro f hf;exact nativeCtxFresh 1 (by decide) f hf
  · intro f hf;exact nativeCtxFresh 0 (by decide) f hf

theorem nativeMarkerGraphLegal : D T [nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec]
    (legalGraph (nativeDomain (.var 4))) := by
  let Γ:List L2Logic.L2.Form:=[nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec]
  change D T Γ (.all0 0 (.all0 1 (.imp (g 0 1) (nativeDomain (.var 4)))))
  apply gen0
  · apply gen0
    · apply introImp
      let Δ:=Γ++[g 0 1]
      have spec:D T Δ nativeMarkerSpec:=hyp (by simp [Γ,Δ])
      have a:D T Δ (graph markerProgram (v2 (.var 4) (.var 0)) (.var 1)):=
        (graphMemberFiber markerProgram (.var 4) (.var 0) (.var 1) 0 10 3 spec (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
      let ρ:Nat→Term:=fun k=>if k=0 then .var 4 else if k=1 then .var 0 else .var 1
      exact sourceGraphAlphabet ρ a
    · intro f hf;exact nativeCtxFresh 1 (by decide) f hf
  · intro f hf;exact nativeCtxFresh 0 (by decide) f hf

theorem nativeMarkerGraphDescending : D T [nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec]
    (descendingGraph nativeCompare):=by
  let Γ:List L2Logic.L2.Form:=[nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec]
  change D T Γ (.all0 0 (.all0 1 (.all0 2 (.imp (g 0 1) (.imp gNext nativeCompare)))))
  apply gen0
  · apply gen0
    · apply gen0
      · apply introImp
        apply introImp
        let Δ:=Γ++[g 0 1]++[gNext]
        have spec:D T Δ nativeMarkerSpec:=hyp (by simp [Γ,Δ])
        have a:D T Δ (graph markerProgram (v2 (.var 4) (.var 0)) (.var 1)):=
          (graphMemberFiber markerProgram (.var 4) (.var 0) (.var 1) 0 10 3 spec (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
        have b:D T Δ (graph markerProgram (v2 (.var 4) (.succ (.var 0))) (.var 2)):=
          (graphMemberFiber markerProgram (.var 4) (.succ (.var 0)) (.var 2) 0 10 3 spec (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,gNext]))
        have no:D T Δ nativeNoZero:=hyp (by simp [Γ,Δ])
        let ρ:Nat→Term:=fun k=>if k=0 then .var 4 else if k=1 then .var 0 else if k=2 then .var 1 else .var 2
        exact sourceGraphDescent ρ (all0Self no) a b
      · intro f hf;exact nativeCtxFresh 2 (by decide) f hf
    · intro f hf;exact nativeCtxFresh 1 (by decide) f hf
  · intro f hf;exact nativeCtxFresh 0 (by decide) f hf

theorem nativeWOImpliesTerminationAt :
    L2Logic.ACA0.Derives T (.imp (nativeWOAt (.var 4)) (nativeTerminationAt (.var 4))) := by
  let Γ:List L2Logic.L2.Form:=[nativeWOAt (.var 4),nativeNoZero]
  let Δ:=Γ++[nativeMarkerSpec]
  have w:D T Δ (nativeWOAt (.var 4)):=hyp (by simp [Γ,Δ])
  have bad:D T Δ (badGraph (nativeDomain (.var 4)) nativeCompare):=
    (under T Δ).and_intro nativeMarkerGraphTotal
      ((under T Δ).and_intro nativeMarkerGraphSingle
        ((under T Δ).and_intro nativeMarkerGraphLegal nativeMarkerGraphDescending))
  have nb:D T Δ (.neg (badGraph (nativeDomain (.var 4)) nativeCompare)):=all1Self w
  have absurd:D T Δ L2Logic.L2.Form.bot:=
    mp (mp ((under T Δ).ex_falso _ _) nb) bad
  have existsD:D T Γ (.ex1 0 nativeMarkerSpec):=fiberSpecDerives markerProgram (.var 4) 0 10
  have bot:D T Γ L2Logic.L2.Form.bot:=ex1Elim existsD absurd
    (by
      intro f hf
      simp [Γ] at hf
      rcases hf with rfl|rfl
      · change 0∉(L2Logic.L2.Form.all1 0 (.neg (badGraph (nativeDomain (.var 4)) nativeCompare))).freeSetVars
        simp only [L2Logic.L2.Form.freeSetVars,List.mem_filter]
        simp
      · change 0∉(graph sourceRunProgram (v2 (.var 4) (.var 0)) .zero).freeSetVars
        exact graphFreshSet _ _ _ _) (by decide)
  let Γ':List L2Logic.L2.Form:=[nativeWOAt (.var 4)]
  have noImp:D T Γ' (.imp nativeNoZero L2Logic.L2.Form.bot):=introImp (by exact bot)
  have noNeg:D T Γ' (.neg nativeNoZero):=by
    apply (under T Γ').mp ((under T Γ').contrapos noImp)
    exact (under T Γ').mp ((under T Γ').dni _) (eqRefl .zero)
  change D T [] (.imp (nativeWOAt (.var 4)) (nativeTerminationAt (.var 4)))
  apply introImp
  exact noNeg

#print axioms nativeMarkerGraphTotal
#print axioms nativeMarkerGraphSingle
#print axioms nativeMarkerGraphLegal
#print axioms nativeMarkerGraphDescending
#print axioms nativeWOImpliesTerminationAt
end OrdinalProperties.Goodstein.Coded
