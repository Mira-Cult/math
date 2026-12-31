import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRefinementClosing

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem selectedCountContradiction (j p k q:Term)(x y u m:Nat)
    (mc:MinimalClassFrame T Γ j p k x y)
    (lc:MinimumCountFrame T Γ j p k y u m)
    (qw:CountWitnessFrame T Γ j p k (.var y) (.var m) q)
    (goal:L2Logic.L2.Form):D T Γ goal:=by
  let r:=Term.add k (.var m)
  let e:=Term.var y
  have kr:D T Γ (graph plus (v2 (.var m) k) r):=weaken (graphPlus k (.var m)) (by simp)
  apply suffixCases r q goal
  · let Δ:=Γ++[graph liveProgram (v2 r q) (.num 1)]
    have ext:∀ h∈Γ,h∈Δ:=fun h hh=>List.mem_append_left _ hh
    have rl:D T Δ (graph liveProgram (v2 r q) (.num 1)):=hyp (by simp [Δ])
    let P:=L2Logic.L2.Form.imp (alphabetMember 0 j (.var 1))
      (.neg (graph rawLess (v2 (.var 1) e) (.num 1)))
    let avoid:=boundNums (badBoundFiberBody j x)++boundNums P
    apply withGraphValue slotProgram (v2 r q) goal avoid
    intro f hf rf
    let Ξ:=Δ++[graph slotProgram (v2 r q) (.var f)]
    have ex2:∀ h∈Δ,h∈Ξ:=fun h hh=>List.mem_append_left _ hh
    have ex3:∀ h∈Γ,h∈Ξ:=fun h hh=>ex2 h (ext h hh)
    have out:=liveRefinementBadClass j p k q r (.var f) x y u m (mc.weaken ex3) (lc.weaken ex3)
      (qw.weaken ex3) (weaken kr ex3) (weaken rl ex2) rf
    have bd:=badBoundIntro 1 q r (.var f) j out.2.2 out.1
    exact leastBadRejectAtVar j x y f goal mc.jx mc.j1 mc.y1
      (fun h=>hf (by simp [avoid,h])) (fun h=>hf (by simp [avoid,P,e,h]))
      (weaken mc.fiber ex3) (weaken mc.minimum ex3) bd out.2.1
  · let Δ:=Γ++[graph liveFalseProgram (v2 r q) (.num 1)]
    have ext:∀ h∈Γ,h∈Δ:=fun h hh=>List.mem_append_left _ hh
    have empty:D T Δ (graph liveFalseProgram (v2 r q) (.num 1)):=hyp (by simp [Δ])
    exact emptyCountRefinement j p k q r x y u m (mc.weaken ext) (lc.weaken ext)
      (qw.weaken ext) (weaken kr ext) empty goal

theorem minimalBadClassContradiction (j p k:Term)(x y:Nat)
    (mc:MinimalClassFrame T Γ j p k x y)(goal:L2Logic.L2.Form):D T Γ goal:=by
  let e:=Term.var y
  let ts:=args4 p k e j
  apply withLeastRelationWitness (countCandidateRel 1) ts goal mc.candidateExists []
  intro Δ u m um _ _ hu _ ext candidate least
  let lc:MinimumCountFrame T Δ j p k y u m:=⟨um,hu,least⟩
  apply existsCompileElimFresh (countClassRel 1) (args5 (.var m) p k e j) goal candidate []
  intro q _ _ _ _
  let Ξ:=Δ++[countClassFormula 1 (.var q) (.var m) p k e j]
  have ex2:∀ h∈Δ,h∈Ξ:=fun h hh=>List.mem_append_left _ hh
  have ex3:∀ h∈Γ,h∈Ξ:=fun h hh=>ex2 h (ext h hh)
  have cq:D T Ξ (countClassFormula 1 (.var q) (.var m) p k e j):=hyp (by simp [Ξ])
  have cp:=(countClassRead 1 (.var q) (.var m) p k e j).mp cq
  have cl:=(classRead 1 (.var q) p k e j).mp cp.1
  let qw:CountWitnessFrame T Ξ j p k e (.var m) (.var q):=
    ⟨cl.1,cl.2,cp.2.1,cp.2.2.1,cp.2.2.2⟩
  exact selectedCountContradiction j p k (.var q) x y u m (mc.weaken ex3) (lc.weaken ex2) qw goal

#print axioms selectedCountContradiction
#print axioms minimalBadClassContradiction
end OrdinalProperties.Goodstein.Coded
