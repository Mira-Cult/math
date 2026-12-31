import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinimalHead
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetLeastCount

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open OrdinalProperties.Goodstein.Model

structure MinimalClassFrame (T:L2Logic.L2.Form→Prop)(Γ:List L2Logic.L2.Form)
    (j p k:Term)(x y:Nat):Prop where
  jx:x∉j.vars
  j1:1∉j.vars
  y1:y≠1
  fiber:D T Γ (relationFiberSpec (badBoundRel 1) (badBoundArgs j) 0 x)
  minimum:D T Γ (alphabetPrefix 0 j (.var y) 1)
  bad:D T Γ (badFormula 1 p k (.var y) j)

namespace MinimalClassFrame
variable {T:L2Logic.L2.Form→Prop}{Γ Δ:List L2Logic.L2.Form}{j p k:Term}{x y:Nat}
theorem weaken (h:MinimalClassFrame T Γ j p k x y)(ext:∀ f∈Γ,f∈Δ):
    MinimalClassFrame T Δ j p k x y:=
  ⟨h.jx,h.j1,h.y1,L2Logic.ACA0.Context.weaken h.fiber ext,L2Logic.ACA0.Context.weaken h.minimum ext,L2Logic.ACA0.Context.weaken h.bad ext⟩

theorem live (h:MinimalClassFrame T Γ j p k x y)(a:Term)
    (mem:D T Γ (classFormula 1 a p k (.var y) j)):D T Γ (graph liveProgram (v2 k a) (.num 1)):=
  badClassLiveSource 1 a p k (.var y) j h.bad mem

theorem head (h:MinimalClassFrame T Γ j p k x y)(a:Term)
    (mem:D T Γ (classFormula 1 a p k (.var y) j)):D T Γ (graph slotProgram (v2 k a) (.var y)):=
  minimalBadClassHeadGraph j a p k x y h.jx h.j1 h.y1 h.fiber h.minimum h.bad mem

theorem candidateExists (h:MinimalClassFrame T Γ j p k x y):
    D T Γ ((Relation.ex (countCandidateRel 1)).compile (args4 p k (.var y) j)):=by
  let goal:=(Relation.ex (countCandidateRel 1)).compile (args4 p k (.var y) j)
  have ne:=badNonempty 1 p k (.var y) j h.bad
  apply existsCompileElimFresh (classRel 1) (args4 p k (.var y) j) goal ne []
  intro a _ _ _ _
  let Δ:=Γ++[classFormula 1 (.var a) p k (.var y) j]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have mem:D T Δ (classFormula 1 (.var a) p k (.var y) j):=hyp (by simp [Δ])
  apply withGraphValue countProgram (args3 k (.var a) (.var y)) _ []
  intro m _ count
  let Ξ:=Δ++[graph countProgram (args3 k (.var a) (.var y)) (.var m)]
  have ex2:∀ f∈Δ,f∈Ξ:=fun f h=>List.mem_append_left _ h
  have h':=h.weaken (fun f h=>ex2 f (ext f h))
  have mem':=L2Logic.ACA0.Context.weaken mem ex2
  have cd:=countCandidateIntro 1 (.var a) (.var m) p k (.var y) j mem' (h'.live _ mem') (h'.head _ mem') count
  exact existsCompileIntro (countCandidateRel 1) (args4 p k (.var y) j) (.var m) cd
end MinimalClassFrame

structure MinimumCountFrame (T:L2Logic.L2.Form→Prop)(Γ:List L2Logic.L2.Form)
    (j p k:Term)(y u m:Nat):Prop where
  um:u≠m
  hu:∀ i,u∉(args4 p k (.var y) j i).vars
  least:D T Γ (indPrefix u m (.neg ((countCandidateRel 1).compile
      (Fin.cases (.var u) (args4 p k (.var y) j)))))

namespace MinimumCountFrame
variable {T:L2Logic.L2.Form→Prop}{Γ Δ:List L2Logic.L2.Form}{j p k:Term}{y u m:Nat}

theorem weaken (h:MinimumCountFrame T Γ j p k y u m)(ext:∀ f∈Γ,f∈Δ):
    MinimumCountFrame T Δ j p k y u m:=
  ⟨h.um,h.hu,L2Logic.ACA0.Context.weaken h.least ext⟩

theorem withCountAbove {x:Nat}(h:MinimumCountFrame T Γ j p k y u m)
    (mc:MinimalClassFrame T Γ j p k x y)(a:Term)(goal:L2Logic.L2.Form)
    (mem:D T Γ (classFormula 1 a p k (.var y) j))
    (branch:∀ Δ w,(∀ f∈Γ,f∈Δ)→
      D T Δ (graph liveProgram (v2 k a) (.num 1))→
      D T Δ (graph slotProgram (v2 k a) (.var y))→
      D T Δ (graph countProgram (args3 k a (.var y)) (.var w))→
      D T Δ (graph leProgram (v2 (.var m) (.var w)) (.num 1))→D T Δ goal):
    D T Γ goal:=by
  let P:=L2Logic.L2.Form.imp (.lt (.var u) (.var m)) (.neg ((countCandidateRel 1).compile
      (Fin.cases (.var u) (args4 p k (.var y) j))))
  apply withGraphValue countProgram (args3 k a (.var y)) goal (boundNums P)
  intro w hw count
  let Δ:=Γ++[graph countProgram (args3 k a (.var y)) (.var w)]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have mem':=L2Logic.ACA0.Context.weaken mem ext
  have mc':=mc.weaken ext
  have live:=mc'.live a mem'
  have head:=mc'.head a mem'
  have le:=leastCountLowerAtVar 1 u m w a p k (.var y) j h.um h.hu hw (L2Logic.ACA0.Context.weaken h.least ext) mem' live head count
  exact branch Δ w ext live head count le
end MinimumCountFrame

#print axioms MinimalClassFrame.candidateExists
#print axioms MinimumCountFrame.withCountAbove
end OrdinalProperties.Goodstein.Coded
