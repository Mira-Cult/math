import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetCountOrder
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetCountSource
import L2Logic.RelationLeastRead

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem leastCountLowerAtVar (X x m n:Nat)(a p k e j:Term)
    (xm:x≠m)(hx:∀ i,x∉(args4 p k e j i).vars)
    (safe:n∉boundNums (.imp (.lt (.var x) (.var m)) (.neg ((countCandidateRel X).compile
      (Fin.cases (.var x) (args4 p k e j))))))
    (min:D T Γ (indPrefix x m (.neg ((countCandidateRel X).compile
      (Fin.cases (.var x) (args4 p k e j))))))
    (mem:D T Γ (classFormula X a p k e j))
    (live:D T Γ (graph liveProgram (v2 k a) (.num 1)))
    (head:D T Γ (graph slotProgram (v2 k a) e))
    (count:D T Γ (graph countProgram (args3 k a e) (.var n))):
    D T Γ (graph leProgram (v2 (.var m) (.var n)) (.num 1)):=by
  let goal:=graph leProgram (v2 (.var m) (.var n)) (.num 1)
  apply countOrderCases (.var m) (.var n) goal
  · let Δ:=Γ++[graph ltProgram (v2 (.var n) (.var m)) (.num 1)]
    have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
    have lt:D T Δ (.lt (.var n) (.var m)):=(ltProgramRead (.var n) (.var m)).mp (hyp (by simp [Δ]))
    have no:=leastRelationRejectAtVar (countCandidateRel X) (args4 p k e j) x m n xm hx safe (weaken min ext) lt
    have yes:=countCandidateIntro X a (.var n) p k e j (weaken mem ext) (weaken live ext) (weaken head ext) (weaken count ext)
    exact mp (mp ((under T Δ).ex_falso _ _) no) yes
  · exact hyp (by simp [goal])

#print axioms leastCountLowerAtVar
end OrdinalProperties.Goodstein.Coded
