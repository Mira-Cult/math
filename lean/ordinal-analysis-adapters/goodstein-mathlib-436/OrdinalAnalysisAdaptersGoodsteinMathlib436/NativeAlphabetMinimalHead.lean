import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadReject
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetHeadCases

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem minimalBadClassHeadGraph (j a p k:Term)(x y:Nat)
    (jx:x∉j.vars)(j1:1∉j.vars)(y1:y≠1)
    (spec:D T Γ (relationFiberSpec (badBoundRel 1) (badBoundArgs j) 0 x))
    (pref:D T Γ (alphabetPrefix 0 j (.var y) 1))
    (bad:D T Γ (badFormula 1 p k (.var y) j))
    (mem:D T Γ (classFormula 1 a p k (.var y) j)):
    D T Γ (graph slotProgram (v2 k a) (.var y)):=by
  let E:=L2Logic.L2.Form.imp (alphabetMember 0 j (.var 1))
      (.neg (graph rawLess (v2 (.var 1) (.var y)) (.num 1)))
  let avoid:=boundNums (badBoundFiberBody j x)++boundNums E
  apply withGraphValue slotProgram (v2 k a) _ avoid
  intro z hz h
  let Δ:=Γ++[graph slotProgram (v2 k a) (.var z)]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have weak:=badClassHeadWeakSource 1 a p k (.var y) (.var z) j (weaken bad ext) (weaken mem ext) h
  apply alphabetWeakCompareCases (.var y) (.var z) _ weak
  · let Ξ:=Δ++[graph rawLess (v2 (.var z) (.var y)) (.num 1)]
    have ex2:∀ f∈Δ,f∈Ξ:=fun f h=>List.mem_append_left _ h
    have fext:∀ f∈Γ,f∈Ξ:=fun f h=>ex2 f (ext f h)
    have n:=badBoundFromHead 1 a p k (.var y) (.var z) j (weaken bad fext) (weaken mem fext) (weaken h ex2)
    exact leastBadRejectAtVar j x y z _ jx j1 y1 (fun q=>hz (by simp [avoid,q]))
      (fun q=>hz (by simp [avoid,E,q])) (weaken spec fext) (weaken pref fext) n (hyp (by simp))
  · let Ξ:=Δ++[.eq (.var y) (.var z)]
    have e:D T Ξ (.eq (.var y) (.var z)):=hyp (by simp [Ξ])
    exact graphEqOutput slotProgram (v2 k a) (eqSymm e) (weaken h (fun f h=>List.mem_append_left _ h))

#print axioms minimalBadClassHeadGraph
end OrdinalProperties.Goodstein.Coded
