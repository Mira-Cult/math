import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadMinimum

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem leastBadRejectAtVar (j:Term)(x y z:Nat)(goal:L2Logic.L2.Form)
    (jx:x∉j.vars)(j1:1∉j.vars)(y1:y≠1)
    (sz:z∉boundNums (badBoundFiberBody j x))
    (sp:z∉boundNums (.imp (alphabetMember 0 j (.var 1))
      (.neg (graph rawLess (v2 (.var 1) (.var y)) (.num 1)))))
    (spec:D T Γ (relationFiberSpec (badBoundRel 1) (badBoundArgs j) 0 x))
    (pref:D T Γ (alphabetPrefix 0 j (.var y) 1))
    (bad:D T Γ (badBoundFormula 1 (.var z) j))
    (lt:D T Γ (graph rawLess (v2 (.var z) (.var y)) (.num 1))):D T Γ goal:=by
  have q:D T Γ ((badBoundRel 1).compile (Fin.cases (.var z) (badBoundArgs j))):=by
    rw [badBoundArgsCons];exact bad
  have m: D T Γ (.mem (.var z) 0):=(relationFiberAtVar (badBoundRel 1) (badBoundArgs j) 0 x z spec (fun _=>jx) sz).mpr q
  have d:=((badBoundRead 1 (.var z) j).mp bad).1
  exact alphabetPrefixReject 0 1 z j (.var y) goal j1
    (by simp only [Term.vars,List.mem_singleton];exact Ne.symm y1) sp pref ((under T Γ).and_intro m d) lt

#print axioms leastBadRejectAtVar
end OrdinalProperties.Goodstein.Coded
