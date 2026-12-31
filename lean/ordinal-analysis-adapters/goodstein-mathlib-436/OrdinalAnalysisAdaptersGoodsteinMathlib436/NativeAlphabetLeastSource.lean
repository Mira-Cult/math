import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMemberSource

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def alphabetPrefix (X:Nat)(j e:Term)(x:Nat):L2Logic.L2.Form:=
  .all0 x (.imp (alphabetMember X j (.var x))
    (.neg (graph rawLess (v2 (.var x) e) (.num 1))))

theorem alphabetPrefixReject (X x z:Nat)(j e:Term)(goal:L2Logic.L2.Form)
    (fj:x∉j.vars)(fe:x∉e.vars)
    (safe:z∉boundNums (.imp (alphabetMember X j (.var x))
      (.neg (graph rawLess (v2 (.var x) e) (.num 1)))))
    (h:D T Γ (alphabetPrefix X j e x))(mem:D T Γ (alphabetMember X j (.var z)))
    (lt:D T Γ (graph rawLess (v2 (.var z) e) (.num 1))):D T Γ goal:=by
  let A:=alphabetMember X j (.var x)
  let B:=graph rawLess (v2 (.var x) e) (.num 1)
  have sy:=safeVarOfNoBind x z (.imp A (.neg B)) safe
  have d:=all0Elim h (.var z) sy
  have sB:SafeSubst0 x (.var z) B:=sy.2
  have m:=(alphabetMemberSubst X x z j fj sy.1).mpr mem
  have g:=graphSubstDerives (T:=T) (Γ:=Γ) rawLess (v2 (.var x) e) (.num 1) x (.var z) sB
  have fix:(fun i=>Term.subst (v2 (.var x) e i) x (.var z))=v2 (.var z) e:=by
    funext i
    exact Fin.cases (by simp [Term.subst])
      (fun k=>Fin.cases (term_subst_of_not_mem _ _ _ fe) (fun t=>Fin.elim0 t) k) i
  rw [fix] at g
  have l:=g.mpr lt
  have n:D T Γ (.neg (B.subst0 x (.var z))):=mp d m
  exact mp (mp ((under T Γ).ex_falso _ _) n) l

#print axioms alphabetPrefixReject
end OrdinalProperties.Goodstein.Coded
