import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetPrefixRename
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOFresh

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem alphabetLeastIntro (X y:Nat)(j:Term)
    (j0:0∉j.vars)(_y1:y≠1)(fresh1:∀ f∈Γ,1∉f.freeNumVars)
    (safe:SafeSubst0 0 (.var y) (alphabetLeastBody X j))
    (mem:D T Γ (alphabetMember X j (.var y)))
    (pref:D T Γ (alphabetPrefix X j (.var y) 1)):
    D T Γ (alphabetLeast X j):=by
  let A:=alphabetMember X j (.var 1)
  let B:=graph rawLess (v2 (.var 1) (.var 0)) (.num 1)
  let C:=graph rawLess (v2 (.var 1) (.var y)) (.num 1)
  have af:0∉A.freeNumVars:=by
    intro h
    have hs:(0∈(L2Logic.L2.Form.mem (.var 1) X).freeNumVars)∨0∈(graph domainCode (v2 j (.var 1)) (.num 1)).freeNumVars:=by
      simpa only [A,alphabetMember,L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append] using h
    rcases hs with h|h
    · simp [L2Logic.L2.Form.freeNumVars,Term.vars] at h
    · exact graphFreshNumber domainCode (v2 j (.var 1)) (.num 1) 0
        (by intro i;exact Fin.cases j0 (fun k=>Fin.cases (by simp [Term.vars]) (fun t=>Fin.elim0 t) k) i)
        (by simp [Term.num,Term.vars]) h
  have sB:SafeSubst0 0 (.var y) B:=by
    have p:=safe.2
    simp only [alphabetPrefix,SafeSubst0] at p
    exact (p.resolve_left (by decide)).2.2
  have p:D T Γ ((alphabetPrefix X j (.var 0) 1).subst0 0 (.var y)):=by
    change D T Γ ((L2Logic.L2.Form.all0 1 (.imp A (.neg B))).subst0 0 (.var y))
    simp only [L2Logic.L2.Form.subst0,show (1:Nat)≠0 from by decide]
    rw [substNumFresh _ _ _ af]
    apply gen0 _ fresh1
    apply introImp
    let Δ:=Γ++[A]
    have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
    have n:D T Δ (.neg C):=mp (all0Self (weaken pref ext)) (hyp (by simp [Δ,A]))
    let Ξ:=Δ++[B.subst0 0 (.var y)]
    have b1:=graphSubstDerives (T:=T) (Γ:=Ξ) rawLess (v2 (.var 1) (.var 0)) (.num 1) 0 (.var y) sB
    have eq:(fun i=>Term.subst (v2 (.var 1) (.var 0) i) 0 (.var y))=v2 (.var 1) (.var y):=by
      funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
    rw [eq] at b1
    have d:D T Ξ C:=b1.mp (hyp (by simp [Ξ,B]))
    exact mp ((under T Δ).contrapos (introImp d)) n
  have a:= (alphabetMemberSubst X 0 y j j0 safe.1).mpr mem
  have body:D T Γ ((alphabetLeastBody X j).subst0 0 (.var y)):=(under T Γ).and_intro a p
  change D T Γ (.ex0 0 (alphabetLeastBody X j))
  exact ex0Intro safe body

#print axioms alphabetLeastIntro
end OrdinalProperties.Goodstein.Coded
