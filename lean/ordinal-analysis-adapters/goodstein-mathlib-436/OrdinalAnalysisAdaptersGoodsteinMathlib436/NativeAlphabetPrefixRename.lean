import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetLeastSource
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOFresh

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def alphabetLeastBody (X:Nat)(j:Term):L2Logic.L2.Form:=
  .and (alphabetMember X j (.var 0)) (alphabetPrefix X j (.var 0) 1)

theorem alphabetLeastBodyMember (X y:Nat)(j:Term)(fresh:0∉j.vars)
    (safe:SafeSubst0 0 (.var y) (alphabetLeastBody X j))
    (h:D T Γ ((alphabetLeastBody X j).subst0 0 (.var y))):
    D T Γ (alphabetMember X j (.var y)):=by
  let A:=alphabetMember X j (.var 0)
  let B:=alphabetPrefix X j (.var 0) 1
  change D T Γ (.and (A.subst0 0 (.var y)) (B.subst0 0 (.var y))) at h
  exact (alphabetMemberSubst X 0 y j fresh safe.1).mp (mp ((under T Γ).and_left _ _) h)

theorem renamedLeastPrefix (X y:Nat)(j:Term)
    (j0:0∉j.vars)(_y1:y≠1)(fresh1:∀ f∈Γ,1∉f.freeNumVars)
    (safe:SafeSubst0 0 (.var y) (alphabetLeastBody X j))
    (h:D T Γ ((alphabetLeastBody X j).subst0 0 (.var y))):
    D T Γ (alphabetPrefix X j (.var y) 1):=by
  let A:=alphabetMember X j (.var 1)
  let B:=graph rawLess (v2 (.var 1) (.var 0)) (.num 1)
  have af:0∉A.freeNumVars:=by
    intro h
    simp only [A,alphabetMember,L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append,Term.vars] at h
    have d:=graphFreshNumber domainCode (v2 j (.var 1)) (.num 1) 0
      (by intro i;exact Fin.cases j0 (fun k=>Fin.cases (by simp [Term.vars]) (fun t=>Fin.elim0 t) k) i)
      (by simp [Term.num,Term.vars])
    exact h.elim (by simp) d
  have sB:SafeSubst0 0 (.var y) B:=by
    have p:=safe.2
    simp only [alphabetPrefix,SafeSubst0] at p
    exact (p.resolve_left (by decide)).2.2
  let A0:=alphabetMember X j (.var 0)
  let B0:=alphabetPrefix X j (.var 0) 1
  change D T Γ (.and (A0.subst0 0 (.var y)) (B0.subst0 0 (.var y))) at h
  have pp:D T Γ ((alphabetPrefix X j (.var 0) 1).subst0 0 (.var y)):=mp ((under T Γ).and_right _ _) h
  change D T Γ ((L2Logic.L2.Form.all0 1 (.imp A (.neg B))).subst0 0 (.var y)) at pp
  simp only [L2Logic.L2.Form.subst0,show (1:Nat)≠0 from by decide] at pp
  have a0:A.subst0 0 (.var y)=A:=substNumFresh _ _ _ af
  rw [a0] at pp
  apply gen0 _ fresh1
  apply introImp
  let Δ:=Γ++[A]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have n:D T Δ (.neg (B.subst0 0 (.var y))):=mp (all0Self (weaken pp ext)) (hyp (by simp [Δ]))
  let C:=graph rawLess (v2 (.var 1) (.var y)) (.num 1)
  let Ξ:=Δ++[C]
  have b1:=graphSubstDerives (T:=T) (Γ:=Ξ) rawLess (v2 (.var 1) (.var 0)) (.num 1) 0 (.var y) sB
  have eq:(fun i=>Term.subst (v2 (.var 1) (.var 0) i) 0 (.var y))=v2 (.var 1) (.var y):=by
    funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
  rw [eq] at b1
  have d:D T Ξ (B.subst0 0 (.var y)):=b1.mpr (hyp (by simp [Ξ,C]))
  exact mp ((under T Δ).contrapos (introImp d)) n

#print axioms alphabetLeastBodyMember
#print axioms renamedLeastPrefix
end OrdinalProperties.Goodstein.Coded
