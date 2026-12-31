import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeMarkerRangeClosing
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOAlpha

/-! The literal original uniform alphabet minimum principle proves
the actual canonical arithmetic Goodstein termination sentence C.
Only its internally comprehended marker range is needed. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem safeSelfTerm (x:Nat)(t:Term)(h:∀ i∈t.vars,i=x)(p:L2Logic.L2.Form):
    SafeSubst0 x t p:=by
  induction p with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih,jh⟩
  | neg p ih=>exact ih
  | all1 _ p ih=>exact ih
  | all0 y p ih=>
    by_cases eq:y=x
    · exact Or.inl eq
    · exact Or.inr ⟨fun q=>eq (h _ q),ih⟩

theorem uniformMinimumAtGrade (d:D T Γ uniformAlphabetMinimum):
    D T Γ (alphabetMinimum (.succ (.succ (.var 2)))):=by
  let t:=Term.succ (Term.succ (.var 2))
  have h:=all0Elim d t (safeSelfTerm 2 t (by simp [t,Term.vars]) (alphabetMinimum (.var 2)))
  rw [alphabetMinimumSubst t (by simp [t,Term.vars])] at h
  exact h

theorem nativeTerminationAtTwoRename :
    D T Γ (.all0 2 (nativeTerminationAt (.var 2)))↔D T Γ (extraFormula nativeZeroFormula):=by
  let P:=L2Logic.L2.Form.all0 2 (nativeTerminationAt (.var 2))
  let Q:=extraFormula nativeZeroFormula
  let used:=P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q
  let n:=freshVar used
  have low (x:Nat)(h:x∈used):x<n:=by unfold n freshVar;have :=le_maxVar h;omega
  have hP:NamesBelow P n:=by
    intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hQ:NamesBelow Q n:=by
    intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq:alphaNormalize P n=alphaNormalize Q n:=by
    rw [←alphaEnvIdentity _ _ hP,←alphaEnvIdentity _ _ hQ]
    let e:=updateEnv (updateEnv Term.var 2 (.var n)) 0 (.var (n+1))
    let e':=updateEnv (updateEnv Term.var 0 (.var n)) 1 (.var (n+1))
    change L2Logic.L2.Form.all0 n (.ex0 (n+1)
      (alphaEnv e (graph sourceRunProgram (v2 (.var 2) (.var 0)) .zero) (n+2)))=
      L2Logic.L2.Form.all0 n (.ex0 (n+1)
      (alphaEnv e' (graph sourceRunProgram (v2 (.var 0) (.var 1)) .zero) (n+2)))
    have g:=compileAlpha sourceRunProgram (v2 (.var 2) (.var 0)) (v2 (.var 0) (.var 1)) .zero .zero
      e e' (n+2) (by
        intro i
        refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i
        · change renameTerm e (.var 2)=renameTerm e' (.var 0);rfl
        · change renameTerm e (.var 0)=renameTerm e' (.var 1);rfl) (by rfl)
    exact congrArg (L2Logic.L2.Form.all0 n ∘ L2Logic.L2.Form.ex0 (n+1)) g
  exact ⟨alphaTransport hP hQ eq,alphaTransport hQ hP eq.symm⟩

theorem nativeUniformMinimumImpliesTermination : L2Logic.ACA0.Derives T
    (.imp uniformAlphabetMinimum (extraFormula nativeZeroFormula)):=by
  change D T [] (.imp uniformAlphabetMinimum (extraFormula nativeZeroFormula))
  apply introImp
  let Γ0:List L2Logic.L2.Form:=[uniformAlphabetMinimum]
  have unif:D T Γ0 uniformAlphabetMinimum:=hyp (by simp [Γ0])
  have min:=uniformMinimumAtGrade unif
  let goal:=nativeTerminationAt (.var 2)
  have terminate:D T Γ0 goal:=by
    apply mp ((under T Γ0).clavius goal)
    apply introImp
    let Δ:=Γ0++[.neg goal]
    have ext:∀ p∈Γ0,p∈Δ:=fun p h=>List.mem_append_left _ h
    have no':D T Δ (.neg goal):=hyp (by simp [Δ])
    have no:D T Δ (noZeroAt (.var 2)):=mp ((under T Δ).dne _) no'
    have f1:∀ f∈Δ,1∉f.freeNumVars:=by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · have e:f=uniformAlphabetMinimum:=by simpa [Γ0] using hf
        subst f
        intro h
        exact alphabetMinimumFresh1 (.var 2) (by decide) (List.mem_filter.mp h).1
      · have e:f=.neg goal:=by simpa using hf
        subst f
        intro h
        have h':1∈(graph sourceRunProgram (v2 (.var 2) (.var 0)) .zero).freeNumVars:=(List.mem_filter.mp h).1
        exact graphFreshNumber sourceRunProgram (v2 (.var 2) (.var 0)) .zero 1
          (by intro i;exact Fin.cases (by decide) (fun j=>Fin.cases (by decide) (fun z=>Fin.elim0 z) j) i) (by simp [Term.vars]) h'
    have f0:∀ f∈Δ,0∉f.freeSetVars:=by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · have e:f=uniformAlphabetMinimum:=by simpa [Γ0] using hf
        subst f
        change 0∉(alphabetMinimum (.var 2)).freeSetVars
        rw [alphabetMinimumSetClosed];simp
      · have e:f=.neg goal:=by simpa using hf
        subst f
        exact graphFreshSet sourceRunProgram (v2 (.var 2) (.var 0)) .zero 0
    have fg:0∉goal.freeSetVars:=graphFreshSet sourceRunProgram (v2 (.var 2) (.var 0)) .zero 0
    exact minimumMarkerRangeContradiction (.var 2) goal (by decide) (by decide) f1 f0 fg (weaken min ext) no
  have all:D T Γ0 (.all0 2 (nativeTerminationAt (.var 2))):=gen0 terminate (by
    intro f hf
    have e:f=uniformAlphabetMinimum:=by simpa [Γ0] using hf
    subst f
    intro h
    exact (by simpa using (List.mem_filter.mp h).2 : False))
  exact nativeTerminationAtTwoRename.mp all

#print axioms nativeUniformMinimumImpliesTermination
end OrdinalProperties.Goodstein.Coded
