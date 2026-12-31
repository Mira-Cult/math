import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinimumSuccessor
import L2Logic.PRSmallSubstitution

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding

theorem graphSmallSubst {k:Nat}(p:PR k)(ts:Fin k→Term)(o s:Term)(hs:∀ v∈s.vars,v≤11):
    (graph p ts o).subst0 2 s=graph p (fun i=>(ts i).subst 2 s) (o.subst 2 s):=by
  unfold graph
  rw [←L2Logic.ofPA_subst0,compileSmallSubst p ts o s hs]

theorem alphabetMinimumSubst (s:Term)(hs:∀ v∈s.vars,v≤11):
    (alphabetMinimum (.var 2)).subst0 2 s=alphabetMinimum s:=by
  have h (a:Nat)(ha:a≠2):
      (graph domainCode (v2 (Term.var 2) (Term.var a)) (.num 1)).subst0 2 s=graph domainCode (v2 s (.var a)) (.num 1):=by
    rw [graphSmallSubst _ _ _ _ hs]
    have eq:(fun i=>(v2 (Term.var 2) (Term.var a) i).subst 2 s)=v2 s (.var a):=by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases (by simp [Term.subst,ha]) (fun t=>Fin.elim0 t) j) i
    rw [eq];rfl
  have g:(graph rawLess (v2 (Term.var 1) (Term.var 0)) (.num 1)).subst0 2 s=graph rawLess (v2 (Term.var 1) (Term.var 0)) (.num 1):=by
    rw [graphSmallSubst _ _ _ _ hs]
    have eq:(fun i=>(v2 (Term.var 1) (Term.var 0) i).subst 2 s)=v2 (Term.var 1) (Term.var 0):=by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun t=>Fin.elim0 t) j) i
    rw [eq];rfl
  simp only [alphabetMinimum,alphabetNonempty,alphabetLeast,alphabetMember,L2Logic.L2.Form.ex0,
    L2Logic.L2.Form.and,L2Logic.L2.Form.subst0,Term.subst]
  rw [h 0 (by decide),h 1 (by decide),g]
  rfl

def uniformAlphabetMinimum : L2Logic.L2.Form:=.all0 2 (alphabetMinimum (.var 2))

theorem alphabetMinimumZeroSubstituted {T:L2Logic.L2.Form→Prop}:
    L2Logic.ACA0.Derives T ((alphabetMinimum (.var 2)).subst0 2 .zero):=by
  rw [alphabetMinimumSubst .zero (by simp [Term.vars])]
  exact alphabetMinimumZero

theorem alphabetMinimumSuccessorSubstituted {T:L2Logic.L2.Form→Prop}:
    L2Logic.ACA0.Derives T (.imp (alphabetMinimum (.var 2)) ((alphabetMinimum (.var 2)).subst0 2 (.succ (.var 2)))):=by
  rw [alphabetMinimumSubst (.succ (.var 2)) (by simp [Term.vars])]
  exact alphabetMinimumSuccessorAt (.var 2) (by decide) (by decide)

#print axioms alphabetMinimumSubst
#print axioms alphabetMinimumZeroSubstituted
#print axioms alphabetMinimumSuccessorSubstituted
end OrdinalProperties.Goodstein.Coded
