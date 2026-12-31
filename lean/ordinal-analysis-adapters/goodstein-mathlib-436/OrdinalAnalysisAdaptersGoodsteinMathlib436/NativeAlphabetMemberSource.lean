import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinBase
import PRAL2Bridge.PRProjectionRoster

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem alphabetMemberSubst (X x z:Nat)(j:Term)(fresh:x∉j.vars)
    (safe:SafeSubst0 x (.var z) (alphabetMember X j (.var x))):
    D T Γ ((alphabetMember X j (.var x)).subst0 x (.var z))↔
      D T Γ (alphabetMember X j (.var z)):=by
  let A:=L2Logic.L2.Form.mem (.var x) X
  let B:=graph domainCode (v2 j (.var x)) (.num 1)
  have sB:SafeSubst0 x (.var z) B:=safe.2
  have q:=graphSubstDerives (T:=T) (Γ:=Γ) domainCode (v2 j (.var x)) (.num 1) x (.var z) sB
  have a:(fun i=>Term.subst (v2 j (.var x) i) x (.var z))=v2 j (.var z):=by
    funext i
    exact Fin.cases (term_subst_of_not_mem _ _ _ fresh)
      (fun k=>Fin.cases (by simp [Term.subst]) (fun t=>Fin.elim0 t) k) i
  rw [a] at q
  change D T Γ (.and (A.subst0 x (.var z)) (B.subst0 x (.var z)))↔_
  simp only [A,L2Logic.L2.Form.subst0,Term.subst,ite_true] 
  let H:=under T Γ
  constructor
  · intro d
    exact H.and_intro (mp (H.and_left _ _) d) (q.mp (mp (H.and_right _ _) d))
  · intro d
    exact H.and_intro (mp (H.and_left _ _) d) (q.mpr (mp (H.and_right _ _) d))

theorem alphabetNonemptyIntro (X:Nat)(j:Term)(z:Nat)
    (fresh:0∉j.vars)(safe:SafeSubst0 0 (.var z) (alphabetMember X j (.var 0)))
    (d:D T Γ (alphabetMember X j (.var z))):D T Γ (alphabetNonempty X j):=
  ex0Intro safe ((alphabetMemberSubst X 0 z j fresh safe).mpr d)

#print axioms alphabetMemberSubst
#print axioms alphabetNonemptyIntro
end OrdinalProperties.Goodstein.Coded
