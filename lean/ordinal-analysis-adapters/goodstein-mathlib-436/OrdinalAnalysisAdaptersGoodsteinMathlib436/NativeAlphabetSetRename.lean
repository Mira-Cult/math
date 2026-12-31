import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetLeastEliminate
import L2Logic.ArithSetRename

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem graphSubstSet {k:Nat}(p:PR k)(ts:Fin k→Term)(o:Term)(X Y:Nat):
    (graph p ts o).subst1 X Y=graph p ts o:=by
  unfold graph
  exact ofPASubstSet _ _ _

theorem alphabetMemberSetRename (X Y:Nat)(j a:Term):
    (alphabetMember X j a).subst1 X Y=alphabetMember Y j a:=by
  change (L2Logic.L2.Form.and (.mem a X) (graph domainCode (v2 j a) (.num 1))).subst1 X Y=_
  simp only [L2Logic.L2.Form.and,L2Logic.L2.Form.subst1,ite_true,graphSubstSet]
  rfl

theorem alphabetNonemptySetRename (X Y:Nat)(j:Term):
    (alphabetNonempty X j).subst1 X Y=alphabetNonempty Y j:=by
  change (L2Logic.L2.Form.ex0 0 (alphabetMember X j (.var 0))).subst1 X Y=_
  simp only [L2Logic.L2.Form.ex0,L2Logic.L2.Form.subst1,alphabetMemberSetRename]
  rfl

theorem alphabetLeastSetRename (X Y:Nat)(j:Term):
    (alphabetLeast X j).subst1 X Y=alphabetLeast Y j:=by
  change (L2Logic.L2.Form.ex0 0 (alphabetLeastBody X j)).subst1 X Y=_
  unfold alphabetLeastBody alphabetPrefix
  simp only [L2Logic.L2.Form.ex0,L2Logic.L2.Form.and,L2Logic.L2.Form.subst1,
    alphabetMemberSetRename,graphSubstSet]
  rfl

theorem alphabetBodyArith (X:Nat)(j:Term):
    IsArith (.imp (alphabetNonempty X j) (alphabetLeast X j)):=by
  have dg (a:Term):IsArith (graph domainCode (v2 j a) (.num 1)):=L2Logic.CodedOmega.Arithmetic.ofPA_arith _
  have lg:IsArith (graph rawLess (v2 (.var 1) (.var 0)) (.num 1)):=L2Logic.CodedOmega.Arithmetic.ofPA_arith _
  change IsArith (.imp (.ex0 0 (alphabetMember X j (.var 0))) (.ex0 0 (alphabetLeastBody X j)))
  exact ⟨⟨trivial,dg _⟩,⟨⟨trivial,dg _⟩,⟨⟨trivial,dg _⟩,lg⟩⟩⟩

theorem alphabetMinimumFromSet (X:Nat)(j:Term)
    (d:D T Γ (.all1 X (.imp (alphabetNonempty X j) (alphabetLeast X j))))
    (fresh:∀ f∈Γ,0∉f.freeSetVars):
    D T Γ (alphabetMinimum j):=by
  have p:=all1Elim d 0 (arithSafeSet _ X 0 (alphabetBodyArith X j))
  change D T Γ (.imp ((alphabetNonempty X j).subst1 X 0) ((alphabetLeast X j).subst1 X 0)) at p
  rw [alphabetNonemptySetRename,alphabetLeastSetRename] at p
  exact gen1 p fresh

#print axioms alphabetMinimumFromSet

end OrdinalProperties.Goodstein.Coded
