import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetHeadSource
import L2Logic.RelationComprehension

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def badBoundFormula (X:Nat)(e j:Term):L2Logic.L2.Form:=(badBoundRel X).compile (v2 e j)
theorem badBoundRead (X:Nat)(e j:Term):
    D T Γ (badBoundFormula X e j)↔
    D T Γ (graph domainCode (v2 j e) (.num 1)) ∧
    D T Γ ((Relation.ex (Relation.ex (badRel X))).compile (v2 e j)):=by
  let A:=(Relation.check (projectPR domainCode (v2 (1:Fin 2) 0))).compile (v2 e j)
  let B:=(Relation.ex (Relation.ex (badRel X))).compile (v2 e j)
  change D T Γ (.and A B)↔_
  let H:=under T Γ
  have h:=projectCheckRead (T:=T) (Γ:=Γ) domainCode (v2 (1:Fin 2) 0) (v2 e j)
  have aeq:(fun i=>v2 e j (v2 (1:Fin 2) 0 i))=v2 j e:=by
    funext i;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun k=>Fin.elim0 k) z) i
  rw [aeq] at h
  exact ⟨fun d=>⟨h.mp (mp (H.and_left _ _) d),mp (H.and_right _ _) d⟩,
    fun d=>H.and_intro (h.mpr d.1) d.2⟩

theorem badBoundIntro (X:Nat)(p k e j:Term)
    (d:D T Γ (graph domainCode (v2 j e) (.num 1)))(bad:D T Γ (badFormula X p k e j)):
    D T Γ (badBoundFormula X e j):=by
  apply (badBoundRead X e j).mpr
  refine ⟨d,?_⟩
  apply existsCompileIntro (Relation.ex (badRel X)) (v2 e j) k
  apply existsCompileIntro (badRel X) (Fin.cases k (v2 e j)) p
  exact bad

theorem badBoundFromHead (X:Nat)(a p k e f j:Term)
    (bad:D T Γ (badFormula X p k e j))(mem:D T Γ (classFormula X a p k e j))
    (head:D T Γ (graph slotProgram (v2 k a) f)):
    D T Γ (badBoundFormula X f j):=
  badBoundIntro X p k f j (badClassDomainHead X a p k e f j bad mem head)
    (badClassLowerBoundSource X a p k e f j bad mem head)

#print axioms badBoundRead
#print axioms badBoundFromHead
end OrdinalProperties.Goodstein.Coded
