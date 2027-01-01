import OrdinalAnalysisAdaptersACA0WOP436.UniformOmegaExponentMeaning
set_option autoImplicit false
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Indexed
open L2Logic.CodedOmega
open PALogic.Spec.PA
open Aperture.Bridge
variable {U : Type} (M : U → Nat → Prop)
theorem pairIndexed (a : Env) (s : IndexEnv U) (x y z : Term) :
    (pairFormula x y z).holdsIndexed M a s ↔ pair (x.eval a) (y.eval a) = z.eval a := by
  change z.eval a + z.eval a = (x.eval a + y.eval a)*(x.eval a + y.eval a+1)+(y.eval a+y.eval a) ↔ _
  unfold pair Aperture.Batch.encode
  rw [← twiceTri]
  omega
theorem graphIndexed (a : Env) (s : IndexEnv U) (X z : Nat) (x y : Term)
    (hx : z ∉ x.vars) (hy : z ∉ y.vars) :
    (graphMember X z x y).holdsIndexed M a s ↔ M (s X) (pair (x.eval a) (y.eval a)) := by
  classical
  unfold graphMember L2.Form.ex0
  change (¬∀ v, ¬(L2.Form.and (pairFormula x y (.var z)) (.mem (.var z) X)).holdsIndexed M (a.update z v) s) ↔ _
  rw [Classical.not_forall_not]
  simp only [l2_and_holds,pairIndexed, PALogic.Spec.PA.Term.eval,Form.holdsIndexed,Env.update,ite_true]
  -- The bound variable is distinct from all variables in x and y.
  have ex (v : Nat) : x.eval (a.update z v)=x.eval a := PALogic.PATrace.eval_update_of_not_mem a x z v hx
  have ey (v : Nat) : y.eval (a.update z v)=y.eval a := PALogic.PATrace.eval_update_of_not_mem a y z v hy
  change (∃ v, pair (x.eval (a.update z v)) (y.eval (a.update z v))=v ∧ M (s X) v) ↔ _
  simp only [ex,ey]
  exact ⟨fun ⟨_,h,hv⟩ => h ▸ hv, fun h => ⟨_,rfl,h⟩⟩

theorem domainMeaning (a : Env) (s : IndexEnv U) :
    powDom.holdsIndexed M a s ↔ validMeaning M s (a 1) := by
  rw [powDom,Relation.compile_holds]
  exact validExact M s _
theorem comparisonMeaning (a : Env) (s : IndexEnv U) :
    powLess.holdsIndexed M a s ↔ lessMeaning M s (a 2) (a 1) := by
  rw [powLess,Relation.compile_holds]
  exact lessExact M s _ _
theorem inputDomainMeaning (a : Env) (s : IndexEnv U) :
    inDom.holdsIndexed M a s ↔ M (s 1) (a 1) := by
  rw [inDom,Relation.compile_holds]
  rfl
theorem inputComparisonMeaning (a : Env) (s : IndexEnv U) :
    inLess.holdsIndexed M a s ↔ M (s 2) (pair (a 2) (a 1)) := by
  rw [inLess,Relation.compile_holds,lessXMeaning]
  rfl

#print axioms graphIndexed
#print axioms domainMeaning
#print axioms comparisonMeaning
end L2Logic.OmegaExponent
