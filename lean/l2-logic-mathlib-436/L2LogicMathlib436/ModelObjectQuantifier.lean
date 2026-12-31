import L2LogicMathlib436.ModelObjectInference
import L2Logic.RelationFreshQuantifier

/-! Actual semantic clauses give internal generalization and evaluation
rules for raw numeric and set-binder formula codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def rawAll0Body (S : Nat) : Relation 5 :=
  satCode S (.proj 4) (push (.proj 3) (.proj 0) (.proj 1)) (.proj 2)

def rawAll1Body (S : Nat) : Relation 5 :=
  satCode S (.proj 4) (.proj 1) (push (.proj 3) (.proj 0) (.proj 2))

theorem rawAll0Intro {R S : Nat} (h : InstanceRules T Γ R S) (a b x p c : Term)
    (valid : D T Γ ((formValid (.proj 3 : PR 4)).compile (terms4 a b x p)))
    (code : D T Γ (graph (code2 5 (.proj 2 : PR 4) (.proj 3)) (terms4 a b x p) c))
    (body : ∀ y, (∀ f∈Γ,y∉f.freeNumVars) → D T Γ ((rawAll0Body S).compile (Fin.cases (.var y) (terms4 a b x p)))) :
    D T Γ (satAt S c a b) := by
  let ts:=terms4 a b x p
  let H:=under T Γ
  have clause:=h.all0 ts
  change D T Γ (.imp ((formValid (.proj 3 : PR 4)).compile ts) (.iff
    ((satCode S (code2 5 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile ts)
    ((Relation.all (rawAll0Body S)).compile ts))) at clause
  have d := Relation.allCompileIntroFresh (rawAll0Body S) ts [] (fun y _ _ hf=>body y hf)
  have g:=mp (H.iff_mpr (mp clause valid)) d
  exact (satValue S (code2 5 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mp g

theorem rawAll0Elim {R S : Nat} (h : InstanceRules T Γ R S) (a b x p c v : Term)
    (valid : D T Γ ((formValid (.proj 3 : PR 4)).compile (terms4 a b x p)))
    (code : D T Γ (graph (code2 5 (.proj 2 : PR 4) (.proj 3)) (terms4 a b x p) c))
    (d : D T Γ (satAt S c a b)) :
    D T Γ ((rawAll0Body S).compile (Fin.cases v (terms4 a b x p))) := by
  let ts:=terms4 a b x p
  let H:=under T Γ
  have clause:=h.all0 ts
  change D T Γ (.imp ((formValid (.proj 3 : PR 4)).compile ts) (.iff
    ((satCode S (code2 5 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile ts)
    ((Relation.all (rawAll0Body S)).compile ts))) at clause
  have g:=(satValue S (code2 5 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mpr d
  exact Relation.allCompileElim (rawAll0Body S) ts v (mp (H.iff_mp (mp clause valid)) g)

theorem rawAll1Intro {R S : Nat} (h : InstanceRules T Γ R S) (a b x p c : Term)
    (valid : D T Γ ((formValid (.proj 3 : PR 4)).compile (terms4 a b x p)))
    (code : D T Γ (graph (code2 6 (.proj 2 : PR 4) (.proj 3)) (terms4 a b x p) c))
    (body : ∀ y, (∀ f∈Γ,y∉f.freeNumVars) → D T Γ ((rawAll1Body S).compile (Fin.cases (.var y) (terms4 a b x p)))) :
    D T Γ (satAt S c a b) := by
  let ts:=terms4 a b x p
  let H:=under T Γ
  have clause:=h.all1 ts
  change D T Γ (.imp ((formValid (.proj 3 : PR 4)).compile ts) (.iff
    ((satCode S (code2 6 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile ts)
    ((Relation.all (rawAll1Body S)).compile ts))) at clause
  have d := Relation.allCompileIntroFresh (rawAll1Body S) ts [] (fun y _ _ hf=>body y hf)
  have g:=mp (H.iff_mpr (mp clause valid)) d
  exact (satValue S (code2 6 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mp g

theorem rawAll1Elim {R S : Nat} (h : InstanceRules T Γ R S) (a b x p c v : Term)
    (valid : D T Γ ((formValid (.proj 3 : PR 4)).compile (terms4 a b x p)))
    (code : D T Γ (graph (code2 6 (.proj 2 : PR 4) (.proj 3)) (terms4 a b x p) c))
    (d : D T Γ (satAt S c a b)) :
    D T Γ ((rawAll1Body S).compile (Fin.cases v (terms4 a b x p))) := by
  let ts:=terms4 a b x p
  let H:=under T Γ
  have clause:=h.all1 ts
  change D T Γ (.imp ((formValid (.proj 3 : PR 4)).compile ts) (.iff
    ((satCode S (code2 6 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile ts)
    ((Relation.all (rawAll1Body S)).compile ts))) at clause
  have g:=(satValue S (code2 6 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) ts c a b code (eqRefl _) (eqRefl _)).mpr d
  exact Relation.allCompileElim (rawAll1Body S) ts v (mp (H.iff_mp (mp clause valid)) g)

#print axioms rawAll0Intro
#print axioms rawAll0Elim
#print axioms rawAll1Intro
#print axioms rawAll1Elim
end L2Logic.Arithmetized
