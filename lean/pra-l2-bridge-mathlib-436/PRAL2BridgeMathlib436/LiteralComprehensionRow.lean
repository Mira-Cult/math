import PRAL2BridgeMathlib436.LiteralArithBooleanModel
import PRAL2BridgeMathlib436.LiteralArithmeticRows

/-! Actual coded-model comprehension clause implies truth of the original
arithmetic comprehension axiom row at every admitted raw code. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def caGuard : PR 1 := andPR (arithPR (rowArg 2)) (boolNot (setFreePR (rowArg 1) (rowArg 2)))
def caResult : PR 1 := arithCACode (rowArg 0) (rowArg 1) (rowArg 2)

theorem caGuardModel {M : Type} [Ops M] [Model M] (xs : Fin 2→M)
    (h:eval (axInputGuard caGuard) xs=O) :
    eval (arithPR (axArg 2)) xs=O ∧ eval (setFreePR (axArg 1) (axArg 2)) xs=Z := by
  rw [axInputGuard,nonzeroPRModel,oneE,caGuard,at1,andPRModel] at h
  have ar : eval (arithPR (rowArg 2)) (Aperture.PRA.push (eval axInput xs) Fin.elim0)=Z ∨
      eval (arithPR (rowArg 2)) (Aperture.PRA.push (eval axInput xs) Fin.elim0)=O := by
    rw [arithPR,oneE]
    exact arithModelBool _
  rcases ar with ar|ar
  · rw [ar] at h
    simp only [ite_true] at h
    exact False.elim (Equations.nz Z h.symm)
  · rw [ar,ite_eq_right (show (O:M)≠Z from Equations.nz Z),boolNot,chooseE,constE,Equations.zero,condModel] at h
    have sf : eval (setFreePR (rowArg 1) (rowArg 2)) (Aperture.PRA.push (eval axInput xs) Fin.elim0)=Z := by
      by_contra hn
      rw [ite_eq_right hn] at h
      simp only [ite_true] at h
      exact Equations.nz Z h.symm
    constructor
    · rw [arithPR,oneE,axArg]
      rw [arithPR,oneE,rowArg,listArgM,Equations.proj] at ar
      rw [listArgM];exact ar
    · rw [setFreePR,twoE,axArg,axArg,listArgM,listArgM]
      rw [setFreePR,twoE,rowArg,rowArg,listArgM,listArgM,Equations.proj] at sf
      exact sf

def caRel (S : Nat) : Relation 5 :=
  .imp (.and (formValid (.proj 4)) (.and (relEq (arithPR (.proj 4)) (constant 1)) (relEq (setFreePR (.proj 3) (.proj 4)) .zero)))
    (satCode S (arithCACode (.proj 2) (.proj 3) (.proj 4)) (.proj 0) (.proj 1))

def caArgs (a b : Term) (zs : Fin 3→Term) : Fin 5→Term :=
  Fin.cases a (Fin.cases b zs)

def caGraphArgs : Fin 3→PR 2 := fun i=>axArg i.val

theorem row20Truth {R S : Nat} (h : ModelClauses T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 20) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  have facts:=axRowFacts ⟨20,by decide⟩ 3 [heightArg 2] caGuard caResult rfl (args2 e n) ok tag
  have vp:=axArgValidLift 2 e n a b (facts.heights _ (by simp))
  apply withGraphValues caGraphArgs (args2 e n) _
  intro Δ zs ext ds
  let ts:=caArgs a b zs
  have vp0 : D T Δ ((formValid (.proj 4 : PR 5)).compile ts) := by
    have dp : D T Δ (graph (lift2 (axArg 2)) (terms4 e n a b) (zs 2)):=(lift2Value _ e n a b _).mpr (ds 2)
    exact (formValidValue (.proj 4 : PR 5) ts (zs 2) (eqRefl _)).mpr
      ((formValidValue (lift2 (axArg 2)) (terms4 e n a b) (zs 2) dp).mp (weaken vp ext))
  have guardA : D T Δ (graph (eqIf (arithPR (axArg 2)) (constant 1) (constant 1) .zero) (args2 e n) (.num 1)) := by
    apply graphFromModelPredicateImp _ _ _ _ (weaken facts.guardValid ext)
    intro M _ _ xs hh
    change eval (isEqPR (arithPR (axArg 2)) (constant 1)) xs=O
    rw [isEqPRModel,constE,(caGuardModel xs hh).1]
    change (if (O:M)=O then Aperture.PRA.S Z else Z)=O
    rw [ite_eq_left rfl];rfl
  have guardS : D T Δ (graph (eqIf (setFreePR (axArg 1) (axArg 2)) .zero (constant 1) .zero) (args2 e n) (.num 1)) := by
    apply graphFromModelPredicateImp _ _ _ _ (weaken facts.guardValid ext)
    intro M _ _ xs hh
    change eval (isEqPR (setFreePR (axArg 1) (axArg 2)) .zero) xs=O
    rw [isEqPRModel,Equations.zero,(caGuardModel xs hh).2,ite_eq_left rfl];rfl
  have ar : D T Δ ((relEq (arithPR (.proj 4 : PR 5)) (constant 1)).compile ts) := by
    let f : PR 1:=isEqPR (arithPR (.proj 0)) (constant 1)
    have v : D T Δ (graph (.comp f (fun _=>axArg 2)) (args2 e n) (.num 1)) := by
      apply (graphFromModelEquality _ _ ?_ _ _).mp guardA
      intro M _ _ xs
      change eval (isEqPR (arithPR (axArg 2)) (constant 1)) xs=eval (.comp f (fun _=>axArg 2)) xs
      rw [Equations.comp]
      simp only [f,isEqPRModel,constE,arithPR,oneE,Equations.proj]
    have d: D T Δ (graph f (fun _=>zs 2) (.num 1)):=(graphCompValues f _ _ _ _ (fun _=>ds 2)).mp v
    apply (graphCompValues f (fun _=>(.proj 4 : PR 5)) ts (fun _=>zs 2) (.num 1) (fun _=>eqRefl _)).mpr at d
    apply (graphFromModelEquality _ _ ?_ _ _).mp d
    intro M _ _ xs
    rw [Equations.comp]
    change eval f (fun _=>eval (.proj 4 : PR 5) xs)=eval (isEqPR (arithPR (.proj 4)) (constant 1)) xs
    simp only [f,isEqPRModel,arithPR,oneE,Equations.proj,constE]
  have sf : D T Δ ((relEq (setFreePR (.proj 3 : PR 5) (.proj 4)) .zero).compile ts) := by
    let f : PR 2:=isEqPR (setFreePR (.proj 0) (.proj 1)) .zero
    let fgs : Fin 2→PR 2:=Fin.cases (axArg 1) (Fin.cases (axArg 2) Fin.elim0)
    have v : D T Δ (graph (.comp f fgs) (args2 e n) (.num 1)) := by
      apply (graphFromModelEquality _ _ ?_ _ _).mp guardS
      intro M _ _ xs
      change eval (isEqPR (setFreePR (axArg 1) (axArg 2)) .zero) xs=eval (.comp f fgs) xs
      rw [Equations.comp]
      simp only [f,isEqPRModel,setFreePR,twoE,Equations.proj,Equations.zero]
      rfl
    have d : D T Δ (graph f (args2 (zs 1) (zs 2)) (.num 1)):= (graphCompValues f fgs _ _ _ (fun i=>Fin.cases (ds 1) (fun j=>Fin.cases (ds 2) (fun k=>Fin.elim0 k) j) i)).mp v
    let gs:Fin 2→PR 5:=Fin.cases (.proj 3) (Fin.cases (.proj 4) Fin.elim0)
    have dd : D T Δ (graph (.comp f gs) ts (.num 1)):=(graphCompValues f gs ts _ _ (fun i=>Fin.cases (eqRefl _) (fun j=>Fin.cases (eqRefl _) (fun k=>Fin.elim0 k) j) i)).mpr d
    apply (graphFromModelEquality _ _ ?_ _ _).mp dd
    intro M _ _ xs
    change eval (.comp f gs) xs=eval (isEqPR (setFreePR (.proj 3) (.proj 4)) .zero) xs
    rw [Equations.comp]
    simp only [f,isEqPRModel,setFreePR,twoE,Equations.proj,Equations.zero]
    have e0:eval (gs 0) xs=xs 3:=Equations.proj _ _
    have e1:eval (gs 1) xs=xs 4:=Equations.proj _ _
    rw [e0,e1]
  have clause:=closeAllApply (caRel S) ts (weaken h.comprehension ext)
  change D T Δ (.imp (.and ((formValid (.proj 4 : PR 5)).compile ts)
    (.and ((relEq (arithPR (.proj 4 : PR 5)) (constant 1)).compile ts) ((relEq (setFreePR (.proj 3 : PR 5) (.proj 4)) .zero).compile ts)))
    ((satCode S (arithCACode (.proj 2 : PR 5) (.proj 3) (.proj 4)) (.proj 0) (.proj 1)).compile ts)) at clause
  have st:=mp clause ((under T Δ).and_intro vp0 ((under T Δ).and_intro ar sf))
  -- read the exact formula code through the chosen actual row arguments
  have cg : D T Δ (graph (arithCACode (.proj 2 : PR 5) (.proj 3) (.proj 4)) ts c) := by
    let f : PR 3:=arithCACode (.proj 0) (.proj 1) (.proj 2)
    have gg : D T Δ (graph (.comp f caGraphArgs) (args2 e n) c) := by
      apply (graphFromModelEquality _ _ ?_ _ _).mp (weaken ((eqTestGraph _ _ _ _ facts.conclusionMatches).mp dc) ext)
      intro M _ _ xs
      rw [Equations.comp]
      simp only [oneE,at1,caResult,f,arithCACode,ex1Code,iffCode,andCode,code2,code1,pairE,constE,rowArg,listArgM,Equations.proj,axArg,caGraphArgs]
      rfl
    have gf : D T Δ (graph f zs c):=(graphCompValues f caGraphArgs _ _ _ ds).mp gg
    let gs : Fin 3→PR 5:=Fin.cases (.proj 2) (Fin.cases (.proj 3) (Fin.cases (.proj 4) Fin.elim0))
    have gx : D T Δ (graph (.comp f gs) ts c):=(graphCompValues f gs ts zs c (fun i=>Fin.cases (eqRefl _) (fun j=>Fin.cases (eqRefl _) (fun k=>Fin.cases (eqRefl _) (fun l=>Fin.elim0 l) k) j) i)).mpr gf
    apply (graphFromModelEquality _ _ ?_ _ _).mp gx
    intro M _ _ xs
    rw [Equations.comp]
    simp only [f,arithCACode,ex1Code,iffCode,andCode,code2,code1,pairE,constE,Equations.proj]
    have e0:eval (gs 0) xs=xs 2:=Equations.proj _ _
    have e1:eval (gs 1) xs=xs 3:=Equations.proj _ _
    have e2:eval (gs 2) xs=xs 4:=Equations.proj _ _
    rw [e0,e1,e2]
  exact (satValue S _ (.proj 0) (.proj 1) ts c a b cg (eqRefl _) (eqRefl _)).mp st

#print axioms caGuardModel
#print axioms row20Truth
end L2Logic.CodedOmega.Literal.L2Transfer
