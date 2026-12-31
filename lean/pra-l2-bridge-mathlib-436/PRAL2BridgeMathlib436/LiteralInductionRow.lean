import PRAL2BridgeMathlib436.LiteralInductionTruth
import PRAL2BridgeMathlib436.LiteralEqualitySubstitutionRow

/-! Truth of the original checked induction axiom row. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable
local notation "pair" => Aperture.Code.pair

def row19Term {m : Nat} (succ : Bool) (x : PR m) := if succ then succVarCode x else zeroTermCode
def row19Safe (succ : Bool) : PR 1 :=
  two safeNumLiteral (pair (rowArg 0) (row19Term succ (rowArg 0))) (rowArg 1)
def row19Arith : PR 1:=one arithLiteral (rowArg 1)
def row19Guard : PR 1 := andPR (andPR row19Arith (row19Safe false)) (row19Safe true)
def row19Result : PR 1 := inductionCode (rowArg 0) (rowArg 1)

theorem row19SafeModel {M : Type} [Ops M] [Model M] (succ : Bool) (xs : Fin 4→M)
    (h:eval (lift2 (axInputGuard (row19Safe succ))) xs=O) :
    safeM true (eval (lift2 (axArg 0)) xs) (eval (row19Term succ (lift2 (axArg 0))) xs) (eval (lift2 (axArg 1)) xs)≠Z := by
  cases succ <;>
    simp only [lift2M,at2,axInputGuard,nonzeroPRModel,oneE,at1,row19Safe,twoE,pairE,rowArg,listArgM,Equations.proj,
      row19Term,Bool.false_eq_true,ite_false,ite_true,zeroTermCode,succVarCode,code1Model,Equations.zero,axArg] at h ⊢
  · intro e
    let z:=eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))
    change (if safeM true (slot (lit 0) z) (codeOneM 1 Z) (slot (lit 1) z)=Z then Z else O)=O at h
    rw [ite_eq_left e] at h
    exact Equations.nz Z h.symm
  · intro e
    let z:=eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))
    change (if safeM true (slot (lit 0) z) (codeOneM 2 (codeOneM 0 (slot (lit 0) z))) (slot (lit 1) z)=Z then Z else O)=O at h
    rw [ite_eq_left e] at h
    exact Equations.nz Z h.symm

theorem row19SubGuard (succ : Bool) (e n a b : Term)
    (vp:D T Γ ((formValid (lift2 (axArg 1))).compile (terms4 e n a b)))
    (g:D T Γ (graph (lift2 (axInputGuard (row19Safe succ))) (terms4 e n a b) (.num 1))) :
    D T Γ (graph (subGuard true (lift2 (axArg 1)) (lift2 (axArg 0)) (row19Term succ (lift2 (axArg 0)))) (terms4 e n a b) (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ (terms4 e n a b) vp g
  intro M _ _ xs v gg
  apply (subGuardIff true _ _ _ xs).mpr
  refine ⟨(formValidModel _ _).mp v,?_,row19SafeModel succ xs gg⟩
  intro _
  cases succ
  · simp only [row19Term,Bool.false_eq_true,ite_false,zeroTermCode,code1Model,Equations.zero]
    exact termZeroValid
  · simp only [row19Term,ite_true,succVarCode,code1Model]
    exact (termSuccValid _).mpr (termVarValid _)

theorem row19ResultModel {M : Type} [Ops M] [Model M] (xs : Fin 4→M) :
    eval (lift2 (one row19Result axInput)) xs=eval (inductionCode (lift2 (axArg 0)) (lift2 (axArg 1))) xs := by
  simp only [lift2M,at2,oneE,at1,row19Result,inductionCode,code2,pairE,constE,rowArg,listArgM,Equations.proj,axArg,subResult,twoE,
    zeroTermCode,succVarCode,code1Model,Equations.zero]
  rfl

theorem row19Truth {R S : Nat} (h:InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1))) (tag:D T Γ (graph (axTag 19) (args2 e n) (.num 1)))
    (dc:D T Γ (graph bodyConclusion (args2 e n) c)) : D T Γ (satAt S c a b) := by
  have facts:=axRowFacts ⟨19,by decide⟩ 2 [heightArg 1] row19Guard row19Result rfl (args2 e n) ok tag
  have vp:=axArgValidLift 1 e n a b (facts.heights _ (by simp))
  have g0: D T Γ (graph (lift2 (axInputGuard row19Guard)) (terms4 e n a b) (.num 1)):=
    (lift2Value _ e n a b _).mpr facts.guardValid
  have gA:D T Γ (graph (lift2 (axInputGuard (andPR row19Arith (row19Safe false)))) (terms4 e n a b) (.num 1)):=
    graphFromModelPredicateImp _ _ (fun _ _ _ xs e=>rowGuardComponent (andPR row19Arith (row19Safe false)) (row19Safe true) false xs e) _ g0
  have gb:D T Γ (graph (lift2 (axInputGuard (row19Safe false))) (terms4 e n a b) (.num 1)):=
    graphFromModelPredicateImp _ _ (fun _ _ _ xs e=>rowGuardComponent row19Arith (row19Safe false) true xs e) _ gA
  have gc:D T Γ (graph (lift2 (axInputGuard (row19Safe true))) (terms4 e n a b) (.num 1)):=
    graphFromModelPredicateImp _ _ (fun _ _ _ xs e=>rowGuardComponent (andPR row19Arith (row19Safe false)) (row19Safe true) true xs e) _ g0
  have gz:=row19SubGuard false e n a b vp gb
  have gs:=row19SubGuard true e n a b vp gc
  have d:=computedInduction h (lift2 (axArg 0)) (lift2 (axArg 1)) (.proj 2) (.proj 3) (terms4 e n a b) gz gs
  have code:=schemaCodeReadback row19Result _ e n a b c (fun _ _ _ xs=>row19ResultModel xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b code (eqRefl _) (eqRefl _)).mp d

#print axioms row19Truth
end L2Logic.CodedOmega.Literal.L2Transfer
