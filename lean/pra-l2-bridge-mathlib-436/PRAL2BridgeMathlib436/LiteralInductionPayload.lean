import PRAL2BridgeMathlib436.LiteralSubstitutionSound
import L2Logic.RelationOrdinaryInduction

/-! The exact arithmetic term evaluators used by the original induction
schema: zero and the successor of its induction variable. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local notation "pair" => Aperture.Code.pair
local notation "push" => L2Logic.Arithmetized.push
attribute [local instance] Classical.propDecidable

def zeroTermCode {m : Nat} : PR m := code1 1 .zero
def succVarCode {m : Nat} (x : PR m) := code1 2 (code1 0 x)
def inductionCode {m : Nat} (x p : PR m) :=
  code2 3 (subResult true p x zeroTermCode)
    (code2 3 (code2 5 x (code2 3 p (subResult true p x (succVarCode x)))) (code2 5 x p))

def quantPr {m : Nat} (x p a b : PR m) : PR (m+1) :=
  pair (shifted p) (pair (quantA 5 a x) (quantB 5 b x))
def zeroArgs (m : Nat) : Fin (m+1)→PR m:=Fin.cases .zero (fun i=>.proj i)
def succArgs (m : Nat) : Fin (m+1)→PR (m+1):=
  Fin.cases (inc (.proj 0)) (fun i=>.proj i.succ)

theorem zeroPayload {M : Type} [Ops M] [Model M] {m : Nat} (x p a b : PR m) (xs : Fin m→M) :
    eval (pair p (pair (subAProg true x zeroTermCode a) b)) xs=
      eval (composeInputs (quantPr x p a b) (zeroArgs m)) xs := by
  rw [evalComposeInputs]
  simp only [quantPr,quantA,quantB,ite_true,show (5:Nat)≠6 from by decide,ite_false,evalShifted,
    subAProg,L2Logic.Arithmetized.push,incE,pairE,zeroArgs,Fin.cases_succ,Fin.cases_zero,Equations.proj,Equations.zero]
  have ev:eval (termEvalPR a (zeroTermCode : PR m)) xs=Z:=by
    rw [termEvalPR,twoE,zeroTermCode,code1Model,Equations.zero]
    exact termEvalZero (eval a xs)
  rw [ev]


def succQuantA {m : Nat} (x a : PR m) : PR (m+1) :=
  push (shifted x) (inc (.proj 0)) (shifted a)

theorem succQuantPayload {M : Type} [Ops M] [Model M] {m : Nat} (x p a b : PR m) (xs : Fin (m+1)→M) :
    eval (pair (shifted p) (pair (succQuantA x a) (quantB 5 b x))) xs=
      eval (composeInputs (quantPr x p a b) (succArgs m)) xs := by
  rw [evalComposeInputs]
  simp only [quantPr,quantA,quantB,ite_true,show (5:Nat)≠6 from by decide,ite_false,evalShifted,
    succQuantA,L2Logic.Arithmetized.push,incE,pairE,succArgs,Fin.cases_succ,Fin.cases_zero,Equations.proj]

theorem shiftedSubGuardProof {m : Nat} (num : Bool) (p x t : PR m) (ts : Fin m→Term) (v : Term)
    (g:D T Γ (graph (subGuard num p x t) ts (.num 1))) :
    D T Γ (graph (subGuard num (shifted p) (shifted x) (shifted t)) (Fin.cases v ts) (.num 1)) := by
  apply graphFromModelPredicateImp (shifted (subGuard num p x t)) _ ?_ (Fin.cases v ts)
    ((shiftedGraph (subGuard num p x t) ts v (.num 1)).mpr g)
  intro M _ _ xs h
  rw [evalShifted] at h
  apply (subGuardIff num _ _ _ xs).mpr
  simp only [evalShifted]
  exact (subGuardIff num p x t (fun i=>xs i.succ)).mp h

theorem succScopeGuard {m : Nat} (x p a b : PR m) (ts : Fin (m+1)→Term)
    (g:D T Γ (graph (subGuard true (shifted p) (shifted x) (shifted (succVarCode x))) ts (.num 1))) :
    D T Γ (graph (scopeGuard (shifted p)
      (subAProg true (shifted x) (shifted (succVarCode x)) (quantA 5 a x)) (quantB 5 b x)
      (succQuantA x a) (quantB 5 b x)) ts (.num 1)) := by
  apply graphFromModelPredicateImp _ _ ?_ ts g
  intro M _ _ xs h
  apply (scopeGuardIff _ _ _ _ _ xs).mpr
  have valid:=((subGuardIff true _ _ _ xs).mp h).1
  refine ⟨valid,?_,fun _ _ _=>rfl⟩
  intro i _ _
  let X:=eval x (fun i=>xs i.succ)
  let A:=eval a (fun i=>xs i.succ)
  let v:=xs 0
  have ev : termEvalM (updateWord X v A) (codeOneM 2 (codeOneM 0 X))=S v := by
    rw [termEvalSucc,termEvalVar]
    change S (lookupM (updateWord X v A) X)=S v
    rw [lookupUpdate,ite_eq_left rfl]
  simp only [subAProgModel,subUpdateA,ite_true,evalShifted,quantA,succQuantA,L2Logic.Arithmetized.push,incE,pairE,
    Equations.proj,succVarCode,code1Model]
  change lookupM (updateWord X (termEvalM (updateWord X v A) (codeOneM 2 (codeOneM 0 X))) (updateWord X v A)) i=
    lookupM (updateWord X (S v) A) i
  rw [ev]
  exact lookupShadow _ _ _ _ _

#print axioms zeroPayload
#print axioms succQuantPayload
#print axioms succScopeGuard
end L2Logic.CodedOmega.Literal.L2Transfer
