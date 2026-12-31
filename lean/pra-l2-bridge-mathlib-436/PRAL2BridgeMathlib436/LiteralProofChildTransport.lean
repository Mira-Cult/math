import PRAL2BridgeMathlib436.LiteralProofValueTransport
import L2LogicMathlib436.ModelObjectQuantifier
import PRAL2BridgeMathlib436.ModelComputedInference

/-! Actual child-program composition and satisfaction transport. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def childInputs (i : Nat) : Fin 2→PR 2 := Fin.cases (.proj 0) (Fin.cases (bodyArg i) Fin.elim0)
def args2 (a b : Term) : Fin 2→Term := Fin.cases a (Fin.cases b Fin.elim0)

theorem childComposeModel (p : PR 2) (i : Nat) {M : Type} [Ops M] [Model M] (xs : Fin 2→M) :
    eval (.comp p (childInputs i)) xs=at2 p (xs 0) (eval (bodyArg i) xs) := by
  rw [Equations.comp]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.elim0 l) k) j
  · rw [childInputs,Fin.cases_zero,Equations.proj];rfl
  · rfl

theorem childAcceptedValue (i : Nat) (e n v : Term) (dv : D T Γ (graph (bodyArg i) (args2 e n) v))
    (h : D T Γ (graph (bodyChildAccepted i) (args2 e n) (.num 1))) :
    D T Γ (graph bodyAccepted (args2 e v) (.num 1)) := by
  have eq : D T Γ (graph (bodyChildAccepted i) (args2 e n) (.num 1)) ↔
    D T Γ (graph (.comp bodyAccepted (childInputs i)) (args2 e n) (.num 1)) := by
    apply graphFromModelEquality
    intro M _ _ xs
    rw [bodyChildAccepted,nonzeroPRModel,bodyChildM,childComposeModel,bodyArgM]
    unfold at2
    rw [bodyAcceptedM];rfl
  apply (graphCompValues bodyAccepted (childInputs i) (args2 e n) (args2 e v) (.num 1) ?_).mp (eq.mp h)
  intro j
  refine Fin.cases (eqRefl _) (fun k=>Fin.cases dv (fun l=>Fin.elim0 l) k) j

theorem childConclusionValue (i : Nat) (e n v c : Term) (dv : D T Γ (graph (bodyArg i) (args2 e n) v))
    (h : D T Γ (graph bodyConclusion (args2 e v) c)) : D T Γ (graph (childConclusion i) (args2 e n) c) := by
  have eq : D T Γ (graph (childConclusion i) (args2 e n) c) ↔
      D T Γ (graph (.comp bodyConclusion (childInputs i)) (args2 e n) c) := by
    apply graphFromModelEquality
    intro M _ _ xs
    rw [childConclusion,tailE,bodyChildM,childComposeModel,bodyArgM]
    unfold at2
    rw [bodyConclusionM];rfl
  apply eq.mpr
  apply (graphCompValues bodyConclusion (childInputs i) (args2 e n) (args2 e v) c ?_).mpr h
  intro j
  refine Fin.cases (eqRefl _) (fun k=>Fin.cases dv (fun l=>Fin.elim0 l) k) j

theorem satFormulaValueEq (S : Nat) (p q a b : Term) (h : D T Γ (.eq p q)) :
    D T Γ (satAt S p a b) ↔ D T Γ (satAt S q a b) :=
  satValue S (.proj 0) (.proj 1) (.proj 2) (terms3 p a b) q a b h (eqRefl _) (eqRefl _)

theorem tagPairValue {k : Nat} (t : Nat) (p q : PR k) (ts : Fin k→Term) (x y c a b : Term)
    (dp : D T Γ (graph p ts x)) (dq : D T Γ (graph q ts y)) :
    D T Γ (graph (tagPair t p q) ts c) ↔ D T Γ (graph (code2 t (.proj 2 : PR 4) (.proj 3)) (terms4 a b x y) c) := by
  let f:=code2 t (.proj 0 : PR 2) (.proj 1)
  let gs : Fin 2→PR k:=Fin.cases p (Fin.cases q Fin.elim0)
  let hs : Fin 2→PR 4:=Fin.cases (.proj 2) (Fin.cases (.proj 3) Fin.elim0)
  have e : composeInputs f gs=tagPair t p q := by
    unfold f; rw [composeInputCode2];rfl
  have j : composeInputs f hs=code2 t (.proj 2 : PR 4) (.proj 3) := by
    unfold f; rw [composeInputCode2];rfl
  rw [←e,←j]
  have a1:=graphComposeInputs f gs ts (args2 x y) c
    (fun i=>Fin.cases dp (fun j=>Fin.cases dq (fun l=>Fin.elim0 l) j) i)
  have a2 : D T Γ (graph (composeInputs f hs) (terms4 a b x y) c) ↔ D T Γ (graph f (args2 x y) c) := graphComposeInputs f hs (terms4 a b x y) (args2 x y) c
    (fun i=>Fin.cases (eqRefl x) (fun j=>Fin.cases (eqRefl y) (fun l=>Fin.elim0 l) j) i)
  exact a1.trans a2.symm

#print axioms childAcceptedValue
#print axioms childConclusionValue
#print axioms tagPairValue
end L2Logic.CodedOmega.Literal.L2Transfer
