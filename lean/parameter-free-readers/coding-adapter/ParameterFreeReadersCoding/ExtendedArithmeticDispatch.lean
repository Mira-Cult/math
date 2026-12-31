import ParameterFreeReadersCoding.ExtendedArithmeticID
import ParameterFreeReadersCoding.BuchholzWordCode

set_option maxHeartbeats 150000
namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code RowRealizability RowReaders

/-- Tag 0 is ordinary equality of the first two packed arguments.
All other tags are supplied by a literal primitive-recursive program;
its output is normalized to one Boolean bit. -/
def extendedCheckPR (other : PR 2) : PR 2 :=
  let w : PR 2 := .proj 1
  let yes := inc (.zero : PR 2)
  chooseZero (.proj 0) (eqIf (hd w) (hd (tl w)) yes .zero)
    (eqIf (two other (.proj 0) w) yes yes .zero)

theorem extendedCheckBit (other : PR 2) (tag w : Nat) :
    test (extendedCheckPR other) tag w=0 ∨ test (extendedCheckPR other) tag w=1 := by
  unfold extendedCheckPR test
  simp only [runChoose,runEq,runInc,runTwo,runHd,runTl]
  split <;> split <;> simp

theorem extendedCheckEquality (other : PR 2) (x y : Nat) :
    test (extendedCheckPR other) 0 (pack [x,y])=1 ↔ x=y := by
  unfold extendedCheckPR test
  simp only [runChoose,runEq,runInc,runHd,runTl]
  simp [pack,decoded]

def extTruth (other : PR 2) (s : Nat) (xs : List Nat) : Prop :=
  if s=0 ∧ 3≤xs.length then test (extendedCheckPR other) (xs.headD 0) (pack xs.tail)=1
  else arithmeticTruth s xs

theorem extTruthEq (other : PR 2) (i j : Nat) :
    extTruth other 0 [0,i,j] ↔ i=j := by
  simpa [extTruth] using extendedCheckEquality other i j

structure ExtensionDispatch (op : Op) (offset succCode extraCode : Nat) (other : PR 2) : Prop where
  base : ArithmeticDispatch op offset
  succ : ∀ n, op succCode n 0=n+1
  extra : ∀ tag w, op extraCode tag w=test (extendedCheckPR other) tag w

/-- Pack variable and literal arguments through the verified real
binary pairing and successor operations. -/
def argPackTerm (offset succCode : Nat) (ρ : Nat → Nat) : List Argument → Term
  | [] => .num 0
  | a::xs => .prim succCode (.prim (offset+5) (argTerm ρ a)
      (argPackTerm offset succCode ρ xs)) (.num 0)

theorem argPackTyped (offset succCode : Nat) (ρ : Nat → Nat) (xs : List Argument) (Γ : List Ty)
    (h : NumTypedEnv ρ Γ (xs.flatMap Argument.vars)) :
    LevelTyped 0 Γ (argPackTerm offset succCode ρ xs) .nat := by
  induction xs with
  | nil => exact .num
  | cons a xs ih =>
    exact .prim (.prim (argTermTyped (fun i hi => h i (List.mem_flatMap.mpr ⟨a,by simp,hi⟩)))
      (ih (fun i hi => h i (by simpa only [List.flatMap_cons,List.mem_append] using Or.inr hi)))) .num

theorem argPackEval {op offset succCode extraCode other}
    (H : ExtensionDispatch op offset succCode extraCode other)
    (ρ ν : Nat → Nat) (xs : List Argument) (E : List Value)
    (h : NumRealEnv ρ ν E (xs.flatMap Argument.vars)) :
    Eval op (argPackTerm offset succCode ρ xs) E (.num (pack (xs.map (argNat ν)))) := by
  induction xs with
  | nil => exact .num
  | cons a xs ih =>
    have hp : op (offset+5) (argNat ν a) (pack (xs.map (argNat ν)))=
        encode (argNat ν a) (pack (xs.map (argNat ν))) := by
      rw [H.base 5 (by decide)]; exact pairPRExact _ _
    change Eval op _ E (.num (encode (argNat ν a) (pack (xs.map (argNat ν)))+1))
    rw [← H.succ (encode (argNat ν a) (pack (xs.map (argNat ν)))),← hp]
    exact .prim (.prim (argTermEval (fun i hi => h i (List.mem_flatMap.mpr ⟨a,by simp,hi⟩)))
      (ih (fun i hi => h i (by simpa only [List.flatMap_cons,List.mem_append] using Or.inr hi)))) .num

def extAtomTerm (offset succCode extraCode : Nat) (ρ : Nat → Nat) (s : Nat) (xs : List Argument) : Term :=
  if s=0 ∧ 3≤xs.length then .prim extraCode (argTerm ρ (xs.headD (.lit 0)))
      (argPackTerm offset succCode ρ xs.tail)
  else (atomPlan s xs).term offset ρ

theorem extAtomEval {op offset succCode extraCode other}
    (H : ExtensionDispatch op offset succCode extraCode other)
    (ρ ν : Nat → Nat) (s : Nat) (xs : List Argument) (E : List Value)
    (h : NumRealEnv ρ ν E (xs.flatMap Argument.vars)) :
    Eval op (extAtomTerm offset succCode extraCode ρ s xs) E
      (.num (if s=0 ∧ 3≤xs.length then
        test (extendedCheckPR other) (argNat ν (xs.headD (.lit 0))) (pack (xs.tail.map (argNat ν)))
        else (atomPlan s xs).value ν)) := by
  unfold extAtomTerm
  split
  · rename_i hs
    cases xs with
    | nil => simp at hs
    | cons a xs =>
      simp only [List.headD_cons,List.tail_cons]
      rw [← H.extra]
      exact .prim (argTermEval (fun i hi => h i (List.mem_flatMap.mpr ⟨a,by simp,hi⟩)))
        (argPackEval H ρ ν xs E (fun i hi => h i (by
          simpa only [List.flatMap_cons,List.mem_append] using Or.inr hi)))
  · apply AtomPlan.eval _ H.base
    intro i hi
    obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨a,atomPlanArgs s xs a ha,hi⟩)

def extendedAtomDecision {op offset succCode extraCode other}
    (H : ExtensionDispatch op offset succCode extraCode other) : AtomDecision op (extTruth other) where
  term := extAtomTerm offset succCode extraCode
  typed := by
    intro ρ s xs Γ h
    unfold extAtomTerm
    split
    · rename_i hs
      cases xs with
      | nil => simp at hs
      | cons a xs =>
        exact .prim (argTermTyped (fun i hi => h i (List.mem_flatMap.mpr ⟨a,by simp,hi⟩)))
          (argPackTyped offset succCode ρ xs Γ (fun i hi => h i (by
            simpa only [List.flatMap_cons,List.mem_append] using Or.inr hi)))
    · exact AtomPlan.typed _ _ _ _ (fun i hi => by
        obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp hi
        exact h i (List.mem_flatMap.mpr ⟨a,atomPlanArgs s xs a ha,hi⟩))
  trueEval := by
    intro ρ s xs E ν h ht
    have he := extAtomEval H ρ ν s xs E h
    unfold extTruth at ht
    simp only [List.length_map] at ht
    by_cases hc : s=0 ∧ 3≤xs.length
    · rw [ite_eq_left hc] at he ht
      have hhead : (xs.map (argNat ν)).headD 0=argNat ν (xs.headD (.lit 0)) := by cases xs <;> rfl
      have htail : (xs.map (argNat ν)).tail=xs.tail.map (argNat ν) := by cases xs <;> rfl
      rw [hhead,htail] at ht
      rw [ht] at he
      exact he
    · rw [ite_eq_right hc] at he ht
      rw [(atomPlanTruth s xs ν).mp ht] at he
      exact he
  falseEval := by
    intro ρ s xs E ν h ht
    have he := extAtomEval H ρ ν s xs E h
    unfold extTruth at ht
    simp only [List.length_map] at ht
    by_cases hc : s=0 ∧ 3≤xs.length
    · rw [ite_eq_left hc] at he ht
      have hhead : (xs.map (argNat ν)).headD 0=argNat ν (xs.headD (.lit 0)) := by cases xs <;> rfl
      have htail : (xs.map (argNat ν)).tail=xs.tail.map (argNat ν) := by cases xs <;> rfl
      rw [hhead,htail] at ht
      rcases extendedCheckBit other (argNat ν (xs.headD (.lit 0))) (pack (xs.tail.map (argNat ν))) with hh|hh
      · rw [hh] at he; exact he
      · exact False.elim (ht hh)
    · rw [ite_eq_right hc] at he ht
      rcases (atomPlan s xs).bit ν with hh|hh
      · rw [hh] at he; exact he
      · exact False.elim (ht ((atomPlanTruth s xs ν).mpr hh))

def literalExtendedArithmetic {op offset succCode extraCode other}
    (H : ExtensionDispatch op offset succCode extraCode other) : ExtendedArithmetic op where
  truth := extTruth other
  decide := extendedAtomDecision H
  succCode := succCode
  succCorrect := H.succ
  succTruth := by intro i; simp [extTruth,arithmeticTruth]
  eqSymbol := 0
  eqTag := 0
  eqArithmetic := by decide
  eqTruth := fun i j => (extTruthEq other i j).mp

#print axioms extendedAtomDecision
#print axioms literalExtendedArithmetic

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code

def extendedRoster (other : PR 2) : List (PR 2) :=
  arithmeticRoster++[inc (.proj 0),extendedCheckPR other]

theorem extendedDispatchAppend (source : List (PR 2)) (other : PR 2) :
    ExtensionDispatch
      (Numeric.dispatch (Numeric.dispatcher (source++extendedRoster other)))
      source.length (source.length+6) (source.length+7) other := by
  constructor
  · intro j hj a b
    rw [Numeric.dispatcherExact,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    unfold extendedRoster
    rw [List.getElem?_append_left (by simpa [arithmeticRoster] using hj)]
  · intro i
    rw [Numeric.dispatcherExact,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    change test (inc (.proj 0)) i 0=i+1
    rfl
  · intro tag w
    rw [Numeric.dispatcherExact,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl

/-- Actual numerical dispatcher, with exact positions and source
arity. Not merely an assumption of coherent arithmetic operations. -/
def concreteExtendedArithmetic (source : List (PR 2)) (other : PR 2) :
    ExtendedArithmetic (Numeric.dispatch (Numeric.dispatcher (source++extendedRoster other))) :=
  literalExtendedArithmetic (extendedDispatchAppend source other)

#print axioms concreteExtendedArithmetic

end ParameterFreeReaders.ObjectID
