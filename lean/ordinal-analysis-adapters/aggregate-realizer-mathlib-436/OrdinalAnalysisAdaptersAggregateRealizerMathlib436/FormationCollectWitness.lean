import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationWitnessTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open OrdinalAnalysis NativeLongAsk

theorem collectWitnessSmallSome {n : Nat} {A : Fin n→Type} (hn : n≤2)
    (vs : (i:Fin n)→A i) (W : (i:Fin n)→A i→Type)
    (c : ∀ i a,W i a→RCode) (w : ∀ i,W i (vs i)) (i : Fin n) :
    optionCode (fun a h=>c i (a i) (h i)) (Aggregate.collect (fun i=>some (vs i)))
      (Aggregate.collectWitness (fun i=>some (vs i)) W w) = c i (vs i) (w i) := by
  have hn' : n=0∨n=1∨n=2 := by omega
  rcases hn' with rfl|rfl|rfl
  · exact i.elim0
  · refine Fin.cases ?_ (fun j=>j.elim0) i
    rfl
  · refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i <;> rfl

def presentValue {A : Type} {W : A→Type} (x : Option A) : Aggregate.AtOption W x→A :=
  match x with
  | none=>fun h=>PEmpty.elim h
  | some a=>fun _=>a

theorem presentValueEq {A : Type} {W : A→Type} (x : Option A) (h : Aggregate.AtOption W x) :
    x=some (presentValue x h) := by
  cases x with
  | none=>exact PEmpty.elim h
  | some=>rfl

theorem collectWitnessCode {n : Nat} {A : Fin n→Type} (hn : n≤2)
    (xs : (i : Fin n)→Option (A i)) (W : (i : Fin n)→A i→Type)
    (c : ∀ i a,W i a→RCode) (h : ∀ i, Aggregate.AtOption (W i) (xs i))
    (i : Fin n) :
    optionCode (fun a w=>c i (a i) (w i)) (Aggregate.collect xs) (Aggregate.collectWitness xs W h) =
      optionCode (c i) (xs i) (h i) := by
  let vs := fun i=>presentValue (xs i) (h i)
  have E : xs=fun i=>some (vs i) := funext fun i=>presentValueEq (xs i) (h i)
  generalize hv : vs = v at E
  subst xs
  exact collectWitnessSmallSome hn v W c h i

#print axioms collectWitnessCode
end NativeLongAsk.OrderSemantic.ErasedSynthesis
