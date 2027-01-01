import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationCollectWitness

/-! Numerical projection of the actual candidate witness constructor.
Only the real arities (zero, one, two) are needed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open OrdinalAnalysis NativeLongAsk OrderFormation

def liftCandidate {n : Nat} {A : Fin n→Type} {B : Type}
    (xs : (i:Fin n)→Option (A i)) (W : (i:Fin n)→A i→Type) (V : B→Type)
    (pot : ((i:Fin n)→A i)→B)
    (make : ∀ (p : (i:Fin n)→A i),(∀ i,W i (p i))→V (pot p))
    (h : ∀ i,Aggregate.AtOption (W i) (xs i)) :
    Aggregate.AtOption V ((Aggregate.collect xs).map pot) := by
  have hw := Aggregate.collectWitness xs W h
  cases hc : Aggregate.collect xs with
  | none=>rw [hc] at hw; exact PEmpty.elim hw
  | some p=>rw [hc] at hw; exact make p hw

theorem liftCandidateEq {S : Type} {F : Aggregate.Formation S} (A : Aggregate.Algebra F) {s : S}
    (f : (s : S)→Option (A.Potential s)) (r : F.Rule s)
    (a : (i : Fin (F.arity r))→A.Source (F.premise r i))
    (h : ∀ i, Aggregate.AtOption (A.Related (F.premise r i) (a i)) (f (F.premise r i))) :
    A.candidateWitness f r a h =
      liftCandidate (fun i=>f (F.premise r i)) (fun i=>A.Related (F.premise r i) (a i))
        (A.Related s (A.source r a)) (A.potential r) (A.relatedRule r a) h := rfl

theorem liftCandidateSomeCode {n : Nat} {A : Fin n→Type} {B : Type} (hn : n≤2)
    (xs : (i:Fin n)→A i) (W : (i:Fin n)→A i→Type) (V : B→Type)
    (pot : ((i:Fin n)→A i)→B)
    (make : ∀ (p : (i:Fin n)→A i),(∀ i,W i (p i))→V (pot p))
    (c : ∀ i a,W i a→RCode) (out : ∀ b,V b→RCode) (code : (Fin n→RCode)→RCode)
    (hcode : ∀ p h,out (pot p) (make p h)=code (fun i=>c i (p i) (h i)))
    (h : ∀ i,W i (xs i)) :
    optionCode out ((Aggregate.collect (fun i=>some (xs i))).map pot)
      (liftCandidate (fun i=>some (xs i)) W V pot make h)=code (fun i=>c i (xs i) (h i)) := by
  have nn : n=0∨n=1∨n=2 := by omega
  rcases nn with rfl|rfl|rfl
  · change out _ (make _ _) = _
    rw [hcode]
    congr; funext i; exact i.elim0
  · change out _ (make _ _) = _
    rw [hcode]
    congr; funext i; exact Fin.cases rfl (fun j=>j.elim0) i
  · change out _ (make _ _) = _
    rw [hcode]
    congr; funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>k.elim0) j) i

theorem liftCandidateCode {n : Nat} {A : Fin n→Type} {B : Type} (hn : n≤2)
    (xs : (i:Fin n)→Option (A i)) (W : (i:Fin n)→A i→Type) (V : B→Type)
    (pot : ((i:Fin n)→A i)→B)
    (make : ∀ (p : (i:Fin n)→A i),(∀ i,W i (p i))→V (pot p))
    (c : ∀ i a,W i a→RCode) (out : ∀ b,V b→RCode) (code : (Fin n→RCode)→RCode)
    (hcode : ∀ p h,out (pot p) (make p h)=code (fun i=>c i (p i) (h i)))
    (h : ∀ i,Aggregate.AtOption (W i) (xs i)) :
    optionCode out ((Aggregate.collect xs).map pot)
      (liftCandidate xs W V pot make h)=code (fun i=>optionCode (c i) (xs i) (h i)) := by
  let vs := fun i=>presentValue (xs i) (h i)
  have E : xs=fun i=>some (vs i) := funext fun i=>presentValueEq (xs i) (h i)
  generalize hv : vs = v at E
  subst xs
  exact liftCandidateSomeCode hn v W V pot make c out code hcode h

#print axioms liftCandidateEq
#print axioms liftCandidateCode
end NativeLongAsk.OrderSemantic.ErasedSynthesis
