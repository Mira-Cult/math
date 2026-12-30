import SourceProofTransport.Sponsor.StockSponsorCalls
/-!
**Search terms** · entry bound | primitive recursion on varying coded calls |
compile total function from proper subset of well-formed tasks

At launch a bound on the rank suffices. No later rank has to be computed,
and the key need not carry a numerical copy of any termination proof.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static

open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (E unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode walk walkAfterFirst walkFixed iteratePR runIteratePR)

variable {X Y Z : Type} {u v w t : X → Nat} {a b c d i j n : Nat}

variable {r : X → Nat → Nat → Prop}

def closeBound {src b : Y → Nat} (f : Clause u (Below u t v) v) (atRoot : Y → X)
    (seed : Calc src (fun x => u (atRoot x))) (height : Calc src b)
    (ok : ∀ y, t (atRoot y) ≤ b y) : Calc src (fun x => v (atRoot x)) := by
  let start := pair (consCode (one f.entry seed.pr) (constant 0)) (constant 0)
  let steps := one (period f.bound) (inc height.pr)
  refine ⟨right (two (iteratePR (tick f.entry f.turn)) steps start),?_⟩
  intro x
  rw [Aperture.Code.rightEq,two_run,runIteratePR]
  have s : unary start (src x) = launch f.entry (u (atRoot x)) 0 := by
    simp only [start,clock_code,one_run,seed.run,launch,state,push]
  have bound : unary steps (src x) = budget f.bound (b x+1) := by
    rw [one_run,Aperture.Code.incEq,height.run,period_exact]
  rw [s,bound]
  obtain ⟨i,le,e⟩ := sweep f (atRoot x) (b x+1) (Nat.lt_succ_of_le (ok x)) 0
  generalize budget f.bound (b x+1) = h at le ⊢
  have endAt : walk (unary (tick f.entry f.turn)) (launch f.entry (u (atRoot x)) 0) h =
      state 0 (v (atRoot x)) := by
    induction le with
    | refl => exact e
    | step _ ih => rw [walk,ih,idle]
  rw [endAt,state,decoded]

def Task.change {A : Type} [Pack A] {x y : X → A} (p : Task u r x)
    (eq : ∀ i, x i = y i) : Task u r y :=
  ⟨p.term.change (fun i => congrArg code (eq i))⟩

def Task.via {A : Type} [Pack A] {x : X → A} {s : Y → Nat} (p : Task u r x) (f : Y → X)
    (g : Calc s (fun y => u (f y))) :
    Task s (fun y => r (f y)) (fun y => x (f y)) := ⟨p.term.before f g⟩

def Task.root {A B : Type} [Pack A] [Pack B] {rank : A → Nat} {value : A → B}
    (f : Task code (Below code rank (fun a => code (value a))) value)
    {a : X → A} (seed : Rep u a) (height : Calc u v) (ok : ∀ x, rank (a x) ≤ v x) :
    Rep u (fun x => value (a x)) := ⟨closeBound f.term a seed.out height ok⟩

#print axioms closeBound

end StockSponsor.Static
