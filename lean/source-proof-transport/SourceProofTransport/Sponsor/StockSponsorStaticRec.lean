import SourceProofTransport.Sponsor.StockSponsorStaticMachine
import SourceProofTransport.Indexed.StockIndexedUnifiedPRBadTest
/-!
**Search terms** · bounded recursion for exact source issuers |
PR realization of dependent subcalls | structural height | stack fuel

Only the rank of the *first* input must be computable. The subsequent
decreases are proofs. Neither returned words nor environments must shrink.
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

open StockIndexedUnifiedPRBadTest (times runTimes)

def budget (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+b*(budget b n+1)

def period (b : Nat) : E :=
  .recN .zero (inc (two times (Aperture.Code.constant b) (inc (.proj 0))))

theorem period_exact (b n : Nat) : unary (period b) n = budget b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (inc (two times (Aperture.Code.constant b) (inc (.proj 0))) : PR 2).eval
      (Aperture.Bridge.cons (unary (period b) n) (Aperture.Bridge.cons n Fin.elim0)) = _
    rw [Aperture.Code.runInc,Aperture.Code.runTwo,Aperture.Code.runConstant,
      Aperture.Code.runInc,runTimes]
    change (b * (unary (period b) n+1))+1 = _
    rw [ih,budget,Nat.add_comm 1]

def Below (key rank val : X → Nat) (x : X) (a b : Nat) :=
  ∃ y, rank y < rank x ∧ key y = a ∧ val y = b

theorem sweep (f : Clause u (Below u t v) v) (x : X) (n : Nat) (h : t x < n) (k : Nat) :
    Steps (tick f.entry f.turn) (launch f.entry (u x) k) (state k (v x)) (budget f.bound n) := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    rw [budget]
    refine clause_run (f.ok x) ?_ k
    intro a b p j
    obtain ⟨y,h',rfl,rfl⟩ := p
    exact ih y (by omega) j

def close (f : Clause u (Below u t v) v) (height : Calc u t) : Calc u v := by
  let start := pair (consCode f.entry (constant 0)) (constant 0)
  let steps := one (period f.bound) (inc height.pr)
  refine ⟨right (two (iteratePR (tick f.entry f.turn)) steps start),?_⟩
  intro x
  rw [Aperture.Code.rightEq,two_run,runIteratePR]
  have s : unary start (u x) = launch f.entry (u x) 0 := by
    simp only [start,clock_code,launch,state,push]
  have b : unary steps (u x) = budget f.bound (t x+1) := by
    rw [one_run,Aperture.Code.incEq,height.run,period_exact]
  rw [s,b]
  obtain ⟨i,le,e⟩ := sweep f x (t x+1) (Nat.lt_succ_self _) 0
  generalize budget f.bound (t x+1) = h at le ⊢
  have endAt : walk (unary (tick f.entry f.turn)) (launch f.entry (u x) 0) h =
      state 0 (v x) := by
    induction le with
    | refl => exact e
    | step _ ih => rw [walk,ih,idle]
  rw [endAt,state,decoded]

def child {key val : Y → Nat} (g : X → Y) (f : Calc u (fun x => key (g x)))
    (allowed : ∀ x, r x (key (g x)) (val (g x))) :
    Clause u r (fun x => val (g x)) :=
  f.invoke allowed

#print axioms sweep
#print axioms close

end StockSponsor.Static
