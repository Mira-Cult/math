import SourceProofTransport.Calculus.GentzenTypedEGenFork
import SourceProofTransport.Calculus.GentzenFiniteSponsorPR

namespace Aperture.Tier.GentzenTypedECompositional.Ancestry
open Aperture.Gentzen.FiniteSponsor
open Aperture.Pure.Oracle (Data)
open Scoped.Fork (Demand held budget A1 A2 k1 k2)

structure Task (S : Nat → Type) (origin : Nat) where
  phase : Nat
  body : S origin

inductive Stack (S : Nat → Type) : Nat → Type where
  | empty : Stack S 0
  | push {h} : Stack S h → List (Task S h) → Stack S (h+1)

def empty (S : Nat → Type) : (h : Nat) → Stack S h
  | 0 => .empty
  | h+1 => .push (empty S h) []

def merge {S : Nat → Type} : {h : Nat} → Stack S h → Stack S h → Stack S h
  | 0,.empty,.empty => .empty
  | _+1,.push a l,.push b r => .push (merge a b) (l++r)

def phases {S h} : List (Task S h) → Nat
  | [] => 0
  | x::xs => (x.phase+1) + phases xs

def clock {S} : {h : Nat} → Stack S h → Counts h
  | 0,.empty => .zero
  | _+1,.push xs high => .snoc (clock xs) (phases high)

theorem phases_append {S h} (a b : List (Task S h)) :
    phases (a++b) = phases a + phases b := by
  induction a with
  | nil => simp [phases]
  | cons x xs ih => simp [phases,ih,Nat.add_assoc]

theorem clock_merge {S h} (a b : Stack S h) :
    clock (merge a b) = add (clock a) (clock b) := by
  induction a with
  | empty => cases b; rfl
  | push a xs ih =>
    cases b with
    | push b ys => simp [merge,clock,add,ih,phases_append]

def pending {S h} (o : Option (Task S h)) : List (Task S h) :=
  match o with
  | none => []
  | some x => [x]

/-- The source relation is independent of the coefficient comparison.
It authorizes exact logical child proof data. In a step only the chosen
current ancestor is debited; unrelated peers pass unchanged. -/
inductive Move {S : Nat → Type}
    (Source : ∀ h, Task S h → Option (Task S h) → Stack S h → Prop) :
    {h : Nat} → Stack S h → Stack S h → Prop where
  | deeper {h} {a b : Stack S h} {xs : List (Task S h)} : Move Source a b →
      Move Source (.push a xs) (.push b xs)
  | funded {h} {under children : Stack S h} {pre post : List (Task S h)}
      {selected : Task S h} {kept : Option (Task S h)} :
      Source h selected kept children →
      phases (pending kept) < selected.phase+1 →
      Move Source (.push (merge under children) (pre ++ pending kept ++ post))
        (.push under (pre ++ selected :: post))

theorem strict_replacement {S h} {source : ∀ j, Task S j → Option (Task S j) → Stack S j → Prop}
    {a b : Stack S h} (m : Move source a b) :
    Replacement (clock a) (clock b) := by
  induction m with
  | deeper _ ih => exact .keep ih
  | funded actual paid =>
    apply Replacement.mark
    simp only [phases_append,phases]
    omega

theorem ancestry_wf {S h} (source : ∀ j, Task S j → Option (Task S j) → Stack S j → Prop) :
    WellFounded (fun a b : Stack S h => Move source a b) :=
  Subrelation.wf (fun {_ _} d => replacementDrops (strict_replacement d))
    (InvImage.wf clock (coefficientWF h))

theorem checked_comparator {S h}
    {source : ∀ j, Task S j → Option (Task S j) → Stack S j → Prop}
    {a b : Stack S h} (m : Move source a b) :
    Aperture.Bridge.test (coefficientPR h) (packCounts (clock a)) (packCounts (clock b)) = 1 :=
  replacementPR (strict_replacement m)

/-- The ancestry index is provided by an actual source-generated
Demand, not by measuring a possibly much bigger specialized type. -/
structure Goal (n : Nat) where
  cap : Env
  answerType : Ty
  value : Data
  original : Demand cap n answerType value

def child {n ρ a x} (d : Demand ρ n a x) : Task Goal n :=
  ⟨1,⟨ρ,a,x,d⟩⟩

def parked {n} (g : Goal n) : Task Goal n := ⟨0,g⟩

/-- This proof expansion allocates *ordered* proof obligations, not
concurrently activated effects. The second slot's adapter contains the
first slot's actual result (checked by the left demand's Bill). The
parent remains a cheaper assembly debt. -/
inductive OpenProof : (h : Nat) → Task Goal h → Option (Task Goal h) → Stack Goal h → Prop where
  | fork {ρ n a x}
      {l : Native.Ask.Check 0 [a,Scoped.Growth.U] (.ret 1) (.arr (A1 a) (A1 a))}
      {r : Native.Ask.Check 0 [A1 a,A1 a,.arr (A1 a) (A1 a),a,Scoped.Growth.U]
        (.ret 4) (.arr (A2 a) (A2 a))}
      (d1 : Demand ρ n (A1 a) (k1 ρ n x)) (d2 : Demand ρ n (A2 a) (k2 ρ n x)) :
      OpenProof (n+1) (child (.fork l r d1 d2))
        (some (parked ⟨ρ,a,x,.fork l r d1 d2⟩))
        (.push (empty Goal n) [child d1,child d2])
  | close {ρ n a x}
      {l : Native.Ask.Check 0 [a,Scoped.Growth.U] (.ret 1) (.arr (A1 a) (A1 a))}
      {r : Native.Ask.Check 0 [A1 a,A1 a,.arr (A1 a) (A1 a),a,Scoped.Growth.U]
        (.ret 4) (.arr (A2 a) (A2 a))}
      {d1 : Demand ρ n (A1 a) (k1 ρ n x)} {d2 : Demand ρ n (A2 a) (k2 ρ n x)}
      (leftReady : Bill (.invoke (held n ρ) (k1 ρ n x)) (.leaf (k1 ρ n x)) (budget n))
      (rightReady : Bill (.invoke (held n ρ) (k2 ρ n x)) (.leaf (k2 ρ n x)) (budget n)) :
      OpenProof (n+1) (parked ⟨ρ,a,x,.fork l r d1 d2⟩) none (empty Goal (n+1))
  | leaf {ρ a x} :
      OpenProof 0 (child (Demand.done (ρ:=ρ) a x)) none (empty Goal 0)

theorem two_real_children {ρ n a x}
    {l : Native.Ask.Check 0 [a,Scoped.Growth.U] (.ret 1) (.arr (A1 a) (A1 a))}
    {r : Native.Ask.Check 0 [A1 a,A1 a,.arr (A1 a) (A1 a),a,Scoped.Growth.U]
      (.ret 4) (.arr (A2 a) (A2 a))}
    (d1 : Demand ρ n (A1 a) (k1 ρ n x)) (d2 : Demand ρ n (A2 a) (k2 ρ n x)) :
    let root := (⟨ρ,a,x,.fork l r d1 d2⟩ : Goal (n+1))
    let ambient := empty Goal (n+1)
    Move OpenProof (.push (merge ambient (.push (empty Goal n) [child d1,child d2])) [parked root])
      (.push ambient [child root.original]) ∧
    Bill (.invoke (held n ρ) (k1 ρ n x)) (.leaf (k1 ρ n x)) (budget n) ∧
    Bill (.invoke (held n ρ) (k2 ρ n x)) (.leaf (k2 ρ n x)) (budget n) := by
  intro root ambient
  refine ⟨?_,d1.bills,d2.bills⟩
  exact Move.funded (Source:=OpenProof) (pre:=[]) (post:=[]) (OpenProof.fork d1 d2) (by change 1 < 2; decide)

theorem parked_after_actual_readback {ρ n a x}
    {l : Native.Ask.Check 0 [a,Scoped.Growth.U] (.ret 1) (.arr (A1 a) (A1 a))}
    {r : Native.Ask.Check 0 [A1 a,A1 a,.arr (A1 a) (A1 a),a,Scoped.Growth.U]
      (.ret 4) (.arr (A2 a) (A2 a))}
    {d1 : Demand ρ n (A1 a) (k1 ρ n x)} {d2 : Demand ρ n (A2 a) (k2 ρ n x)}
    (lRet : Bill (.invoke (held n ρ) (k1 ρ n x)) (.leaf (k1 ρ n x)) (budget n))
    (rRet : Bill (.invoke (held n ρ) (k2 ρ n x)) (.leaf (k2 ρ n x)) (budget n)) :
    let g : Goal (n+1) := ⟨ρ,a,x,.fork l r d1 d2⟩
    Move OpenProof (.push (merge (empty Goal (n+1)) (empty Goal (n+1))) [])
      (.push (empty Goal (n+1)) [parked g]) ∧
    Bill (.invoke (held (n+1) ρ) x) (.leaf x) (budget (n+1)) := by
  intro g
  refine ⟨?_,Scoped.Fork.assemble lRet rRet⟩
  exact Move.funded (Source:=OpenProof) (pre:=[]) (post:=[])
    (OpenProof.close (d1:=d1) (d2:=d2) lRet rRet) (by change 0 < 1; decide)

theorem GenSpec_fork_normalizes (h : Nat) :
    WellFounded (fun a b : Stack Goal h => Move OpenProof a b) := ancestry_wf OpenProof

#print axioms strict_replacement
#print axioms two_real_children
#print axioms GenSpec_fork_normalizes

end Aperture.Tier.GentzenTypedECompositional.Ancestry
