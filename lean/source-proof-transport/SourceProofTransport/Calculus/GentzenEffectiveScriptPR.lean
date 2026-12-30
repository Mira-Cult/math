import SourceProofTransport.Calculus.GentzenEffectiveSourceScript

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Effective
open Aperture.Bridge Aperture.Code
open Aperture.Descent (Stream)
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)

def sum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m+1 => sum m f + f m

/-- Number of selected E semantic constructors, not a holomorphic
upper bound over an arbitrary reply stream. Code and answer stream
remain separate inputs. -/
def Script.bill (g : Stream) : {n : Nat} → Script n → (Fin n → Nat) → Nat
  | _, .ret, _ => 1
  | _, .zero p, v => 2+p.bill g (knownPush v 0)
  | _, .succ i p, v => 2+p.bill g (knownPush v (v i+1))
  | _, .read i p, v => 3+p.bill g (knownPush v (g (v i)))
  | _, .seq p q, v => 1+p.bill g v+q.bill g v
  | _, .iter i p, v => 4+sum (v i) (fun j => 5+p.bill g (knownPush v j))
  | _, .readIter i p, v => 7+sum (g (v i)) (fun j => 5+p.bill g (knownPush v j))

def atHead {n : Nat} (expr : PR (n+1)) (x : PR n) : PR n :=
  .comp expr (Fin.cases x (fun i => .proj i))

theorem atHead_exact {n} (p : PR (n+1)) (q : PR n) (v : Fin n → Nat) :
    (atHead p q).eval v = p.eval (knownPush v (q.eval v)) := by
  unfold atHead knownPush
  rw [PR.eval]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

def sumRec {n : Nat} (expr : PR (n+1)) : PR (n+1) :=
  .recN .zero (add (.proj 0) (.comp expr (fun i => .proj i.succ)))

theorem sumRec_exact {n} (p : PR (n+1)) (v : Fin n → Nat) (m : Nat) :
    (sumRec p).eval (knownPush v m) = sum m (fun i => p.eval (knownPush v i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (add (PR.proj (0 : Fin (n+2))) (.comp p (fun i => .proj i.succ))).eval
      (cons ((sumRec p).eval (knownPush v m)) (cons m v)) = _
    rw [runAdd,PR.eval,PR.eval,ih,sum]
    rfl

/-- Given a PR presentation of the addressed reply function, produce
an actual PR expression for the exact selected bill of this one
finite typed script. It is relative to the supplied oracle code but
requires no prescribed finite bound on delivered numerals. -/
def Script.billPR (oracle : PR 1) : {n : Nat} → Script n → PR n
  | _, .ret => Burst.numPR 1
  | _, .zero p => add (Burst.numPR 2) (atHead (p.billPR oracle) .zero)
  | _, .succ i p => add (Burst.numPR 2) (atHead (p.billPR oracle) (inc (.proj i)))
  | _, .read i p => add (Burst.numPR 3) (atHead (p.billPR oracle) (one oracle (.proj i)))
  | _, .seq p q => add (add (Burst.numPR 1) (p.billPR oracle)) (q.billPR oracle)
  | _, .iter i p =>
    add (Burst.numPR 4) (atHead (sumRec (add (Burst.numPR 5) (p.billPR oracle))) (.proj i))
  | _, .readIter i p =>
    add (Burst.numPR 7) (atHead (sumRec (add (Burst.numPR 5) (p.billPR oracle))) (one oracle (.proj i)))

theorem Script.billPR_exact {n} (p : Script n) (oracle : PR 1) (v : Fin n → Nat) :
    (p.billPR oracle).eval v = p.bill (unary oracle) v := by
  induction p with
  | ret => rfl
  | zero p ih =>
    simp only [Script.billPR,Script.bill,runAdd,Burst.runNumPR,atHead_exact]
    exact congrArg (2+·) (ih _)
  | succ i p ih =>
    simp only [Script.billPR,Script.bill,runAdd,Burst.runNumPR,atHead_exact,runInc,PR.eval,ih]
  | read i p ih =>
    simp only [Script.billPR,Script.bill,runAdd,Burst.runNumPR,atHead_exact,runOne,PR.eval,ih]
  | seq p q ih jh =>
    simp only [Script.billPR,Script.bill,runAdd,Burst.runNumPR,ih,jh]
  | iter i p ih =>
    simp only [Script.billPR,Script.bill,runAdd,Burst.runNumPR,atHead_exact,
      sumRec_exact,PR.eval,ih]
  | readIter i p ih =>
    simp only [Script.billPR,Script.bill,runAdd,Burst.runNumPR,atHead_exact,
      sumRec_exact,runOne,PR.eval,ih]

theorem iterateLength {P : Data → Type} {z h : Data} (start : P z)
    (st : ∀ i, Online (.invoke h (.num i)) (fun x => Invω P P x))
    (g : Stream) (bill : Nat → Nat)
    (enter : ∀ i, ((st i).plan.trace g).length = 2)
    (applyTo : ∀ i x (px : P x),
      ((((st i).plan.result g).2 x px).plan.trace g).length = 1+bill i)
    (n : Nat) :
    ((Online.iterate start st n).plan.trace g).length = 1+sum n (fun i => 5+bill i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Online.iterate,Online.combine,Plan.trace,Plan.trace_bind,List.length_cons,List.length_append]
    have go := applyTo n ((Online.iterate start st n).plan.result g).1
      ((Online.iterate start st n).plan.result g).2
    rw [ih,enter,go,sum]
    omega

theorem Script.bill_matches_plan {n} (p : Script n) {Γ} (f : Frame n Γ) (ρ : Env)
    (z : Data) (ν : Fin n → Nat) (ok : Ready f ρ z ν) (g : Stream) :
    ((p.quote f ρ z ν ok).plan.trace g).length = p.bill g ν := by
  induction p generalizing Γ ρ z with
  | ret => rfl
  | zero p ih =>
    simp only [Script.quote,Online.value,Clocked.value,Clocked.forgetDepth,Online.bindE,Online.combine,
      Plan.result,Plan.trace,Plan.trace_bind,List.length_cons,List.length_append,List.length_nil]
    change 0+1+((p.quote f.numHead (extend (.num 0) ρ) z (knownPush ν 0)
      (ok.withNumber (.num 0) 0 rfl)).plan.trace g).length+1 = _
    rw [ih,Script.bill]
    omega
  | succ i p ih =>
    simp only [Script.quote,Online.value,Clocked.value,Clocked.forgetDepth,Online.bindE,Online.combine,
      Plan.result,Plan.trace,Plan.trace_bind,List.length_cons,List.length_append,List.length_nil]
    change 0+1+((p.quote f.numHead (extend (.num (ν i+1)) ρ) z (knownPush ν (ν i+1))
      (ok.withNumber (.num (ν i+1)) (ν i+1) rfl)).plan.trace g).length+1 = _
    rw [ih,Script.bill]
    omega
  | read i p ih =>
    simp only [Script.quote,Burst.readCall,Online.read,Clocked.read,Clocked.forgetDepth,
      Online.bindE,Online.combine,Plan.result,Plan.trace,Plan.trace_bind,List.length_cons,
      List.length_append,List.length_nil]
    rw [ih,Script.bill]
    omega
  | seq p q ih jh =>
    simp only [Script.quote,Online.bindE,Online.combine,Plan.trace,Plan.trace_bind,
      List.length_cons,List.length_append]
    rw [ih,jh,Script.bill]
    omega
  | iter i p ih =>
    simp only [Script.quote,Online.value,Clocked.value,Clocked.forgetDepth,Online.bindE,
      Online.combine,Online.parent,Online.reindex,Plan.trace,Plan.trace_bind,
      List.length_cons,List.length_append,List.length_nil]
    rw [iterateLength (bill:=fun t => p.bill g (knownPush ν t)),Script.bill]
    · omega
    · intro j
      rfl
    · intro j x h
      change _+1 = _
      rw [ih]
      omega
  | readIter i p ih =>
    simp only [Script.quote,Online.value,Clocked.value,Clocked.forgetDepth,Online.bindE,
      Online.combine,Online.parent,Online.reindex,Burst.readCall,Online.read,Clocked.read,
      Plan.trace,Plan.trace_bind,Plan.result,List.length_cons,List.length_append,List.length_nil]
    rw [iterateLength (bill:=fun t => p.bill g (knownPush ν t)),Script.bill]
    · omega
    · intro j
      rfl
    · intro j x h
      change _+1 = _
      rw [ih]
      omega

theorem Script.checked_pr_bill {n} (p : Script n) {Γ} (f : Frame n Γ) (ρ : Env)
    (z : Data) (ν : Fin n → Nat) (ok : Ready f ρ z ν) (oracle : PR 1) :
    ((p.quote f ρ z ν ok).plan.trace (unary oracle)).length = (p.billPR oracle).eval ν := by
  rw [Script.bill_matches_plan,Script.billPR_exact]

#print axioms Script.checked_pr_bill
#print axioms Script.billPR_exact
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Effective
