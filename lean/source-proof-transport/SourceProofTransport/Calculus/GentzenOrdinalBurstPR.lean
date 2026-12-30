import SourceProofTransport.Calculus.GentzenOrdinalBurstExact

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Burst
open Aperture.Gentzen.FiniteSponsor
open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.Descent (Stream)

/-- Canonical compact syntactic cursor for the already recognized
typed program. It stores no old proof material and does not infer
issuance/authorization from a token's numeric value. -/
structure Cursor where
  lead : Nat
  remaining : Nat
  address : Nat
  quiet : Nat
  deriving DecidableEq

def start : Cursor := ⟨1,0,0,30⟩

def warm (n : Nat) := if n = 0 then 0 else 8

/-- Token zero means the next constructor must be quiet; token n+1
means an actual selected reply n at current address. -/
def Cursor.step (c : Cursor) (token : Nat) : Option Cursor :=
  if c.quiet ≠ 0 then
    if token = 0 then some {c with quiet := c.quiet-1} else none
  else if token = 0 then none
  else if c.lead ≠ 0 then
    let n := token-1
    some ⟨0,n,1,n+2+warm n⟩
  else if c.remaining = 0 then none
  else
    let left := c.remaining-1
    some ⟨0,left,c.address+1,4+6*(token-1)+warm left⟩

def Cursor.grade (c : Cursor) : Counts 3 := .snoc (twoLevel c.remaining c.quiet) c.lead

theorem Cursor.paid {c next : Cursor} {token : Nat} (e : c.step token = some next) :
    Replacement next.grade c.grade := by
  unfold Cursor.step at e
  split at e
  · rename_i q
    split at e
    · cases e
      apply Replacement.keep
      apply Replacement.keep
      apply Replacement.mark
      change c.quiet-1 < c.quiet
      omega
    · contradiction
  · split at e
    · contradiction
    · split at e
      · rename_i l
        cases e
        apply Replacement.mark
        change 0 < c.lead
        omega
      · rename_i l
        split at e
        · contradiction
        · rename_i r
          cases e
          have same : c.lead = 0 := by
            by_cases yes : c.lead = 0
            · exact yes
            · exact False.elim (l yes)
          change Replacement (.snoc (twoLevel (c.remaining-1)
            (4+6*(token-1)+warm (c.remaining-1))) 0) (.snoc (twoLevel c.remaining c.quiet) c.lead)
          rw [same]
          exact .keep (.mark (by omega))

def Cursor.code (c : Cursor) : Nat :=
  encode c.lead (encode c.remaining (encode c.address c.quiet))

def receipt (c : Option Cursor) : Nat :=
  match c with
  | none => 0
  | some c => c.code+1

def numPR {arity : Nat} : Nat → PR arity
  | 0 => .zero
  | n+1 => inc (numPR n)

theorem runNumPR {arity : Nat} (n : Nat) (xs : Fin arity → Nat) :
    (numPR n).eval xs = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numPR,runInc,ih]

def stepPR : PR 2 :=
  let c := (.proj 0 : PR 2)
  let tok := (.proj 1 : PR 2)
  let t := one first c
  let rem := one first (one second c)
  let a := one first (one second (one second c))
  let q := one second (one second (one second c))
  let prev := sub tok (numPR 1)
  let left := sub rem (numPR 1)
  let warmPR := fun n => eqIf n .zero .zero (numPR 8)
  let mk := fun t' r' a' q' => inc (pair t' (pair r' (pair a' q')))
  eqIf q .zero
    (eqIf tok .zero .zero
      (eqIf t .zero
        (eqIf rem .zero .zero
          (mk .zero left (inc a)
            (add (add (numPR 4) (add (add prev prev) (add (add prev prev) (add prev prev)))) (warmPR left))))
        (mk .zero prev (numPR 1) (add (add prev (numPR 2)) (warmPR prev)))))
    (eqIf tok .zero (mk t rem a (sub q (numPR 1))) .zero)

private theorem firstArg (a b : Nat) :
    (PR.proj (0 : Fin 2)).eval (cons a (cons b Fin.elim0)) = a := rfl

private theorem secondArg (a b : Nat) :
    (PR.proj (1 : Fin 2)).eval (cons a (cons b Fin.elim0)) = b := rfl

private theorem runZero {arity : Nat} (xs : Fin arity → Nat) :
    (PR.zero : PR arity).eval xs = 0 := rfl

private theorem six (x : Nat) : x+x+((x+x)+(x+x)) = 6*x := by omega

theorem stepPR_exact (c : Cursor) (token : Nat) :
    test stepPR c.code token = receipt (c.step token) := by
  unfold test stepPR Cursor.step
  simp only [runEq,runInc,runPair,runSub,runAdd,runNumPR,runOne,runFirst,runSecond,
    firstArg,secondArg,Cursor.code,decoded,runZero]
  by_cases q : c.quiet = 0 <;> by_cases u : token = 0 <;>
    by_cases t : c.lead = 0 <;> by_cases r : c.remaining = 0 <;>
    simp [q,u,t,r,receipt,Cursor.code,warm,six]

theorem stepPR_pays {c next : Cursor} {token : Nat} (e : c.step token = some next) :
    test stepPR c.code token = next.code+1 ∧
    test (coefficientPR 3) (packCounts next.grade) (packCounts c.grade) = 1 :=
  ⟨(stepPR_exact c token).trans (congrArg receipt e),replacementPR (c.paid e)⟩

/-- The compiler's finite E shape comparison. The result is ordinary
Bool and makes no decidability assumption about function-valued Plans. -/
def sameSyntax : Aperture.Pure.Oracle.E → Aperture.Pure.Oracle.E → Bool
  | .ret i,.ret j | .succ i,.succ j => i == j
  | .zero,.zero => true
  | .call i j,.call k l => i == k && j == l
  | .lam p,.lam q => sameSyntax p q
  | .bind p r,.bind q s => sameSyntax p q && sameSyntax r s
  | .recN i j k,.recN l m n => i == l && j == m && k == n
  | _,_ => false

theorem sameSyntax_exact (a b : Aperture.Pure.Oracle.E) : sameSyntax a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [sameSyntax]
  exact ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨x,y,z⟩,fun ⟨x,y,z⟩ => ⟨⟨x,y⟩,z⟩⟩

def syntaxGate (candidate : Aperture.Pure.Oracle.E) : Option (PR 2) :=
  if sameSyntax candidate StableBurst.program then some stepPR else none

theorem accepts_actual_code : syntaxGate StableBurst.program = some stepPR := by
  simp [syntaxGate,sameSyntax_exact]

theorem rejects_other_code {m : Aperture.Pure.Oracle.E} (diff : m ≠ StableBurst.program) :
    syntaxGate m = none := by simp [syntaxGate,sameSyntax_exact,diff]

/-- The PR cursor accepts material only along the actual addressed
semantic tape. Endpoint evidence needs the real E tape theorem,
not just the fact that the arithmetic cursor reached zero. -/
inductive FitsTape (g : Stream) : Cursor → List Mark → Prop where
  | done {a} : FitsTape g ⟨0,0,a,0⟩ []
  | tick {c next m} : c.step 0 = some next → FitsTape g next m →
    FitsTape g c (.tick::m)
  | read {c next m} : c.step (g c.address+1) = some next → FitsTape g next m →
    FitsTape g c (.read c.address (g c.address)::m)

theorem prependQuiet {g c list} (f : FitsTape g c list) (n : Nat) :
    FitsTape g {c with quiet := c.quiet+n} (quietMarks n ++ list) := by
  induction n with
  | zero =>
    cases c with
    | mk t r a q => exact f
  | succ n ih =>
    change FitsTape g {c with quiet := c.quiet+(n+1)} (.tick::(quietMarks n++list))
    apply FitsTape.tick (next := {c with quiet := c.quiet+n}) _ ih
    rfl

def blockAt (g : Stream) (a : Nat) : List Mark :=
  quietMarks 8 ++ [.read a (g a)] ++ quietMarks (4+6*g a)

def remainingTape (g : Stream) (a : Nat) : Nat → List Mark
  | 0 => []
  | n+1 => blockAt g a ++ remainingTape g (a+1) n

theorem remainingPlusOne (g : Stream) (a n : Nat) :
    remainingTape g a (n+1) = remainingTape g a n ++ blockAt g (a+n) := by
  induction n generalizing a with
  | zero => simp [remainingTape]
  | succ n ih =>
    change blockAt g a ++ remainingTape g (a+1) (n+1) =
      (blockAt g a ++ remainingTape g (a+1) n) ++ blockAt g (a+(n+1))
    rw [ih (a+1), List.append_assoc, show a+1+n = a+(n+1) by omega]

theorem remainingRoot (g : Stream) (n : Nat) : remainingTape g 1 n = blocks g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [remainingPlusOne,ih,blocks]
    simp only [blockAt,requiredBlock,Nat.add_comm 1 n]

theorem matchesRemaining (g : Stream) (a n : Nat) :
    FitsTape g ⟨0,n,a,warm n⟩ (remainingTape g a n) := by
  induction n generalizing a with
  | zero => exact .done
  | succ n ih =>
    have suffix := prependQuiet (ih (a+1)) (4+6*g a)
    have turn : FitsTape g ⟨0,n+1,a,0⟩
        (.read a (g a)::(quietMarks (4+6*g a) ++ remainingTape g (a+1) n)) := by
      exact FitsTape.read (by
        simp [Cursor.step, Nat.add_comm (warm n) (4+6*g a)]) suffix
    simpa [remainingTape,blockAt,warm,List.append_assoc] using prependQuiet turn 8

theorem runsOriginalTape (g : Stream) : FitsTape g start (StableBurst.actualProgram.plan.trace g) := by
  rw [fullStableTape,← remainingRoot]
  have suffix := prependQuiet (matchesRemaining g 1 (g 0)) (g 0+2)
  have lead : FitsTape g ⟨1,0,0,0⟩
      (.read 0 (g 0)::(quietMarks (g 0+2) ++ remainingTape g 1 (g 0))) := by
    exact FitsTape.read (by simp [Cursor.step,Nat.add_comm (warm (g 0)) (g 0+2)]) suffix
  simpa [start,List.append_assoc] using prependQuiet lead 30

inductive PRRun (g : Stream) : Cursor → List Mark → Prop where
  | done {a} : PRRun g ⟨0,0,a,0⟩ []
  | tick {c next m} : test stepPR c.code 0 = next.code+1 →
    test (coefficientPR 3) (packCounts next.grade) (packCounts c.grade) = 1 →
    PRRun g next m → PRRun g c (.tick::m)
  | read {c next m} : test stepPR c.code (g c.address+1) = next.code+1 →
    test (coefficientPR 3) (packCounts next.grade) (packCounts c.grade) = 1 →
    PRRun g next m → PRRun g c (.read c.address (g c.address)::m)

theorem FitsTape.bills {g c tape} (steps : FitsTape g c tape) : PRRun g c tape := by
  induction steps with
  | done => exact .done
  | tick e _ ih => exact .tick (stepPR_pays e).1 (stepPR_pays e).2 ih
  | read e _ ih => exact .read (stepPR_pays e).1 (stepPR_pays e).2 ih

theorem prOriginalTape (g : Stream) : PRRun g start (StableBurst.actualProgram.plan.trace g) :=
  (runsOriginalTape g).bills

theorem originalSeed : start.grade = .snoc (twoLevel 0 30) 1 := rfl

#print axioms prOriginalTape
#print axioms runsOriginalTape
#print axioms Cursor.paid
#print axioms stepPR_exact
#print axioms accepts_actual_code
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Burst
