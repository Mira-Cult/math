import OperationalCommon.WOEmbedding.StockSponsorLiveWOEmbedding


/-!
**Search terms** · delayed terminal work | one action per withdrawal | static stack
depth, dynamic finite counters. The next instruction is behind a thunk.
Paid is a proof about emitted transitions, never an input to tick.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

inductive Event where
  | basic | tuple | apply | beginRows | row | seal | deny | close
  | expand | output | install
  deriving DecidableEq, Repr

inductive Job (A : Type) where
  | done (a : A)
  | due (w : Word) (e : Event) (f : Unit → Job A)

namespace Job
variable {A B : Type} {s : Job A} {z : A} {k : A → Job B} {y : B}
  {e : Event} {f : Unit → Job A}

def ticket : Job A → Word
  | .done _ => [0]
  | .due w _ _ => 1::w

def tick : Job A → Option (Event × Job A)
  | .done _ => none
  | .due _ e f => some (e,f ())

inductive Paid (h : Nat) : Job A → A → Prop
  | done (x : A) : Paid h (.done x) x
  | due {w : Word} {e : Event} {f : Unit → Job A} {x : A}
    (room : w.length ≤ h) (spend : before (ticket (f ())) (1::w))
    (rest : Paid h (f ()) x) : Paid h (.due w e f) x

theorem Paid.more (a : Paid h s z) (b : h ≤ n) : Paid n s z := by
  induction a with
  | done => exact .done _
  | due r p _ ih => exact .due (Nat.le_trans r b) p ih

theorem Paid.size (a : Paid h s z) : (ticket s).length ≤ h+1 := by
  cases a with
  | done => simp [ticket]
  | due l => exact Nat.succ_le_succ l

def price (g h : Nat) (s : Job A) := mark g (h+1) (ticket s)

theorem Paid.legal (a : Paid h s z) (g : Nat) : Graph.Legal (price g h s) :=
  Reserve.legal _ a.size

theorem Paid.step (a : Paid h s z) {t : Job A} (l : tick s = some (e,t)) (g : Nat) :
    Paid h t z ∧ Graph.Legal (price g h t) ∧
      test Graded.Wide.literal (price g h t) (price g h s) = 1 := by
  have r := a.size
  cases a with
  | done => contradiction
  | due _ b u =>
    cases l
    exact ⟨u,u.legal _,(comparison g u.size r).mpr b⟩

def emit (e : Event) (f : Unit → A) : Job A := .due [] e fun _ => .done (f ())

theorem paidEmit (h : Nat) (e : Event) (f : Unit → A) :
    Paid h (emit e f) (f ()) :=
  .due (Nat.zero_le _) rfl (.done _)

#print axioms Paid.step

end Job

end Reserve

end StockSponsor.Live.WOEditor
