import PaidScripts
set_option autoImplicit false
namespace PaidScripts.Tests
open StockSponsor
open StockSponsor.Live
open StockSponsor.Live.Gentzen
open Aperture
open Aperture.Bridge (test)
open Aperture.Descent (Stream)

/-- General mark views of a real physical port. Keep the graph state
abstract in the proof of strictness, then specialize to the concrete gate. -/
def portMark {g d : Nat} {h : Aperture.KB.Word} (p : Graph.Port g d h) : Mark g :=
  ⟨d,h,Graph.live p.hit⟩
def nextMark {g d : Nat} {h : Aperture.KB.Word} (p : Graph.Port g d h) (n : Nat) : Mark g :=
  ⟨d,h ++ [n],Graph.live (p.advance n)⟩

theorem portStep {g d : Nat} {h : Aperture.KB.Word} (p : Graph.Port g d h) (n : Nat) :
    (nextMark p n).Lower (portMark p) :=
  Graph.Numeric.yes.mpr (p.smaller n)

/-- The actual historical gate, not a fabricated mark. -/
def port := StockSponsor.Graph.gate 0 0
def atPort : Mark 0 := portMark port
def childPort (n : Nat) : Mark 0 := nextMark port n

theorem answerCode (n : Nat) :
    test Graph.Numeric.answer atPort.code n = (childPort n).code :=
  Graph.Numeric.answer_exact 0 1 Graph.gateWord n

theorem childOrder (n m : Nat) :
    (childPort n).Lower (childPort m) ↔ n < m :=
  Graph.Numeric.yes.trans (port.increasing n m)

/-- A fixed two-constructor Script core using that genuine graph port.
This does not claim it is the historical proof-editor controller. -/
def query : Script 0 Nat Nat atPort :=
  .ask 7 id childPort (portStep port) (fun n => .stop n)

def replies : Stream := fun j => if j = 7 then 3 else 0

theorem returned : query.result replies = 3 := rfl

theorem actualReplyHistory :
    query.history replies = [⟨atPort,3,some (7,3),childPort 3⟩] := rfl

theorem actualReplyPaid :
    Script.Paid replies atPort [⟨atPort,3,some (7,3),childPort 3⟩] (childPort 3) :=
  Script.paid replies query

/-- The independent actual wallet queue, encoded as the two numerical
coins in a legal graph mark. A paid queue transition really lowers the
literal graph comparator via Mark.spend. -/
def q0 : Queue := [.cap .zero]
def q1 : Queue := [.zero]
theorem backing0 : Backed q0 := by
  intro b h
  simp [q0] at h
  subst b
  exact Funded.cap Funded.zero

theorem firstMove : Moves 1 q0 q1 := Moves.one rfl
theorem backing1 : Backed q1 := backing0.moves firstMove

def p0 : Dial := ⟨q0,0⟩
def p1 : Dial := ⟨q1,0⟩
theorem debit : Falls p1 p0 := ⟨1,firstMove,by intro h; contradiction⟩

def beforeMark : Mark 0 := Mark.dial 0 0 p0 backing0
def afterMark : Mark 0 := Mark.dial 0 0 p1 backing1
theorem paidFall : afterMark.Lower beforeMark := Mark.spend 0 0 backing0 backing1 debit

theorem literalPaidFall :
    test Graded.Wide.literal afterMark.code beforeMark.code = 1 := paidFall

def tick : Script 0 Nat Nat beforeMark :=
  .tick 11 paidFall (fun _ => .stop 11)

theorem actualTickHistory :
    tick.history replies = [⟨beforeMark,11,none,afterMark⟩] := rfl

theorem actualTickPaid :
    Script.Paid replies beforeMark [⟨beforeMark,11,none,afterMark⟩] afterMark :=
  Script.paid replies tick

#print axioms portStep
#print axioms answerCode
#print axioms childOrder
#print axioms actualReplyHistory
#print axioms actualReplyPaid
#print axioms literalPaidFall
#print axioms actualTickPaid
end PaidScripts.Tests
