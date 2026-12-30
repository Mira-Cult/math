import OriginalSeedRecoder.Arithmetic.PRAHistory
import ArithmeticCoding.Primitive
import PRALogic.Model
import PRALogic.Protocol
import PrimitiveDescent.Internal.PRDescentUniform

/-!
The literal static-union comparator and the grade-register comparator from
PRDescentUniform. All steps below hold in arbitrary PRA models. No inclusion,
well-order or extensional semantics of histories enters the calculation.
-/
namespace Aperture.PRA
open Bridge Code Graded.PrimitiveDescent.Encoded
open Graded
variable {M : Type} [Ops M] [Model M]

omit [Model M] [Ops M] in
@[pra_eval] theorem arg0 {k : Nat} (x : M) (xs : Fin k → M) : push x xs 0 = x := rfl
omit [Model M] [Ops M] in
@[pra_eval] theorem arg1 {k : Nat} (x y : M) (xs : Fin k → M) :
    push x (push y xs) 1 = y := rfl
omit [Model M] [Ops M] in
@[pra_eval] theorem arg2 {k : Nat} (x y z : M) (xs : Fin k → M) :
    push x (push y (push z xs)) 2 = z := rfl

def seat (g d w : M) := pairN g (consN d w)
def cursor (seed n : M) := run next n (at1 init seed)

theorem reverseAt (seed n : M) : at2 reverseDigits n seed = G (G (cursor seed n)) := by
  unfold at2 reverseDigits cursor
  simp only [pra_eval]

theorem nilAt (seed : M) : at2 reverseDigits Z seed = Z := by
  rw [reverseAt,cursor,runZ]
  unfold at1 init
  simp only [pra_eval,lit]

theorem snocOne (z : M) :
    G (G (at1 next z)) = consN (head (G (G (at1 next z)))) (G (G z)) := by
  unfold at1 next consCode right consN head
  simp only [pra_eval]

theorem privateTrace (seed : M) : History.Trace reverseDigits seed where
  start := nilAt seed
  snoc i := by
    unfold History.event
    simp only [reverseAt,cursor,runS]
    exact snocOne (cursor seed i)

theorem bareAt (seed n : M) : at2 bareDigits n seed = History.word reverseDigits seed n := by
  unfold at2 bareDigits
  rw [twoE,Equations.proj,reverseMany]; rfl

theorem fixedAt (seed n : M) :
    at2 fixed n seed = pairN (F seed) (History.word reverseDigits seed n) := by
  unfold at2 fixed
  rw [pairE,oneE,Equations.proj,← bareAt]
  rfl

theorem allAt (seed n : M) :
    at2 allGrades n seed = seat (F (G seed)) (F seed) (History.word reverseDigits seed n) := by
  unfold at2 allGrades
  rw [pairE,oneE,oneE,Equations.proj,incE]
  exact congrArg (fun t => pairN (F (G seed)) (S t)) (fixedAt seed n)

theorem composed (e : PR 2) (b : PR 1) (n x : M) :
    at2 (compose e b) n x = at2 e n (at1 b x) := by
  unfold at2 compose
  rw [twoE,oneE,Equations.proj,Equations.proj]
  rfl

theorem checkSeat (g d w : M) :
    at1 Wide.literalValid (seat g d w) =
      at1 liveTest (run (advance Wide.Dynamic.kernel) w
        (pairN w (S (pairN (pairN g d) (lit Graded.Code.initial))))) := by
  unfold at1 Wide.literalValid Wide.Dynamic.legal Wide.Dynamic.accept seat left right
  simp only [pra_eval,consN,head,tail]; rfl

theorem cmpSeat (g d v w : M) :
    at3 cmp g (pairN d v) (pairN d w) =
      at2 Wide.literal (seat g d v) (seat g d w) := by
  unfold at3 cmp ltIf eqIf
  simp only [pra_eval,subSelf,addZ]
  rfl

theorem compareGood {g d v w : M}
    (a : at1 Wide.literalValid (seat g d v) = O)
    (b : at1 Wide.literalValid (seat g d w) = O)
    (e : at2 compareWords (consN g (consN d v)) (consN g (consN d w)) = O) :
    at2 Wide.literal (seat g d v) (seat g d w) = O := by
  unfold at2 Wide.literal
  simp only [pra_eval,a,b,O]
  exact e

#print axioms privateTrace
#print axioms compareGood
end Aperture.PRA
