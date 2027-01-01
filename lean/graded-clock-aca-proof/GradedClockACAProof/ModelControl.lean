import GradedClockACAProof.ModelValue
import GradedClockACAProof.StateProgress
import GradedClockArithmetic.ClosedOpening.ModelContinuation

/-! The exact physical continuation rules in the arbitrary-model
logical interpretation. These are the local paid transitions, not
an independent interpreter. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelControl
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.ACA0.Context L2Logic.ACA0.ArithmeticHenkin
open ModelValue
open scoped Aperture.PRA.Packed

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M] {n d : Nat} {T : M → M → Prop}

theorem transportStep (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 6 u k)) a = transport x k u := by
  simp (config:={decide:=true}) only [put,Physical.step,Physical.action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem callStep (n d : Nat) (x k f a : M) :
    at2 (boardNextPR n d) (pairN x (put 3 f k)) a = call (lit d) x k f := by
  simp (config:={decide:=true}) only [put,Physical.step,Physical.action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem openingStep (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 4 u k)) a = opening (lit d) x k := by
  simp (config:={decide:=true}) only [put,Physical.step,Physical.action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem observeStep (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 9 u k)) a = observe (lit d) x k := by
  simp (config:={decide:=true}) only [put,Physical.step,Physical.action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem loopStep (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 8 u k)) a = loop (lit d) x k u := by
  simp (config:={decide:=true}) only [put,Physical.step,Physical.action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem secondStep (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 2 u k)) a = second (lit d) x k u := by
  simp (config:={decide:=true}) only [put,Physical.step,Physical.action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem unpackStep (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 5 u k)) a = unpack (lit d) x k := by
  simp (config:={decide:=true}) only [put,Physical.step,Physical.action,dispatch,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem transportT (C : Physical.BoardClosed n d T) (h m direction x k : M)
    (p : T (guardBox h m direction x) k) : T x (put 6 (pairN h (pairN m direction)) k) := by
  apply C
  intro a
  rw [transportStep,transport,fstPair,sndPair,fstPair,sndPair]
  exact paysOut p

theorem blocked (C : Physical.BoardClosed n d T) : pays T (halt : M) :=
  Physical.haltT C

theorem guardCallZero (C : Physical.BoardClosed n d T) (m dir f x k : M) :
    T x (put 3 (guardBox Z m dir f) k) := by
  apply C
  intro a
  rw [callStep]
  simp only [call,guardBox,frameTag,frameArgs,eqvHit _ _ rfl,callGuard,
    fstPair,sndPair,condZ]
  exact blocked C

theorem guardCallSucc (C : Physical.BoardClosed n d T) (h m dir f x k : M)
    (p : T (guardBox h m (flip dir) x) (put 3 f (put 6 (pairN h (pairN m dir)) k))) :
    T x (put 3 (guardBox (S h) m dir f) k) := by
  apply C
  intro a
  rw [callStep]
  simp only [call,guardBox,frameTag,frameArgs,eqvHit _ _ rfl,callGuard,
    fstPair,sndPair,condS,predS]
  exact paysOut p

theorem guardOpenZero (C : Physical.BoardClosed n d T) (m dir f k : M) :
    T (guardBox Z m dir f) (put 4 Z k) := by
  apply C
  intro a
  rw [openingStep]
  simp only [opening,guardBox,frameTag,frameArgs,eqvHit _ _ rfl,
    fstPair,sndPair,condZ]
  exact blocked C

theorem guardOpenSucc (C : Physical.BoardClosed n d T) (h m dir f k : M)
    (p : T f (put 4 Z (put 6 (pairN h (pairN (liftAt Z m) dir)) k))) :
    T (guardBox (S h) m dir f) (put 4 Z k) := by
  apply C
  intro a
  rw [openingStep]
  simp only [opening,guardBox,frameTag,frameArgs,eqvHit _ _ rfl,
    fstPair,sndPair,condS,predS]
  exact paysOut p

theorem observeT (C : Physical.BoardClosed n d T) (x k : M)
    (p : Sees (End T) Z x) : T x (put 9 Z k) := by
  apply C
  intro a
  rw [observeStep]
  unfold observe
  let v := G (protect (lit d) x)
  let f := G (tail v)
  change pays T (cond v halt (cond (head v) (cond (F (tail v))
    (eqv (tag f) (lit 1) (out x (lit 0)) (eqv (tag f) (lit 2) (out x (put 10 (args f) k)) halt))
    halt) halt))
  by_cases ev : v=Z
  · rw [ev,condZ]; exact blocked C
  · rw [condNZ ev]
    by_cases ec : head v=Z
    · rw [ec,condZ]
      by_cases ei : F (tail v)=Z
      · rw [ei,condZ]
        have eq : v=consN Z (pairN Z f) := by
          have e := decodePair (tail v)
          rw [ei] at e
          change pairN Z f = tail v at e
          calc
            v = consN (head v) (tail v) := by
              unfold consN head tail
              rw [decodePair]
              exact (pos ev).symm
            _ = consN Z (pairN Z f) := by rw [ec,←e]
        have same : v = G x := by
          unfold v
          rw [protectEq,guardBox,frame,sndPair,summaryId]
        rw [same] at eq
        rcases p f eq with e|⟨g,e,h⟩
        · have e1 : tag f = lit 1 := by
            have z : (lit (Graded.Code.box .endMark) : M) = frame 1 Z := by
              change lit (Graded.Code.box .endMark) = pairN (pairN (lit 1) (lit 0)) (lit 0)
              rw [←litPair,←litPair,Graded.Code.box,Graded.Code.frame]
            rw [e,z,frameTag]
          rw [eqvHit _ _ e1]
          exact paysOut (Physical.doneT C x)
        · change f = frame 2 g at e
          rw [e,frameTag,frameArgs,eqvLit]
          simp (config:={decide:=true}) only [ite_false]
          rw [eqvHit _ _ rfl]
          exact paysOut (h x k)
      · rw [condNZ ei]; exact blocked C
    · rw [condNZ ec]; exact blocked C

theorem loopZero (C : Physical.BoardClosed n d T) (x f k : M) (p : T x k) :
    T x (put 8 (pairN Z f) k) := by
  apply C
  intro a
  rw [loopStep,ArrowFloor.Arithmetic.loop,fstPair,condZ]
  exact paysOut p

theorem loopSucc (C : Physical.BoardClosed n d T) (x f k i : M)
    (p : T x (put 3 (protect (lit d) f) (put 8 (pairN i f) k))) :
    T x (put 8 (pairN (S i) f) k) := by
  apply C
  intro a
  rw [loopStep,ArrowFloor.Arithmetic.loop,fstPair,sndPair,condS,predS]
  exact paysOut p

variable {Θ : L2.Form → Prop} (Dg : SetDiagram Θ)
local notation "Db" => Dg.toLogicalDiagram

/-- The actual cone interpretation is closed under every actual
numerical successor, including nonstandard Ask answers. -/
theorem closedCone (n d H : Nat) :
    letI := numberOps Db
    Physical.BoardClosed n d (ModelLogical.Rel (predicateAssignment Db) (ConeForm.T (boardNextPR n d) H)) := by
  letI := numberOps Db
  letI := numberModel Db
  have I : FullInduction (predicateAssignment Db) := fullInduction Db (ZValue Db).symm (fun t=>(succValue Db t).symm)
  intro x k h
  apply (StateProgress.TExact I _ _ _ _).mpr
  apply StateProgress.stateClosed I (StateProgress.guardedInDiagram Db _ _)
  intro a y s e
  exact (StateProgress.TExact I _ _ _ _).mp (h a y s e)

#print axioms observeT
#print axioms closedCone
end Aperture.Graded.Port.Numerical.ModelControl
