import OriginalSeedRecoder.Transport.PortBind

/-! Quantifier-free induction for the parallel lifting of a possibly nonstandard sequent list. The sole induction matrix is `moveWireTest`. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Checker (liftM move moveNil moveCons clear clearCons wfM clearTest wfTest widthT slotT listTerm readTerm)
open DescentReview

def MoveWire (xs s i c : M) :=
  width (move s xs) = width xs ∧
    (i <ₚ width xs → clear c xs ≠ Z →
      wfM c (slot i xs) ≠ Z ∧ slot i (move s xs) = liftM s Z (slot i xs))

def moveWireTest : Test (M:=M) fun u => MoveWire (F u) (F (G u)) (F (G (G u))) (G (G (G u))) :=
  let x := (Num.arg (M:=M)).fst
  let s := Num.arg.snd.fst
  let i := Num.arg.snd.snd.fst
  let c := Num.arg.snd.snd.snd
  let r := listTerm Q.liftAll x s
  let a := slotT i x
  (Test.eq (widthT r) (widthT x)).and
    ((Test.lt i (widthT x)).imp ((clearTest c x).imp ((wfTest c a).and
      (Test.eq (slotT i r) (readTerm Q.liftF (s.pairCode Num.zero) a)))))

theorem moveWire (xs s i c : M) : MoveWire xs s i c := by
  have t := Checker.byLists
    (fun x u : M => MoveWire x (F u) (F (G u)) (G (G u))) moveWireTest
    (fun _ u => pairN (F u) (pairN (P (F (G u))) (G (G u))))
    (Num.arg.snd.fst.pairCode
      (Num.arg.snd.snd.fst.predecessor.pairCode Num.arg.snd.snd.snd))
    (by intro u;rw [MoveWire,moveNil,widthNil]
        exact ⟨rfl,fun j => False.elim (noSuccZ _ j)⟩)
    (by intro a l u ih;simp only [fstPair,sndPair] at ih
        rw [MoveWire,moveCons,widthCons,widthCons]
        refine ⟨congrArg S ih.1,?_⟩
        intro k b;rw [clearCons] at b
        rcases Checker.peel (F (G u)) with h|⟨j,h⟩
        · rw [h,slotZ,slotZ];exact ⟨b.1,rfl⟩
        · rw [h,predS] at ih;rw [h] at k
          rw [h,slotS,slotS];exact ih.2 (lePred k) b.2)
    xs (pairN s (pairN i c))
  rw [fstPair,sndPair,fstPair,sndPair] at t
  exact t

theorem moveWidth (s xs : M) : width (move s xs) = width xs := (moveWire xs s Z Z).1

theorem Ports.enterCore {f e g xs ns c : M} (v : Ports f e g xs ns) (s : M)
    (w : clear c xs ≠ Z)
    (h : ∀ a i, wfM c a ≠ Z → Var g i (port f e a) →
      Var (ctxB s g) i (port f (View.enter e s) (liftM s Z a))) :
    Ports f (View.enter e s) (ctxB s g) (move s xs) ns := by
  rw [Ports,moveWidth]
  refine ⟨v.1,?_⟩
  intro i k
  obtain ⟨b,t⟩ := (moveWire xs s i c).2 k w
  rw [t]
  exact h _ _ b (v.2 _ k)

#print axioms Ports.enterCore
end Aperture.PRA.Finite.Expr.Plain
