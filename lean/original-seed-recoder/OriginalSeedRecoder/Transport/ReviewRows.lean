import OriginalSeedRecoder.Transport.ReviewSub

/-! Structural operations on the two formula lists preserve formation.
    In particular, exchange is implemented by reinserting the first formula
    at a counted position in the remaining list. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

def clearTest {a b : M → M} (c : Num a) (x : Num b) :
    Test fun u => clear (a u) (b u) ≠ Z := Test.ne (listTerm Q.allWf x c) Num.zero

theorem clearEmpty (c : M) : clear c Z ≠ Z := by rw [clearNil];exact Equations.nz _
theorem clearTake {c x : M} (k : x ≠ Z) (h : clear c x ≠ Z) :
    wfM c (head x) ≠ Z ∧ clear c (tail x) ≠ Z :=
  (clearCons ..).mp (by rw [cons_decode k];exact h)

theorem clearHead {c x : M} (k : x ≠ Z) (h : clear c x ≠ Z) : wfM c (head x) ≠ Z :=
  (clearTake k h).1
theorem clearTail {c x : M} (k : x ≠ Z) (h : clear c x ≠ Z) : clear c (tail x) ≠ Z :=
  (clearTake k h).2

def ClearInsert (l i c x : M) := wfM c x ≠ Z → clear c l ≠ Z → clear c (insertM i x l) ≠ Z
def insertTest : Test (M:=M) fun v =>
    ClearInsert (F v) (F (G v)) (F (G (G v))) (G (G (G v))) :=
  let l := (Num.arg (M:=M)).fst
  let i := (Num.arg (M:=M)).snd.fst
  let c := (Num.arg (M:=M)).snd.snd.fst
  let x := (Num.arg (M:=M)).snd.snd.snd
  (wfTest c x).imp ((clearTest c l).imp (clearTest c (updateT x.succ i l)))

theorem clearInsert (l i c x : M) : ClearInsert l i c x := by
  have sp (l c x : M) (a : wfM c x ≠ Z) (b : clear c l ≠ Z) :
      clear c (insertM Z x l) ≠ Z := by
    rw [insertM,updateZ,base,condS,predS,clearCons];exact ⟨a,b⟩
  have q := byLists (fun l u : M => ClearInsert l (F u) (F (G u)) (G (G u)))
    insertTest (fun _ u => pairN (P (F u)) (G u))
    (Num.arg.snd.fst.predecessor.pairCode Num.arg.snd.snd)
    (by intro u a b
        rcases peel (F u) with h|⟨n,h⟩
        · rw [h];exact sp _ _ _ a b
        · rw [h,insertM,updateNil];exact b)
    (by intro y l u ih a b;rw [fstPair,sndPair] at ih
        rcases peel (F u) with h|⟨n,h⟩
        · rw [h];exact sp _ _ _ a b
        · rw [h,insertM,updateS,clearCons];rw [clearCons] at b;rw [h,predS] at ih
          exact ⟨b.1,ih a b.2⟩)
    l (pairN i (pairN c x))
  rw [fstPair,sndPair,fstPair,sndPair] at q
  exact q

theorem clearExchange {c x : M} (i : M) (k : x ≠ Z) (h : clear c x ≠ Z) :
    clear c (insertM i (head x) (tail x)) ≠ Z :=
  clearInsert _ _ _ _ (clearHead k h) (clearTail k h)

theorem clearMove (s : M) {c x : M} (hc : ContextOK c) (h : clear c x ≠ Z) :
    clear (pushM c s) (move s x) ≠ Z := by
  let a := (Num.arg (M:=M)).fst
  let k := (Num.arg (M:=M)).snd.fst
  let j := (Num.arg (M:=M)).snd.snd
  have q := byLists
    (fun l u : M => ContextOK (F u) → clear (F u) l ≠ Z →
      clear (pushM (F u) (G u)) (move (G u) l) ≠ Z)
    ((contextTest k).imp ((clearTest k a).imp
      (clearTest (pushTerm k j) (listTerm Q.liftAll a j))))
    (fun _ u => u) Num.arg.snd
    (by intro u _ _;rw [moveNil];exact clearEmpty _)
    (by intro x l u ih ok b;rw [moveCons,clearCons];rw [clearCons] at b
        exact ⟨liftWf _ _ ok b.1,ih ok b.2⟩)
    x (pairN c s)
  rw [fstPair,sndPair] at q
  exact q hc h

#print axioms clearExchange
#print axioms clearMove
end Aperture.PRA.Finite.Checker
