import Stair28.Flight

namespace Stair28.TwoProtectorReturn

open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false

abbrev Q := Fin 6
abbrev I := Fin 6

def arm (w : I) (d : LR) (q : Q) (mark : Bool := false) : Option (Arm 6 6 LR) :=
  some ⟨w,d,some q,mark⟩

/-- Literal two-protector target, not the single-protector ancestor. -/
def trans6 (q : Q) (r : I) : Option (Arm 6 6 LR) :=
  match q.val,r.val with
  | 0,0 => arm 5 .right 1
  | 0,1 => arm 5 .left 3
  | 0,4 => arm 4 .left 4
  | 1,0 => arm 4 .left 1 true
  | 1,1 => arm 2 .right 2
  | 1,4 => arm 5 .right 1
  | 1,5 => arm 4 .left 3
  | 2,1 => arm 3 .right 2
  | 2,2 => arm 4 .right 2
  | 2,3 => arm 1 .right 2
  | 2,4 => arm 4 .right 5
  | 2,5 => arm 1 .right 2
  | 3,0 => arm 4 .right 5
  | 3,1 => arm 3 .left 3
  | 3,2 => arm 2 .right 2
  | 3,3 => arm 1 .right 5
  | 3,4 => arm 2 .left 3
  | 3,5 => arm 1 .right 5
  | 4,0 => arm 0 .right 5
  | 4,1 => arm 3 .left 4
  | 4,2 => arm 4 .right 5
  | 4,3 => arm 3 .left 4
  | 4,4 => arm 2 .left 4
  | 4,5 => arm 4 .right 5
  | 5,1 => arm 1 .right 5
  | 5,2 => arm 4 .right 5
  | 5,3 => arm 1 .right 5
  | 5,4 => arm 4 .left 0
  | 5,5 => arm 1 .left 0
  | _,_ => none

def target : Machine 6 6 Int LR := ⟨Geometry.line,trans6,0,0,0⟩

/-- The target zipper reuses the existing signed tape geometry once.
In a target zipper old names O/E/B denote their actual target inks. -/
def shade (x : Ink) : I :=
  match x.val with
  | 5 => 2
  | 6 => 5
  | _ => Fin.ofNat 6 x.val

def view (q : Q) (z : Z) : Config 6 6 Int :=
  ⟨some q,z.head,fun x => shade (z.cells x)⟩

private theorem step6 (q q' : Q) (z : Z) (w : Ink) (d : LR) (m : Bool)
    (h : trans6 q (shade z.read) = arm (shade w) d q' m) :
    target.step (view q z) = (view q' (z.move w d z.state),.executed m false) := by
  have tape : (view q z).write (shade w) = fun x => shade ((z.move w d z.state).cells x) := by
    funext x
    rw [Z.cells_move]
    by_cases hx : x = z.head <;> simp [Config.write,view,Z.view,hx]
  cases d <;> simp [target,Machine.step,view,Z.cells_here,h,arm,Z.move,Geometry.line] at *
  · exact tape
  · exact tape

/-- Both actual rightward return loops read only the paid two colors.
Old X/U and new O/E restore to the same stable X/P. -/
def paint6 (x : Ink) : Ink := if x = P then E else O

def oldQ (high : Bool) : State := if high then HIGH else RESTORE
def newQ (high : Bool) : Q := if high then 2 else 5

private theorem target_r (high : Bool) (x : Ink) (hx : x = X ∨ x = P) :
    trans6 (newQ high) (shade (paint6 x)) = arm (shade x) .right (newQ high) := by
  cases high <;> rcases hx with rfl | rfl <;> rfl

private def scanZ (h : Int) (l r : List Ink) : Z := ⟨RESTORE,h,l,r⟩

private theorem scan_target (high : Bool) (data l tail : List Ink) (h : Int) (ok : Data data) :
    (target.advance data.length (view (newQ high) (scanZ h l (data.map paint6 ++ tail))) =
      view (newQ high) (scanZ (h+data.length) (data.reverse++l) tail)) ∧
    ∀ i, i < data.length →
      (target.step (target.advance i (view (newQ high) (scanZ h l (data.map paint6 ++ tail))))).2 =
        .executed false false := by
  induction data generalizing h l with
  | nil => simp [Machine.advance]
  | cons x xs ih =>
    have he := target_r high x (ok x (by simp))
    have hs := step6 (newQ high) (newQ high)
      (scanZ h l (paint6 x :: (xs.map paint6 ++ tail))) x .right false he
    have next := ih (x::l) (h+1) (fun a ha => ok a (by simp [ha]))
    have hh : h+1+(xs.length : Int) = h+((x::xs).length : Int) := by simp; omega
    constructor
    · simp only [List.length_cons,Machine.advance,List.map_cons,List.cons_append,hs]
      simpa [scanZ,Z.move,List.reverse_cons,List.append_assoc,hh] using next.1
    · intro i hi
      cases i with
      | zero =>
        simp only [Machine.advance,List.map_cons,List.cons_append,hs]
      | succ i =>
        simp only [Machine.advance,List.map_cons,List.cons_append,hs]
        exact next.2 i (by simpa using hi)

/-- Certified paired return *before* the final authentic borrower.
No supplied `Data` proof authorizes an unpainted target X in HIGH/STRIP. -/
theorem return_corridor (high : Bool) (data l oldTail newTail : List Ink)
    (h : Int) (ok : Data data) :
    Path ⟨oldQ high,h,l,(data.map Paint).reverse++oldTail⟩ (off data.length)
      ⟨oldQ high,h+data.length,data++l,oldTail⟩ ∧
    target.advance data.length
      (view (newQ high) (scanZ h l ((data.map paint6).reverse++newTail))) =
      view (newQ high) (scanZ (h+data.length) (data++l) newTail) ∧
    ∀ i, i < data.length →
      (target.step (target.advance i
        (view (newQ high) (scanZ h l ((data.map paint6).reverse++newTail))))).2 =
        .executed false false := by
  have o : oldQ high = RESTORE ∨ oldQ high = HIGH := by cases high <;> decide
  refine ⟨restore_corridor _ o h data l oldTail ok,?_⟩
  have rr : Data data.reverse := by simpa [Data] using ok
  simpa [List.map_reverse] using scan_target high data.reverse l newTail h rr

/-- Final port uses the authentic lender (borrowed X = old G, new B)
or the true ordinary P separator. P is not a legal HIGH terminator. -/
inductive End where
  | lowHeight | lowSeparator | highHeight

def oldEnd : End → State × Ink × Ink × LR × State
  | .lowHeight => (RESTORE,G,X,.left,FETCH)
  | .lowSeparator => (RESTORE,P,P,.left,FETCH)
  | .highHeight => (HIGH,G,X,.right,STRIP)

def newEnd : End → Q × Ink × Ink × LR × Q
  | .lowHeight => (5,B,X,.left,0)
  | .lowSeparator => (5,P,P,.left,0)
  | .highHeight => (2,B,X,.right,2)

theorem end_old (e : End) :
    trans (oldEnd e).1 (oldEnd e).2.1 =
      a (oldEnd e).2.2.1 (oldEnd e).2.2.2.1 (oldEnd e).2.2.2.2 := by cases e <;> rfl

theorem end_new (e : End) :
    trans6 (newEnd e).1 (shade (newEnd e).2.1) =
      arm (shade (newEnd e).2.2.1) (newEnd e).2.2.2.1 (newEnd e).2.2.2.2 := by cases e <;> rfl


def End.high : End → Bool
  | .highHeight => true
  | _ => false

/-- One real terminal move of the return: the old/new owner, write,
direction, and concluding mark-free tick are both checked on paid arms. -/
theorem repay (e : End) (h : Int) (l oldTail newTail : List Ink) :
    machine.step (⟨(oldEnd e).1,h,l,(oldEnd e).2.1::oldTail⟩ : Z).view =
      ((⟨(oldEnd e).1,h,l,(oldEnd e).2.1::oldTail⟩ : Z).move
        (oldEnd e).2.2.1 (oldEnd e).2.2.2.1 (oldEnd e).2.2.2.2 |>.view,
        .executed false false) ∧
    target.step (view (newEnd e).1 (scanZ h l ((newEnd e).2.1::newTail))) =
      (view (newEnd e).2.2.2.2
        ((scanZ h l ((newEnd e).2.1::newTail)).move
          (newEnd e).2.2.1 (newEnd e).2.2.2.1 RESTORE),
        .executed false false) := by
  constructor
  · exact Z.step_move _ _ _ _ _ (end_old e)
  · exact step6 _ _ _ _ _ _ (end_new e)

theorem old_port (e : End) : (oldEnd e).1 = oldQ e.high := by cases e <;> rfl
theorem new_port (e : End) : (newEnd e).1 = newQ e.high := by cases e <;> rfl

/-- Both ends reach the auth-specific repayment in exactly n ticks,
then make one real silent terminal step. Freshly restored colors
are independent of whether the caller loaned a height or separator. -/
theorem return_and_repay (e : End) (data l oldTail newTail : List Ink)
    (h : Int) (ok : Data data) :
    let oldStart : Z := ⟨(oldEnd e).1,h,l,(data.map Paint).reverse++(oldEnd e).2.1::oldTail⟩
    let newStart := view (newEnd e).1 (scanZ h l ((data.map paint6).reverse++(newEnd e).2.1::newTail))
    (machine.step (machine.advance data.length oldStart.view)).2 = .executed false false ∧
    (target.step (target.advance data.length newStart)).2 = .executed false false := by
  have ⟨old,new,_⟩ := return_corridor e.high data l
    ((oldEnd e).2.1::oldTail) ((newEnd e).2.1::newTail) h ok
  rw [← old_port e] at old
  rw [← new_port e] at new
  have aout := old.advance
  simp only [off,List.length_replicate] at aout
  have ⟨ra,rb⟩ := repay e (h+data.length) (data++l) oldTail newTail
  simp only
  constructor
  · rw [aout,ra]
  · rw [new,rb]

/-- This true physical row is the exact obstruction to admitting an
unpainted X before repayment on the HIGH (now STRIP) return. -/
theorem high_unpainted_mismatch :
    trans HIGH X = a X .right HIGH ∧
    trans6 (2 : Q) (shade X) = arm (shade O) .right (2 : Q) ∧ shade X ≠ shade O :=
  ⟨rfl,rfl,by decide⟩

end Stair28.TwoProtectorReturn
