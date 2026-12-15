import Stair28.Literal
import Std.Tactic

namespace Stair28
open TMLib.Generic
open Geometry (LR)

def get (xs : List Ink) (i : Nat) : Ink := (xs[i]?).getD G

@[simp] theorem get_nil (i : Nat) : get [] i = G := rfl
@[simp] theorem get_cons_zero (a : Ink) (xs : List Ink) : get (a :: xs) 0 = a := rfl
@[simp] theorem get_cons_succ (a : Ink) (xs : List Ink) (i : Nat) :
    get (a :: xs) (i+1) = get xs i := rfl

@[simp] theorem get_tail (xs : List Ink) (i : Nat) :
    get xs.tail i = get xs (i+1) := by cases xs <;> rfl

structure Z where
  state : State
  head : Int
  left : List Ink
  /-- This side includes the current cell. An omitted suffix is genuinely blank. -/
  right : List Ink

namespace Z

abbrev read (z : Z) : Ink := get z.right 0

def cells (z : Z) (x : Int) : Ink :=
  if x < z.head then get z.left (z.head - x - 1).toNat else get z.right (x - z.head).toNat

def view (z : Z) : Configuration := ⟨some z.state,z.head,z.cells⟩

@[simp] theorem view_head (z : Z) : z.view.head = z.head := rfl
@[simp] theorem view_state (z : Z) : z.view.state = some z.state := rfl
@[simp] theorem cells_here (z : Z) : z.cells z.head = z.read := by
  simp [cells, Z.read]
@[simp] theorem view_read (z : Z) : z.view.tape z.view.head = z.read :=
  cells_here z

@[simp] theorem view_read' (z : Z) : z.view.tape z.head = z.read := cells_here z

def move (z : Z) (w : Ink) (d : LR) (q : State) : Z :=
  match d with
  | .left => ⟨q,z.head-1,z.left.tail,get z.left 0 :: w :: z.right.tail⟩
  | .right => ⟨q,z.head+1,w :: z.left,z.right.tail⟩

theorem cells_move (z : Z) (w : Ink) (d : LR) (q : State) :
    (z.move w d q).cells = z.view.write w := by
  funext x
  change (z.move w d q).cells x = if x = z.head then w else z.cells x
  cases d
  · change
      (if x < z.head - 1 then get z.left.tail (z.head - 1 - x - 1).toNat
       else get (get z.left 0 :: w :: z.right.tail) (x - (z.head - 1)).toNat) =
      (if x = z.head then w else if x < z.head then get z.left (z.head - x - 1).toNat
                                    else get z.right (x-z.head).toNat)
    by_cases e : x = z.head
    · rw [if_pos e, if_neg (show ¬ x < z.head - 1 by omega)]
      rw [show (x - (z.head - 1)).toNat = 1 by omega]
      rfl
    · by_cases a : x < z.head - 1
      · rw [if_pos a,if_neg e,if_pos (show x < z.head by omega),get_tail]
        congr 1
        omega
      · by_cases b : x = z.head - 1
        · rw [if_neg a, if_neg e, if_pos (show x < z.head by omega)]
          rw [show (x - (z.head - 1)).toNat = 0 by omega,
              show (z.head - x - 1).toNat = 0 by omega]
          rfl
        · rw [if_neg a,if_neg e,if_neg (show ¬ x < z.head by omega)]
          rw [show (x - (z.head - 1)).toNat = (x-z.head-1).toNat + 1 + 1 by omega]
          simp only [get_cons_succ,get_tail]
          congr 1
          omega
  · change
      (if x < z.head + 1 then get (w :: z.left) (z.head + 1 - x - 1).toNat
       else get z.right.tail (x - (z.head + 1)).toNat) =
      (if x = z.head then w else if x < z.head then get z.left (z.head - x - 1).toNat
                                    else get z.right (x-z.head).toNat)
    by_cases e : x = z.head
    · rw [if_pos e, if_pos (show x < z.head + 1 by omega)]
      rw [show (z.head + 1 - x - 1).toNat = 0 by omega]
      rfl
    · by_cases a : x < z.head
      · have b : x < z.head+1 := by omega
        rw [if_pos b,if_neg e,if_pos a]
        rw [show (z.head + 1 - x - 1).toNat = (z.head - x - 1).toNat + 1 by omega]
        rfl
      · have b : ¬ x < z.head+1 := by omega
        rw [if_neg b,if_neg e,if_neg a,get_tail]
        congr 1
        omega

theorem view_move (z : Z) (w : Ink) (d : LR) (q : State) :
    (z.move w d q).view = ⟨some q,Geometry.line.move d z.head,z.view.write w⟩ := by
  have h := cells_move z w d q
  cases d
  · exact congrArg (fun f => Config.mk (some q) (z.head-1) f) h
  · exact congrArg (fun f => Config.mk (some q) (z.head+1) f) h

theorem step_move (z : Z) (w : Ink) (d : LR) (q : State) (m : Bool)
    (h : trans z.state z.read = a w d q m) :
    machine.step z.view = ((z.move w d q).view,.executed m false) := by
  simp [Machine.step, machine, h, a, view_move]

def blank : Z := ⟨FETCH,0,[],[]⟩

theorem blank_view : blank.view = machine.initial := by
  change Config.mk (some FETCH) (0:Int) blank.cells =
    Config.mk (some FETCH) (0:Int) (fun _ => G)
  congr 1
  funext x
  simp [blank,cells]

end Z

/-- A path may first access an implicit right blank only at the exact
blank founder or the real marked exterior. All ordinary phases instead
supply their tested scanner cell explicitly (including an actual G). -/
def Accessible (z : Z) : Prop :=
  z.right ≠ [] ∨ z.state = SHELF ∨ (z.state = FETCH ∧ z.left = [])

/-- A variable-length sequence of genuine moving arms with signed observations. -/
inductive Path : Z → List Bool → Z → Prop
  | done (z : Z) : Path z [] z
  | cons {z z' : Z} {w : Ink} {q : State} {d : LR} {m : Bool} {σ : List Bool}
      (h : trans z.state z.read = a w d q m)
      (access : Accessible z)
      (next : Path (z.move w d q) σ z') : Path z (m :: σ) z'

namespace Path

theorem append {a b c : Z} {π ρ : List Bool} (p : Path a π b) (q : Path b ρ c) :
    Path a (π ++ ρ) c := by
  induction p with
  | done => exact q
  | cons h ok p ih => exact .cons h ok (ih q)

theorem advance {a b : Z} {π : List Bool} (p : Path a π b) :
    machine.advance π.length a.view = b.view := by
  induction p with
  | done => rfl
  | @cons z z' w q d m σ h ok next ih =>
    rw [List.length_cons, Machine.advance, Z.step_move z w d q m h]
    exact ih

theorem observation {a b : Z} {π : List Bool} (p : Path a π b) {k : Nat}
    (h : k < π.length) :
    (machine.step (machine.advance k a.view)).2.beep = π[k] := by
  induction p generalizing k with
  | done => simp at h
  | @cons z z' w q d m σ arm ok next ih =>
    cases k with
    | zero => rw [Machine.advance,Z.step_move z w d q m arm]; rfl
    | succ k =>
      rw [Machine.advance,Z.step_move z w d q m arm]
      exact ih (by simpa using h)

end Path
end Stair28
