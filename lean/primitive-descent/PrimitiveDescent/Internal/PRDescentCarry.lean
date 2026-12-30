import PrimitiveDescent.Internal.PRDescentDelay
import PrimitiveDescent.Internal.PRDescentTrans
import PrimitiveDescent.Internal.PRDescentNumber
import PrimitiveDescent.Internal.PRDescentJourney

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)

/-- In a set-transport request, S is the predecessor of the set sort;
    U is code at the incoming variable-use depth, *not* a syntax closure.
    E and R are levels of the two signed equality variables. -/
def frame (G S I N F R L U : Nat) :=
  encode G (encode S (encode I (encode N (encode F (encode R (encode L U))))))

def frameP (G S I N F R L U : E) :=
  pair G (pair S (pair I (pair N (pair F (pair R (pair L U))))))

def fg (a : E) := left a
def fs (a : E) := left (right a)
def fi (a : E) := left (right (right a))
def fn (a : E) := left (right (right (right a)))
def fe (a : E) := left (right (right (right (right a))))
def fr (a : E) := left (right (right (right (right (right a)))))
def fl (a : E) := left (right (right (right (right (right (right a))))))
def fu (a : E) := right (right (right (right (right (right (right a))))))

def newL (t l : E) := chooseZero t (inc l) l
def newN (t l n : E) := chooseZero t (consCode l n) n
def plus2 (l : E) := inc (inc l)
def plus3 (l : E) := inc (plus2 l)

def inputU (t l h : E) :=
  chooseZero t (feed (tick h l) (tick h (inc l))) (replay (tick h l))

def outU (t : E) :=
  chooseZero t (feed (idx 2) (idx 1)) (replay (idx 1))

def atomC (a : Nat) (d p : E) :=
  let S := fs p
  let U := fu p
  let L := fl p
  let t := left d
  let x := left (right d)
  let y := right (right d)
  let sel := chosen (inc S) (fi p)
  match a with
  | 0 => U
  | 1 =>
     let v := chooseZero (sel x) U (transP S (tick L (fr p)) U)
     chooseZero (sel y) v (transP S v (tick (inc L) (fe p)))
  | _ =>
     let eq := applyP (fg p) (fn p) (inc L) x (tick (inc L) (fe p)) (atWire (fg p) t)
     let c := feed (bind (bind (bind
       (feed (replay (idx 1)) (transP S (tick (plus2 L) (fe p)) (idx 1)))))) U
     chooseZero (sel y) (chooseZero (sel x) U c) (feed (dirP t true eq) U)

def firstC (tag : Nat) (d p : E) :=
  let S := fs p
  let I := fi p
  let N := fn p
  let L := fl p
  let delta := delay (inc S) I
  let down := frameP (fg p) S I N (fe p) (fr p)
  let rev := frameP (fg p) S I N (fr p) (fe p)
  match tag with
  | 3 => rev (inc L) (tick (add (inc L) (delta d)) L)
  | 4 =>
    let k := add (inc L) (delta (right d))
    rev k (tick (add k (delta (left d))) L)
  | 5 => down (plus3 L) (tick (add (plus3 L) (delta (left d))) (inc L))
  | 6 => down (plus3 L) (tick (add (plus3 L) (delta (left d))) (plus2 L))
  | _ =>
    let t := left d
    let J := incAt (inc S) t I
    let n := newN t (inc L) N
    let l := newL t (inc L)
    let k := delay (inc S) J (right d)
    let q := frameP (fg p) S J n (fe p) (fr p)
    if tag = 7 then q l (inputU t L (add l k)) else q (inc l) (tick (add (inc l) k) l)

def secondC (tag : Nat) (d p x : E) :=
  let S := fs p
  let L := fl p
  let down := frameP (fg p) S (fi p) (fn p) (fe p) (fr p)
  let k := delay (inc S) (fi p) (right d)
  if tag = 4 then down (inc L) (feed (fu p) x)
  else down (plus3 L) (tick (add (plus3 L) k) (plus2 L))

def finishC (tag : Nat) (d p x y : E) :=
  match tag with
  | 3 => bind (feed (fu p) x)
  | 4 => bind y
  | 5 => bind (feed (fu p) (bind (bind (feed (feed (idx 2) x) y))))
  | 6 => bind (bind (feed (feed (fu p) (bind (feed (idx 2) x))) (bind (feed (idx 1) y))))
  | 7 => feed (bind (bind x)) (fu p)
  | _ => bind (feed (fu p) (bind (bind (feed (outU (left d)) x))))

def transport : Journey := ⟨atomC,firstC,secondC,finishC⟩

def bank (g : Nat) (s : SortTy) (a : Fm) (i : Nat) (ns : List Nat)
    (e r l : Nat) (u : Source.E g) :=
  frame g s.level i (pack ns) e r l (prog (u (l + Source.sink (.set s) i a)))

def dest (g : Nat) (s : SortTy) (a : Fm) (i : Nat) (ns : List Nat)
    (e r l : Nat) (u : Source.E g) :=
  prog (Source.congrSet (.set s) a i (liftNs g ns) (Source.slot e) (Source.slot r) u l)

def Transport (g : Nat) (s : SortTy) (a : Fm) (i : Nat) (ns : List Nat)
    (e r l : Nat) (u : Source.E g) :=
  Eval transport.walk (encode (form a) (bank g s a i ns e r l u))
    (dest g s a i ns e r l u) (fuel (form a))

theorem takeBank {s : SortTy} {a : Fm} {i e r l : Nat} {ns : List Nat} {u : Source.E g}
    {X : E} {z : Nat} (h : unary X z = bank g s a i ns e r l u) :
    unary (fg X) z = g ∧ unary (fs X) z = s.level ∧
    unary (fi X) z = i ∧ unary (fn X) z = pack ns ∧
    unary (fe X) z = e ∧ unary (fr X) z = r ∧ unary (fl X) z = l ∧
    unary (fu X) z = prog (u (l + Source.sink (.set s) i a)) := by
  simp only [fg,fs,fi,fn,fe,fr,fl,fu,clock_code,h,bank,frame,and_self]

theorem incr {x : E} {z v : Nat} (a : unary x z = v) :
    unary (inc x) z = v+1 := by rw [Aperture.Code.incEq,a]
theorem elevate {x : E} {z : Nat} {s : SortTy} (a : unary x z = s.level) :
    unary (inc x) z = (SortTy.set s).level := incr a

#print axioms takeBank

end Aperture.Graded.PrimitiveDescent.Walk