import PrimitiveDescent.Internal.PRDescentKit
import PrimitiveDescent.Internal.PRDescentLists
import PrimitiveDescent.Internal.PRDescentCost
import PrimitiveDescent.Internal.PRDescentSchemas

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)

def row (g : Nat) (xs : List Fm) := pack (xs.map (desc g))
def snap (g m : Nat) (q : Seq) := encode m (encode (row g q.ant) (row g q.suc))
def stat (m xs ys : E) := pair m (pair xs ys)
def ls (x : E) := left (right x)
def rs (x : E) := right (right x)
def singleton (a : E) := consCode a (constant 0)
def moveHead (k v : E) := update (inc (hd v)) k (tl v)

theorem moveSpec {k v : E} {s i : Nat} {a : Fm} {l r : List Fm}
    (h : unary k s = i) (x : unary v s = row g (a::l)) (m : insertAt? i a l = some r) :
    unary (moveHead k v) s = row g r := by
  change unary v s = pack (desc g a :: l.map (desc g)) at x
  have u : unary (inc (hd v)) s = desc g a+1 := by rw [Aperture.Code.incEq,headSpec x]
  rw [moveHead,updateSpec u h (tailSpec x),List.tail_cons,insertAux (desc g) i m]
  rfl

def scanAt (d x y : E) (t : Nat) : E :=
  let m := left x
  let mm := maximum m (left y)
  let l := ls x
  let r := rs x
  let l2 := ls y
  let r2 := rs y
  let a := describe d
  let lx := hd l
  let rx := hd r
  let sn := left d
  let b := describe (left (right d))
  let under := maximum (qDepth sn (left b)) m
  let un := fun v w => maximum (maximum (left v) (left w)) m
  let bi := fun v w => maximum (maximum (left v) (left w)) mm
  match t with
  | 1 => stat (left a) (singleton a) (singleton a)
  | 2 => stat (constant 0) (singleton botD) (constant 0)
  | 3 => stat m (consCode a l) r
  | 4 => stat m l (consCode a r)
  | 5 => stat m (tl l) r
  | 6 => stat m l (tl r)
  | 7 => stat m (moveHead d l) r
  | 8 => stat m l (moveHead d r)
  | 9 => stat (maximum (left a) mm) l (tl r)
  | 10 => stat m (consCode (negD rx) l) (tl r)
  | 11 => stat (maximum (left lx) m) (tl l) (consCode (negD lx) r)
  | 12 => stat (bi rx (hd l2)) (consCode (impD rx (hd l2)) l) (tl r)
  | 13 => stat (un lx rx) (tl l) (consCode (impD lx rx) (tl r))
  | 14 => stat (un lx a) (consCode (andD lx a) (tl l)) r
  | 15 => stat (un lx a) (consCode (andD a lx) (tl l)) r
  | 16 => stat (bi rx (hd r2)) l (consCode (andD rx (hd r2)) (tl r))
  | 17 => stat (bi lx (hd l2)) (consCode (orD lx (hd l2)) (tl l)) r
  | 18 => stat (un rx a) l (consCode (orD rx a) (tl r))
  | 19 => stat (un rx a) l (consCode (orD a rx) (tl r))
  | 20 => stat under (consCode (allD sn b) (tl l)) r
  | 21 => stat under l (consCode (allD sn b) (tl r))
  | 22 => stat under l (consCode (exD sn b) (tl r))
  | 23 => stat under (consCode (exD sn b) (tl l)) r
  | 24 => stat (maximum (eqDepth sn) (left (describe (right d))))
      (constant 0) (singleton (compD sn (right d)))
  | 25 => stat (eqDepth (inc d)) (constant 0) (singleton (extD d))
  | 26 => stat (left a) (constant 0) (singleton (indD d))
  | 27 => stat (eqDepth sn) (constant 0) (singleton (eqD sn))
  | 28 =>
    let u := describe (right (right (right d)))
    stat (maximum (eqDepth sn) (left u))
      (consCode (eqD sn) (singleton u)) (singleton u)
  | _ => stat (constant 0) (constant 0) (singleton (arithmeticD d))

def scanner : Kit where
  first := fun _ => constant 0
  second := fun _ => constant 0
  finish := scanAt (left (right (left (left arg)))) (left (right arg)) (right (right arg))

theorem finishScan {d x y v : Nat} {a p q t : Nat}
    (h : ∀ (D X Y : E) (n : Nat), unary D n = d → unary X n = x → unary Y n = y →
      unary (scanAt D X Y t) n = v) :
    unary (scanner.finish t) (joined (task t d p q a) x y) = v := by
  apply h <;> simp only [joined,task,node,clock_code]

#print axioms moveSpec

end Aperture.Graded.PrimitiveDescent.Walk