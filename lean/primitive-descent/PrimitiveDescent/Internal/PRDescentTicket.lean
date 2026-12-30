import PrimitiveDescent.Internal.PRDescentCard

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

def reg (d n : Nat) (p : Prog g) := encode d (encode n (prog (g:=g) p))

/-- Register (reserve,age,program). Every constructor but the binary
    feed returns at once on receiving the sole program-child value. -/
def printProg : Machine where
  enter :=
    let d := left arg
    let n := left (right arg)
    let a := right (right (right (right arg)))
    let t := left a
    let v := right a
    let cut := fun p => pair d (pair (one pred n) p)
    chooseZero t (out (pair n a))
      (eqIf t (constant 2)
        (ask (cut (left v)) (pair (constant 1) (pair n (cut (right v)))))
        (eqIf t (constant 3)
          (ask (cut (left v)) (pair (constant 3) (pair n (writeWire d (right v)))))
          (ask (cut v) (pair (constant 0) (pair n t)))))
  back :=
    let t := left (left arg)
    let n := left (right (left arg))
    let p := right (right (left arg))
    let v := right arg
    chooseZero t (out (pair n (pair p v)))
      (eqIf t (constant 1)
        (ask p (pair (constant 2) (pair n v)))
        (eqIf t (constant 2)
          (out (pair n (pair (constant 2) (pair p v))))
          (out (pair n (pair (constant 3) (pair v p))))))

theorem progWalk (p : Prog g) (d n : Nat) :
    Eval printProg (reg d n p) (Encoded.ticket d n p) (fuel (prog p)) := by
  induction p generalizing n with
  | var i =>
    apply leaf
    simp only [reg,printProg,clock_code,decoded,prog,Encoded.ticket,ite_true]
  | bind p ih =>
    refine single (k:=encode 0 (encode n 1)) ?_ (ih (n-1)) ?_ ?_
    · simp (config := {decide:=true}) only [reg,printProg,clock_code,decoded,prog,ite_false]
    · simp only [printProg,clock_code,decoded,Encoded.ticket,ite_true]
    · rw [prog];simp only [fuel,spare];omega
  | replay p ih =>
    refine single (k:=encode 0 (encode n 4)) ?_ (ih (n-1)) ?_ ?_
    · simp (config := {decide:=true}) only [reg,printProg,clock_code,decoded,prog,ite_false]
    · simp only [printProg,clock_code,decoded,Encoded.ticket,ite_true]
    · rw [prog];simp only [fuel,spare];omega
  | «seal» p w ih =>
    refine single (k:=encode 3 (encode n (Encoded.card d w))) ?_ (ih (n-1)) ?_ ?_
    · simp (config := {decide:=true}) only [reg,printProg,clock_code,decoded,prog,ite_false,ite_true]
      congr 3
      apply writeWireSpec <;> simp only [clock_code,decoded]
    · simp (config := {decide:=true}) only [printProg,clock_code,decoded,Encoded.ticket,ite_false]
    · rw [prog];simp only [fuel,spare];omega
  | feed p q i j =>
    refine both (k:=encode 1 (encode n (reg d (n-1) q))) (l:=encode 2 (encode n (Encoded.ticket d (n-1) p)))
      ?_ (i (n-1)) ?_ (j (n-1)) ?_ ?_
    · simp (config := {decide:=true}) only [reg,printProg,clock_code,decoded,prog,ite_false,ite_true]
    · simp (config := {decide:=true}) only [printProg,clock_code,decoded,ite_false,ite_true]
    · simp (config := {decide:=true}) only [printProg,clock_code,decoded,Encoded.ticket,ite_false,ite_true]
    · rw [prog];simp only [fuel,spare];omega

def writeProg (d n p : E) := run printProg (four p) (pair d (pair n p))

theorem writeProgSpec {d n p : E} {s i j : Nat} {u : Prog g}
    (h : unary d s = i) (k : unary n s = j) (r : unary p s = prog u) :
    unary (writeProg d n p) s = Encoded.ticket i j u :=
  runSpec (progWalk u i j) (by simp only [clock_code,r]) (by simp only [reg,clock_code,h,k,r])

#print axioms writeProgSpec

end Aperture.Graded.PrimitiveDescent.Walk