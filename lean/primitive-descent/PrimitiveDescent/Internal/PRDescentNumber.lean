import PrimitiveDescent.Internal.PRDescentNumeral

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)
open Aperture.Code (constEq)

def numberMachine : Machine where
  enter :=
    let t := left (left arg)
    let d := right (left arg)
    let u := right arg
    let n := left (right u)
    let l := right (right u)
    chooseZero t (out (pick l n d))
      (eqIf t (constant 1) (out zeroP)
        (ask (pair (eqIf t (constant 2) d (left d)) u)
          (pair (one pred (one pred t)) (pair (right d) u))))
  back :=
    let v := left arg
    let x := right arg
    let t := left v
    let b := left (right v)
    let u := right (right v)
    let G := left u
    let n := left (right u)
    let l := right (right u)
    chooseZero t (out (riseP x))
      (ltIf t (constant 3)
        (ask (pair b (eqIf t (constant 1) u (pair G (pair n (inc l)))))
          (pair (inc (inc t)) (pair x u)))
        (out (eqIf t (constant 3) (plusP G b x) (timesP G b x))))

def numEnv (g : Nat) (ns : List Nat) (l : Nat) := encode g (encode (pack ns) l)

set_option maxHeartbeats 180000 in
theorem numberEval (G : Nat) (ns : List Nat) (l : Nat) (a : NumTm) :
    Eval numberMachine (encode (num a) (numEnv G ns l))
      (prog (Source.number (liftNs G ns) a l)) (fuel (num a)) := by
  induction a generalizing l with
  | var i =>
    apply leaf
    simp (config := {decide:=true}) only [numberMachine,num,clock_code,ite_true,Source.number]
    apply congrArg yieldV
    apply pickSpec <;> simp only [numEnv,clock_code]
  | zero =>
    apply leaf
    simp (config := {decide:=true}) only [numberMachine,num,clock_code,Source.number]
    apply congrArg yieldV
    exact zeroPSpec G _ l
  | succ a i =>
    refine single (k:=encode 0 (encode (decode (num a)).2 (numEnv G ns l))) ?_ (i l) ?_ ?_
    · simp (config := {decide:=true}) only [numberMachine,num,clock_code]
    · simp (config := {decide:=true}) only [numberMachine,clock_code,ite_true,Source.number]
      apply congrArg yieldV
      exact riseSpec (p:=Source.number (liftNs G ns) a) (k:=l) (by simp only [clock_code])
    · simp only [num,fuel,spare];omega
  | add a b i j =>
    refine both (k:=encode 1 (encode (num b) (numEnv G ns l)))
      (l:=encode 3 (encode (prog (Source.number (liftNs G ns) a l)) (numEnv G ns l)))
      ?_ (i l) ?_ (j l) ?_ ?_
    · simp (config := {decide:=true}) only [numberMachine,num,clock_code]
    · simp (config := {decide:=true}) only [numberMachine,clock_code]
    · simp (config := {decide:=true}) only [numberMachine,clock_code,Source.number]
      apply congrArg yieldV
      apply plusSpec <;> simp only [numEnv,clock_code]
    · simp only [num,fuel,spare];omega
  | mul a b i j =>
    refine both (k:=encode 2 (encode (num b) (numEnv G ns l)))
      (l:=encode 4 (encode (prog (Source.number (liftNs G ns) a l)) (numEnv G ns l)))
      ?_ (i l) ?_ (j (l+1)) ?_ ?_
    · simp (config := {decide:=true}) only [numberMachine,num,clock_code]
    · simp (config := {decide:=true}) only [numberMachine,clock_code,numEnv]
    · simp (config := {decide:=true}) only [numberMachine,clock_code,Source.number]
      apply congrArg yieldV
      apply timesSpec <;> simp only [numEnv,clock_code]
    · simp only [num,fuel,spare];omega

def numP (G n l x : E) := run numberMachine (four x) (pair x (pair G (pair n l)))

variable {G n l x y u : E} {z k : Nat} {ns : List Nat}
theorem numSpec {a : NumTm} (h : unary G z = g) (w : unary n z = pack ns)
    (d : unary l z = k) (v : unary x z = num a) :
    unary (numP G n l x) z = prog (Source.number (liftNs g ns) a k) :=
  runSpec (numberEval g ns k a) (by simp only [clock_code,v])
    (by simp only [numEnv,clock_code,h,w,d,v])

def applyP (G n l t p w : E) :=
  chooseZero (left t) (feed p (numP G n l (right t))) (sealP p w)

theorem applySpec {a : Tm} {p : Source.E g} {b : Wire g}
    (h : unary G z = g) (w : unary n z = pack ns)
    (d : unary l z = k) (v : unary x z = term a)
    (q : unary y z = prog (p k)) (r : unary u z = wire b) :
    unary (applyP G n l x y u) z = prog (Source.applyAt (liftNs g ns) a p b k) := by
  cases a with
  | num t =>
    simp only [applyP,clock_code,v,term,ite_true,Source.applyAt]
    exact feedSpec q (numSpec h w d (a:=t) (by simp only [clock_code,v,term]))
  | setVar s i =>
    simp only [applyP,clock_code,v,term,ite_false,Nat.succ_ne_zero,Source.applyAt]
    exact sealSpec q r

#print axioms numSpec
#print axioms applySpec

end Aperture.Graded.PrimitiveDescent.Walk