import ArithmeticCoding.ProgramIndex
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
#check_failure Aperture.Graded.PrimitiveDescent.localChain
#check_failure Aperture.Graded.PrimitiveDescent.Syntax.certified
example (f : PR 2) (x : Nat) :
    unary (printAt f) x = serial (close f x) := printSpec f x
example (f : PR 2) (x n : Nat) :
    unary (close f x) n = test f n x := closeSpec f x n
example {n} (p q : PR n) (h : serial p = serial q) : p = q := serial_inj p q h
example (c f : PR 2) (x : Nat)
    (h : ∀ n, test c (test f (n+1) x) (test f n x) = 1) :
    Descends c (unary (printAt f) x) := specialize c f x h
