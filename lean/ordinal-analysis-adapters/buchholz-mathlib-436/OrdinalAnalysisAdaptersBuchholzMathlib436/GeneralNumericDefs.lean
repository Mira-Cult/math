import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericFirstGenerator
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (lookupEval tablePR table2PR tableLookup four three eval3 eval4 runFour runThree)
def tagIf {n : Nat} (cmp : PR 2) (a b yes no : PR n) : PR n :=
  eqIf (two cmp a b) (inc .zero) yes no

def compareBody (cmp : PR 2) : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let a := one first n
  let b := one second n
  let a' := one pred a
  let b' := one pred b
  let i := one first a'
  let j := one first b'
  let x := one first (one second a')
  let y := one first (one second b')
  let t := one second (one second a')
  let u := one second (one second b')
  let yes := inc (.zero : PR 2)
  chooseZero a (chooseZero b .zero yes)
    (chooseZero b .zero
      (tagIf cmp i j yes
        (eqIf i j (eqIf x y (tableLookup n (pair t u) w)
          (tableLookup n (pair x y) w)) .zero)))

def comparePR (cmp : PR 2) : PR 2 :=
  let n := pair (.proj 0 : PR 2) (.proj 1)
  two (compareBody cmp) n (one (tablePR (compareBody cmp)) n)

def generatorBody (cmp : PR 2) : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : PR 4)
  let below := tableLookup n t w
  chooseZero n .zero
    (chooseZero below (tagIf cmp j i .zero (eqIf a u yes (tableLookup n a w))) yes)

def generatorPR (cmp : PR 2) : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let u : PR 3 := .proj 2
  four (generatorBody cmp) n (three (table2PR (generatorBody cmp)) n i u) i u

def firstGeneratorBody (cmp : PR 2) : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : PR 4)
  let below := tableLookup n t w
  chooseZero n .zero
    (chooseZero below (eqIf j i (eqIf a u yes .zero)
      (tagIf cmp i j (tableLookup n a w) .zero)) yes)

def firstGeneratorPR (cmp : PR 2) : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let u : PR 3 := .proj 2
  four (firstGeneratorBody cmp) n (three (table2PR (firstGeneratorBody cmp)) n i u) i u

def generatorCheckStep (cmp : PR 2) : PR 4 :=
  let acc : PR 4 := .proj 0
  let u : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let i : PR 4 := .proj 3
  chooseZero acc .zero
    (chooseZero (three (generatorPR cmp) t i u) (inc .zero) (two (comparePR cmp) u t))

def generatorCheck (cmp : PR 2) : PR 3 := .recN (inc .zero) (generatorCheckStep cmp)

def OPR (cmp : PR 2) : PR 2 := three (generatorCheck cmp) (inc (.proj 1)) (.proj 1) (.proj 0)

def headPR (cmp : PR 2) : PR 3 :=
  let i : PR 3 := .proj 0
  let a : PR 3 := .proj 1
  let t : PR 3 := .proj 2
  let j := one first (one pred t)
  let b := one first (one second (one pred t))
  let yes := inc (.zero : PR 3)
  chooseZero t yes (tagIf cmp j i yes (eqIf i j (eqIf a b yes (two (comparePR cmp) b a)) .zero))

def legalBody (cmp : PR 2) (valid : PR 1) : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let i := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  chooseZero n (inc .zero)
    (eqIf (one valid i) (inc .zero) (chooseZero (tableLookup n a w) .zero
      (chooseZero (tableLookup n t w) .zero
        (chooseZero (two (OPR cmp) i a) .zero (three (headPR cmp) i a t)))) .zero)

def legalPR (cmp : PR 2) (valid : PR 1) : PR 1 := two (legalBody cmp valid) (.proj 0) (one (tablePR (legalBody cmp valid)) (.proj 0))

end ClassicalBuchholz.GeneralNumeric
