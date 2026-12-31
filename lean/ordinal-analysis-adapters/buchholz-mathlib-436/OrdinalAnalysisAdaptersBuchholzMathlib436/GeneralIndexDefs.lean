import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericDefs
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch

/-- Literal numerical comparator with invalid labels in a numerical
initial segment; admitted labels retain the supplied order. -/
def pad (cmp : PR 2) (valid : PR 1) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let yes := inc (.zero : PR 2)
  eqIf (one valid a) yes (eqIf (one valid b) yes cmp .zero)
    (eqIf (one valid b) yes yes (ltIf a b yes .zero))

def rawCountable (bottom : Nat) : PR 1 :=
  let t : PR 1 := .proj 0
  let i := one first (one pred t)
  chooseZero t (inc .zero) (eqIf i (constant bottom) (inc .zero) .zero)

def collapsedValid (cmp : PR 2) (valid : PR 1) (bottom : Nat) : PR 1 :=
  let n : PR 1 := .proj 0
  let t := one pred n
  let yes := inc (.zero : PR 1)
  chooseZero n yes
    (eqIf (one (legalPR cmp valid) t) yes (one (rawCountable bottom) t) .zero)

def collapsedRawCmp (cmp : PR 2) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  chooseZero a .zero (chooseZero b (inc .zero)
    (two (comparePR cmp) (one pred a) (one pred b)))

def collapsedCmp (cmp : PR 2) (valid : PR 1) (bottom : Nat) : PR 2 :=
  pad (collapsedRawCmp cmp) (collapsedValid cmp valid bottom)

/-- The actual prepend-one index sum: left unit labels 0 and 1,
right shifted labels excluding the old bottom. -/
def prependValid (valid : PR 1) (bottom : Nat) : PR 1 :=
  let n : PR 1 := .proj 0
  let i := one first n
  let a := one second n
  let yes := inc (.zero : PR 1)
  chooseZero i (ltIf a (inc yes) yes .zero)
    (eqIf i yes (eqIf a (constant bottom) .zero (one valid a)) .zero)

def prependRawCmp (cmp : PR 2) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let i := one first a
  let j := one first b
  let x := one second a
  let y := one second b
  let yes := inc (.zero : PR 2)
  ltIf i j yes (eqIf i j (chooseZero i (ltIf x y yes .zero) (two cmp x y)) .zero)

def prependCmp (cmp : PR 2) (valid : PR 1) (bottom : Nat) : PR 2 :=
  pad (prependRawCmp cmp) (prependValid valid bottom)

/-- Exact top normalization, for positive predecessor height and
old top code zero: swap raw new bottom and raw new greatest code. -/
def prependSwap : PR 1 :=
  let n : PR 1 := .proj 0
  let t := constant (encode 1 0)
  chooseZero n t (eqIf n t .zero n)

def prependTopValid (valid : PR 1) (bottom : Nat) : PR 1 :=
  one (prependValid valid bottom) (one prependSwap (.proj 0))

def prependTopRawCmp (cmp : PR 2) : PR 2 :=
  two (prependRawCmp cmp) (one prependSwap (.proj 0)) (one prependSwap (.proj 1))

def prependTopCmp (cmp : PR 2) (valid : PR 1) (bottom : Nat) : PR 2 :=
  pad (prependTopRawCmp cmp)
    (prependTopValid valid bottom)

def omegaValid : PR 1 :=
  let n : PR 1 := .proj 0
  let i := one first (one pred n)
  let a := one second (one pred n)
  let yes := inc (.zero : PR 1)
  chooseZero n yes
    (ltIf a (inc yes) (chooseZero i yes (chooseZero a .zero yes)) .zero)

def omegaRawCmp : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let i := one first (one pred a)
  let j := one first (one pred b)
  let x := one second (one pred a)
  let y := one second (one pred b)
  let yes := inc (.zero : PR 2)
  chooseZero a .zero
    (chooseZero b yes (ltIf i j yes (eqIf i j (ltIf x y yes .zero) .zero)))

def omegaCmp : PR 2 := pad omegaRawCmp omegaValid

end ClassicalBuchholz.GeneralNumeric
