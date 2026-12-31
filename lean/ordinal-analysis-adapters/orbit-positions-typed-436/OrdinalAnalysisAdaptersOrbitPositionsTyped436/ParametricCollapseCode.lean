import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricOps
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexDefs
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.ParametricPR.General
open Aperture.Bridge Aperture.Batch
open Ops
def tagIf {n : Nat} (actor : Expr 2) (a b yes no : Expr n) : Expr n :=
  eqIf (two actor a b) (inc .zero) yes no

def compareBody (actor : Expr 2) : Expr 2 :=
  let n : Expr 2 := .proj 0
  let w : Expr 2 := .proj 1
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
  let yes := inc (.zero : Expr 2)
  chooseZero a (chooseZero b .zero yes)
    (chooseZero b .zero
      (tagIf actor i j yes
        (eqIf i j (eqIf x y (tableLookup n (pair t u) w)
          (tableLookup n (pair x y) w)) .zero)))

def comparePR (actor : Expr 2) : Expr 2 :=
  let n := pair (.proj 0 : Expr 2) (.proj 1)
  two (compareBody actor) n (one (tablePR (compareBody actor)) n)

def generatorBody (actor : Expr 2) : Expr 4 :=
  let n : Expr 4 := .proj 0
  let w : Expr 4 := .proj 1
  let i : Expr 4 := .proj 2
  let u : Expr 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : Expr 4)
  let below := tableLookup n t w
  chooseZero n .zero
    (chooseZero below (tagIf actor j i .zero (eqIf a u yes (tableLookup n a w))) yes)

def generatorPR (actor : Expr 2) : Expr 3 :=
  let n : Expr 3 := .proj 0
  let i : Expr 3 := .proj 1
  let u : Expr 3 := .proj 2
  four (generatorBody actor) n (three (table2PR (generatorBody actor)) n i u) i u

def firstGeneratorBody (actor : Expr 2) : Expr 4 :=
  let n : Expr 4 := .proj 0
  let w : Expr 4 := .proj 1
  let i : Expr 4 := .proj 2
  let u : Expr 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : Expr 4)
  let below := tableLookup n t w
  chooseZero n .zero
    (chooseZero below (eqIf j i (eqIf a u yes .zero)
      (tagIf actor i j (tableLookup n a w) .zero)) yes)

def firstGeneratorPR (actor : Expr 2) : Expr 3 :=
  let n : Expr 3 := .proj 0
  let i : Expr 3 := .proj 1
  let u : Expr 3 := .proj 2
  four (firstGeneratorBody actor) n (three (table2PR (firstGeneratorBody actor)) n i u) i u

def generatorCheckStep (actor : Expr 2) : Expr 4 :=
  let acc : Expr 4 := .proj 0
  let u : Expr 4 := .proj 1
  let t : Expr 4 := .proj 2
  let i : Expr 4 := .proj 3
  chooseZero acc .zero
    (chooseZero (three (generatorPR actor) t i u) (inc .zero) (two (comparePR actor) u t))

def generatorCheck (actor : Expr 2) : Expr 3 := .recN (inc .zero) (generatorCheckStep actor)

def OPR (actor : Expr 2) : Expr 2 := three (generatorCheck actor) (inc (.proj 1)) (.proj 1) (.proj 0)

def headPR (actor : Expr 2) : Expr 3 :=
  let i : Expr 3 := .proj 0
  let a : Expr 3 := .proj 1
  let t : Expr 3 := .proj 2
  let j := one first (one pred t)
  let b := one first (one second (one pred t))
  let yes := inc (.zero : Expr 3)
  chooseZero t yes (tagIf actor j i yes (eqIf i j (eqIf a b yes (two (comparePR actor) b a)) .zero))

def legalBody (actor : Expr 2) (valid : Expr 1) : Expr 2 :=
  let n : Expr 2 := .proj 0
  let w : Expr 2 := .proj 1
  let i := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  chooseZero n (inc .zero)
    (eqIf (one valid i) (inc .zero) (chooseZero (tableLookup n a w) .zero
      (chooseZero (tableLookup n t w) .zero
        (chooseZero (two (OPR actor) i a) .zero (three (headPR actor) i a t)))) .zero)

def legalPR (actor : Expr 2) (valid : Expr 1) : Expr 1 := two (legalBody actor valid) (.proj 0) (one (tablePR (legalBody actor valid)) (.proj 0))

/-- Literal numerical comparator with invalid labels in a numerical
initial segment; admitted labels retain the supplied order. -/
def pad (actor : Expr 2) (valid : Expr 1) : Expr 2 :=
  let a : Expr 2 := .proj 0
  let b : Expr 2 := .proj 1
  let yes := inc (.zero : Expr 2)
  eqIf (one valid a) yes (eqIf (one valid b) yes actor .zero)
    (eqIf (one valid b) yes yes (ltIf a b yes .zero))

def rawCountable (bottom : Nat) : Expr 1 :=
  let t : Expr 1 := .proj 0
  let i := one first (one pred t)
  chooseZero t (inc .zero) (eqIf i (constant bottom) (inc .zero) .zero)

def collapsedValid (actor : Expr 2) (valid : Expr 1) (bottom : Nat) : Expr 1 :=
  let n : Expr 1 := .proj 0
  let t := one pred n
  let yes := inc (.zero : Expr 1)
  chooseZero n yes
    (eqIf (one (legalPR actor valid) t) yes (one (rawCountable bottom) t) .zero)

def collapsedRawCmp (actor : Expr 2) : Expr 2 :=
  let a : Expr 2 := .proj 0
  let b : Expr 2 := .proj 1
  chooseZero a .zero (chooseZero b (inc .zero)
    (two (comparePR actor) (one pred a) (one pred b)))

def collapsedCmp (actor : Expr 2) (valid : Expr 1) (bottom : Nat) : Expr 2 :=
  pad (collapsedRawCmp actor) (collapsedValid actor valid bottom)

/-- The actual prepend-one index sum: left unit labels 0 and 1,
right shifted labels excluding the old bottom. -/
def prependValid (valid : Expr 1) (bottom : Nat) : Expr 1 :=
  let n : Expr 1 := .proj 0
  let i := one first n
  let a := one second n
  let yes := inc (.zero : Expr 1)
  chooseZero i (ltIf a (inc yes) yes .zero)
    (eqIf i yes (eqIf a (constant bottom) .zero (one valid a)) .zero)

def prependRawCmp (actor : Expr 2) : Expr 2 :=
  let a : Expr 2 := .proj 0
  let b : Expr 2 := .proj 1
  let i := one first a
  let j := one first b
  let x := one second a
  let y := one second b
  let yes := inc (.zero : Expr 2)
  ltIf i j yes (eqIf i j (chooseZero i (ltIf x y yes .zero) (two actor x y)) .zero)

def prependCmp (actor : Expr 2) (valid : Expr 1) (bottom : Nat) : Expr 2 :=
  pad (prependRawCmp actor) (prependValid valid bottom)

/-- Exact top normalization, for positive predecessor height and
old top code zero: swap raw new bottom and raw new greatest code. -/
def prependSwap : Expr 1 :=
  let n : Expr 1 := .proj 0
  let t := constant (encode 1 0)
  chooseZero n t (eqIf n t .zero n)

def prependTopValid (valid : Expr 1) (bottom : Nat) : Expr 1 :=
  one (prependValid valid bottom) (one prependSwap (.proj 0))

def prependTopRawCmp (actor : Expr 2) : Expr 2 :=
  two (prependRawCmp actor) (one prependSwap (.proj 0)) (one prependSwap (.proj 1))

def prependTopCmp (actor : Expr 2) (valid : Expr 1) (bottom : Nat) : Expr 2 :=
  pad (prependTopRawCmp actor)
    (prependTopValid valid bottom)

def omegaValid : Expr 1 :=
  let n : Expr 1 := .proj 0
  let i := one first (one pred n)
  let a := one second (one pred n)
  let yes := inc (.zero : Expr 1)
  chooseZero n yes
    (ltIf a (inc yes) (chooseZero i yes (chooseZero a .zero yes)) .zero)

def omegaRawCmp : Expr 2 :=
  let a : Expr 2 := .proj 0
  let b : Expr 2 := .proj 1
  let i := one first (one pred a)
  let j := one first (one pred b)
  let x := one second (one pred a)
  let y := one second (one pred b)
  let yes := inc (.zero : Expr 2)
  chooseZero a .zero
    (chooseZero b yes (ltIf i j yes (eqIf i j (ltIf x y yes .zero) .zero)))

def omegaCmp : Expr 2 := pad omegaRawCmp omegaValid


@[simp] theorem specTagIf {n : Nat} (f : Expr 2) (a b y z : Expr n) (v : PR 1) (c : PR 2) :
    specialize (tagIf f a b y z) v c=ClassicalBuchholz.GeneralNumeric.tagIf (specialize f v c) (specialize a v c) (specialize b v c) (specialize y v c) (specialize z v c) := by
  simp [tagIf,ClassicalBuchholz.GeneralNumeric.tagIf,specialize]

@[simp] theorem specCompareBody (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (compareBody f) v c=ClassicalBuchholz.GeneralNumeric.compareBody (specialize f v c) := by
  simp [compareBody,ClassicalBuchholz.GeneralNumeric.compareBody,specialize]

@[simp] theorem specComparePR (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (comparePR f) v c=ClassicalBuchholz.GeneralNumeric.comparePR (specialize f v c) := by
  simp [comparePR,ClassicalBuchholz.GeneralNumeric.comparePR,specialize]

@[simp] theorem specGeneratorBody (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (generatorBody f) v c=ClassicalBuchholz.GeneralNumeric.generatorBody (specialize f v c) := by
  simp [generatorBody,ClassicalBuchholz.GeneralNumeric.generatorBody,specialize]

@[simp] theorem specGeneratorPR (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (generatorPR f) v c=ClassicalBuchholz.GeneralNumeric.generatorPR (specialize f v c) := by
  simp [generatorPR,ClassicalBuchholz.GeneralNumeric.generatorPR,specialize]

@[simp] theorem specFirstGeneratorBody (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (firstGeneratorBody f) v c=ClassicalBuchholz.GeneralNumeric.firstGeneratorBody (specialize f v c) := by
  simp [firstGeneratorBody,ClassicalBuchholz.GeneralNumeric.firstGeneratorBody,specialize]

@[simp] theorem specFirstGeneratorPR (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (firstGeneratorPR f) v c=ClassicalBuchholz.GeneralNumeric.firstGeneratorPR (specialize f v c) := by
  simp [firstGeneratorPR,ClassicalBuchholz.GeneralNumeric.firstGeneratorPR,specialize]

@[simp] theorem specGeneratorCheckStep (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (generatorCheckStep f) v c=ClassicalBuchholz.GeneralNumeric.generatorCheckStep (specialize f v c) := by
  simp [generatorCheckStep,ClassicalBuchholz.GeneralNumeric.generatorCheckStep,specialize]

@[simp] theorem specGeneratorCheck (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (generatorCheck f) v c=ClassicalBuchholz.GeneralNumeric.generatorCheck (specialize f v c) := by
  simp [generatorCheck,ClassicalBuchholz.GeneralNumeric.generatorCheck,specialize]

@[simp] theorem specOPR (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (OPR f) v c=ClassicalBuchholz.GeneralNumeric.OPR (specialize f v c) := by
  simp [OPR,ClassicalBuchholz.GeneralNumeric.OPR,specialize]

@[simp] theorem specHeadPR (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (headPR f) v c=ClassicalBuchholz.GeneralNumeric.headPR (specialize f v c) := by
  simp [headPR,ClassicalBuchholz.GeneralNumeric.headPR,specialize]

@[simp] theorem specLegalBody (f : Expr 2) (m : Expr 1) (v : PR 1) (c : PR 2) :
    specialize (legalBody f m) v c=ClassicalBuchholz.GeneralNumeric.legalBody (specialize f v c) (specialize m v c) := by
  simp [legalBody,ClassicalBuchholz.GeneralNumeric.legalBody,specialize]

@[simp] theorem specLegalPR (f : Expr 2) (m : Expr 1) (v : PR 1) (c : PR 2) :
    specialize (legalPR f m) v c=ClassicalBuchholz.GeneralNumeric.legalPR (specialize f v c) (specialize m v c) := by
  simp [legalPR,ClassicalBuchholz.GeneralNumeric.legalPR,specialize]

@[simp] theorem specPad (f : Expr 2) (m : Expr 1) (v : PR 1) (c : PR 2) :
    specialize (pad f m) v c=ClassicalBuchholz.GeneralNumeric.pad (specialize f v c) (specialize m v c) := by
  simp [pad,ClassicalBuchholz.GeneralNumeric.pad,specialize]

@[simp] theorem specRawCountable (b : Nat) (v : PR 1) (c : PR 2) :
    specialize (rawCountable b) v c=ClassicalBuchholz.GeneralNumeric.rawCountable b := by
  simp [rawCountable,ClassicalBuchholz.GeneralNumeric.rawCountable,specialize]

@[simp] theorem specCollapsedValid (f : Expr 2) (m : Expr 1) (b : Nat) (v : PR 1) (c : PR 2) :
    specialize (collapsedValid f m b) v c=ClassicalBuchholz.GeneralNumeric.collapsedValid (specialize f v c) (specialize m v c) b := by
  simp [collapsedValid,ClassicalBuchholz.GeneralNumeric.collapsedValid,specialize]

@[simp] theorem specCollapsedRawCmp (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (collapsedRawCmp f) v c=ClassicalBuchholz.GeneralNumeric.collapsedRawCmp (specialize f v c) := by
  simp [collapsedRawCmp,ClassicalBuchholz.GeneralNumeric.collapsedRawCmp,specialize]

@[simp] theorem specCollapsedCmp (f : Expr 2) (m : Expr 1) (b : Nat) (v : PR 1) (c : PR 2) :
    specialize (collapsedCmp f m b) v c=ClassicalBuchholz.GeneralNumeric.collapsedCmp (specialize f v c) (specialize m v c) b := by
  simp [collapsedCmp,ClassicalBuchholz.GeneralNumeric.collapsedCmp,specialize]

@[simp] theorem specPrependValid (m : Expr 1) (b : Nat) (v : PR 1) (c : PR 2) :
    specialize (prependValid m b) v c=ClassicalBuchholz.GeneralNumeric.prependValid (specialize m v c) b := by
  simp [prependValid,ClassicalBuchholz.GeneralNumeric.prependValid,specialize]

@[simp] theorem specPrependRawCmp (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (prependRawCmp f) v c=ClassicalBuchholz.GeneralNumeric.prependRawCmp (specialize f v c) := by
  simp [prependRawCmp,ClassicalBuchholz.GeneralNumeric.prependRawCmp,specialize]

@[simp] theorem specPrependCmp (f : Expr 2) (m : Expr 1) (b : Nat) (v : PR 1) (c : PR 2) :
    specialize (prependCmp f m b) v c=ClassicalBuchholz.GeneralNumeric.prependCmp (specialize f v c) (specialize m v c) b := by
  simp [prependCmp,ClassicalBuchholz.GeneralNumeric.prependCmp,specialize]

@[simp] theorem specPrependSwap  (v : PR 1) (c : PR 2) :
    specialize (prependSwap) v c=ClassicalBuchholz.GeneralNumeric.prependSwap := by
  simp [prependSwap,ClassicalBuchholz.GeneralNumeric.prependSwap,specialize]

@[simp] theorem specPrependTopValid (m : Expr 1) (b : Nat) (v : PR 1) (c : PR 2) :
    specialize (prependTopValid m b) v c=ClassicalBuchholz.GeneralNumeric.prependTopValid (specialize m v c) b := by
  simp [prependTopValid,ClassicalBuchholz.GeneralNumeric.prependTopValid,specialize]

@[simp] theorem specPrependTopRawCmp (f : Expr 2) (v : PR 1) (c : PR 2) :
    specialize (prependTopRawCmp f) v c=ClassicalBuchholz.GeneralNumeric.prependTopRawCmp (specialize f v c) := by
  simp [prependTopRawCmp,ClassicalBuchholz.GeneralNumeric.prependTopRawCmp,specialize]

@[simp] theorem specPrependTopCmp (f : Expr 2) (m : Expr 1) (b : Nat) (v : PR 1) (c : PR 2) :
    specialize (prependTopCmp f m b) v c=ClassicalBuchholz.GeneralNumeric.prependTopCmp (specialize f v c) (specialize m v c) b := by
  simp [prependTopCmp,ClassicalBuchholz.GeneralNumeric.prependTopCmp,specialize]


/-- Specializing the actual oracle syntax to any input PR comparator/mask
gives exactly the previously verified raw numerical collapse program. -/
theorem actualCollapseCmp (v : PR 1) (c : PR 2) (b : Nat) :
    specialize (collapsedCmp .cmp .mask b) v c = ClassicalBuchholz.GeneralNumeric.collapsedCmp c v b := by
  simp [specialize]
theorem actualCollapseValid (v : PR 1) (c : PR 2) (b : Nat) :
    specialize (collapsedValid .cmp .mask b) v c = ClassicalBuchholz.GeneralNumeric.collapsedValid c v b := by
  simp [specialize]
#print axioms actualCollapseCmp
#print axioms actualCollapseValid
end NativeLongAsk.ParametricPR.General
