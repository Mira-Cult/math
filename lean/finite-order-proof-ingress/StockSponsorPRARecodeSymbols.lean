import StockSponsorPRADelayedFormInduct
import OriginalSeedRecoder.Transport.ReviewGrammar

/-!
**Search terms** · Stock word recoding | native Walk source symbols | course of values | no decoding into host syntax
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open StockIndexedUnifiedPRTable (appendPR priorPR)
open StockActualTable (rows result_at prior_exact)

/-- The alternatives are indexed by the zero-based source tag. -/
def arms : Nat → List (PR 2) → PR 2
  | _, [] => .zero
  | i, b::bs => eqIf (field (.proj 0) 0) (constant i) b (arms (i+1) bs)

def branch (t : Nat) : Nat → List (PR 2) → PR 2
  | _, [] => .zero
  | i, b::bs => if t = i then b else branch t (i+1) bs

def convert (bs : List (PR 2)) : PR 1 := appendPR (arms 0 bs)

def arg (i : Nat) : PR 2 := field (.proj 0) i
def sub (i : Nat) : PR 2 := priorPR (.proj 0) (arg i) (.proj 1)

theorem choose {w : M} {t : Nat} (e : fieldM w 0 = lit t) (r : M)
    (bs : List (PR 2)) (i : Nat) :
    at2 (arms i bs) w r = at2 (branch t i bs) w r := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    unfold arms branch
    by_cases h : t = i
    · rw [ite_eq_left h]
      unfold at2
      refine eqIfSame _ _ _ _ _ ?_
      rw [fieldE,Equations.proj,constE]
      exact e.trans (congrArg lit h)
    · rw [ite_eq_right h,← ih]
      unfold at2
      refine eqIfDiff _ _ _ _ _ ?_
      rw [fieldE,Equations.proj,constE]
      exact fun he => h (lit_inj (e.symm.trans he))

theorem atTag {w : M} {t : Nat} (bs : List (PR 2)) (e : fieldM w 0 = lit t) :
    at1 (convert bs) w = at2 (branch t 0 bs) w (rows (arms 0 bs) w) :=
  (result_at (arms 0 bs) w).trans (choose e _ bs 0)

theorem subE (bs : List (PR 2)) {w : M} (nz : w ≠ Z) (i : Nat) :
    at2 (sub i) w (rows (arms 0 bs) w) = at1 (convert bs) (fieldM w i) := by
  unfold at2 sub
  rw [prior_exact (arms 0 bs) _ _ _ _ (by rw [Equations.proj,Equations.proj];rfl)
    (by rw [arg,fieldE,Equations.proj]; exact fieldM_lt_any nz i)]
  rw [arg,fieldE,Equations.proj]
  rfl

theorem argE (i : Nat) (w r : M) : at2 (arg i) w r = fieldM w i := by
  unfold at2 arg
  rw [fieldE,Equations.proj]
  rfl

theorem pairAt (a b : PR 2) (w r : M) :
    at2 (pair a b) w r = pairN (at2 a w r) (at2 b w r) := pairE _ _ _

theorem oneAt (f : PR 1) (a : PR 2) (w r : M) :
    at2 (one f a) w r = at1 f (at2 a w r) := oneE _ _ _

theorem incAt (a : PR 2) (w r : M) : at2 (inc a) w r = S (at2 a w r) := incE _ _
theorem constAt (n : Nat) (w r : M) : at2 (constant n) w r = lit n := constE _ _
theorem zeroAt (w r : M) : at2 .zero w r = Z := Equations.zero _

def numArms : List (PR 2) :=
  [pair .zero (arg 1), pair (constant 1) .zero, pair (constant 2) (sub 1),
   pair (constant 3) (pair (sub 1) (sub 2)), pair (constant 4) (pair (sub 1) (sub 2))]

def numPR := convert numArms
def num (a : M) := at1 numPR a

def termArms : List (PR 2) :=
  [pair .zero (one numPR (arg 1)), pair (inc (arg 1)) (arg 2)]

def termPR := convert termArms
def tm (a : M) := at1 termPR a

def formArms : List (PR 2) :=
  [.zero,
   pair (constant 1) (pair (arg 1) (pair (one termPR (arg 2)) (one termPR (arg 3)))),
   pair (constant 2) (pair (arg 1) (pair (one termPR (arg 2)) (one termPR (arg 3)))),
   pair (constant 3) (sub 1),
   pair (constant 4) (pair (sub 1) (sub 2)), pair (constant 5) (pair (sub 1) (sub 2)),
   pair (constant 6) (pair (sub 1) (sub 2)), pair (constant 7) (pair (arg 1) (sub 2)),
   pair (constant 8) (pair (arg 1) (sub 2))]

def formPR := convert formArms
def fm (a : M) := at1 formPR a

#print axioms atTag
#print axioms subE
end StockSponsor.PRA.Recode
