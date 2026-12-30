import StockSponsorPRARecodeSequent
import StockD4InferChildEquation

/-!
**Search terms** · all 29 source rules | Walk.proof code | one-based tags | original premise slots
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

open StockWordFields (nth)
open StockD4SourceHeight (left right)
open Delayed.Template (field_nth)
open StockActualTable (rows)

def payload (j : Nat) : PR 1 :=
  let a := field (.proj 0) 1
  let b := field (.proj 0) 2
  let c := field (.proj 0) 3
  let d := field (.proj 0) 4
  match j with
  | 0 | 2 | 3 | 8 | 13 | 14 | 17 | 18 | 25 => one formPR a
  | 6 | 7 | 24 | 28 => a
  | 19 | 21 => pair a (pair (one formPR b) (one termPR c))
  | 20 | 22 => pair a (pair (one formPR b) (one seqPR c))
  | 23 => pair a (one formPR b)
  | 26 => pair a (one termPR b)
  | 27 => pair a (pair (one termPR b) (pair (one termPR c) (one formPR d)))
  | _ => .zero

def dataAt (j : Nat) (p : M) : M :=
  let a := nth p 1
  let b := nth p 2
  let c := nth p 3
  let d := nth p 4
  match j with
  | 0 | 2 | 3 | 8 | 13 | 14 | 17 | 18 | 25 => fm a
  | 6 | 7 | 24 | 28 => a
  | 19 | 21 => pairN a (pairN (fm b) (tm c))
  | 20 | 22 => pairN a (pairN (fm b) (sq c))
  | 23 => pairN a (fm b)
  | 26 => pairN a (tm b)
  | 27 => pairN a (pairN (tm b) (pairN (tm c) (fm d)))
  | _ => Z

theorem payloadEval (j : Nat) (p : M) : at1 (payload j) p = dataAt j p := by
  unfold payload dataAt
  dsimp only
  split <;> simp only [at1,oneE,pairE,StockWordFields.field_model,Equations.proj,
    Equations.zero] <;> rfl

def pickChild : Option Nat → PR 2
  | none => .zero
  | some i => sub i

def clause (j : Nat) : PR 2 :=
  pair (constant (j+1)) (pair (one (payload j) (.proj 0))
    (pair (pickChild (left j)) (pickChild (right j))))

def proofArms := (List.range' 0 29).map clause
def proofPR := convert proofArms
def pf (p : M) := at1 proofPR p

def kid (p : M) : Option Nat → M
  | none => Z
  | some i => pf (nth p i)

theorem chooseClause (j i n : Nat) (lo : i ≤ j) (hi : j < i+n) :
    branch j i ((List.range' i n).map clause) = clause j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,branch]
    by_cases h : j = i
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h,ih _ (by omega) (by omega)]

theorem pickChildEval (p : M) (nz : p ≠ Z) (i : Option Nat) :
    at2 (pickChild i) p (rows (arms 0 proofArms) p) = kid p i := by
  cases i with
  | none => exact zeroAt _ _
  | some i =>
    rw [pickChild,subE _ nz,field_nth]
    rfl

theorem pfAt {p : M} {j : Nat} (nz : p ≠ Z) (tag : Aperture.PRA.head p = lit j) (hi : j < 29) :
    pf p = nodeN (lit (j+1)) (dataAt j p) (kid p (left j)) (kid p (right j)) := by
  have e : fieldM p 0 = lit j := by rw [field_nth]; exact tag
  have b : branch j 0 proofArms = clause j := chooseClause j _ _ (Nat.zero_le _) hi
  rw [pf,proofPR,atTag _ e,b,clause,pairAt,constAt,pairAt,oneAt,pairAt,
    pickChildEval _ nz,pickChildEval _ nz]
  have x : at2 (.proj 0) p (rows (arms 0 proofArms) p) = p := Equations.proj _ _
  rw [x,payloadEval]
  rfl

#print axioms payloadEval
#print axioms pfAt
end StockSponsor.PRA.Recode
