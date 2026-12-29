import ArithmeticCoding.PrimitiveOps

/-! Exact tagged numeric vectors and field inspection shared by the indexed
proof transport. The authored encoders are moved unchanged from the
historical source29 scaffold; no proof-specific type or editor import. -/
set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRScaffold
open Aperture.Bridge Aperture.Code Aperture.Batch

/-- A zero row tariff is not the absent-row marker. Every list
cons is tagged positive; lookup uses the same separate presence tag. -/
def vec : List Nat → Nat
  | [] => 0
  | x::xs => (encode x (vec xs))+1

def tailPR : PR 1 := chooseZero (.proj 0) .zero (one second (one pred (.proj 0)))
def headPR : PR 1 := chooseZero (.proj 0) .zero (inc (one first (one pred (.proj 0))))
def dropPR : PR 2 := .recN (.proj 0) (one tailPR (.proj 0))
def lookupPR : PR 2 := one headPR (two dropPR (.proj 0) (.proj 1))

theorem tailVec (xs : List Nat) : unary tailPR (vec xs) = vec (xs.drop 1) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold unary tailPR
    rw [runChoose]
    change (if encode x (vec xs)+1 = 0 then _ else _) = _
    rw [ite_eq_right (by omega),runOne,runOne,runPred]
    change unary second ((encode x (vec xs)+1)-1) = vec xs
    rw [Nat.add_sub_cancel,runSecond,decoded]

theorem headVec (xs : List Nat) : unary headPR (vec xs) = (xs[0]?).elim 0 Nat.succ := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold unary headPR
    rw [runChoose]
    change (if encode x (vec xs)+1 = 0 then _ else _) = _
    rw [ite_eq_right (by omega),runInc,runOne,runOne,runPred]
    change unary first ((encode x (vec xs)+1)-1)+1 = x+1
    rw [Nat.add_sub_cancel,runFirst,decoded]

theorem dropVec (n : Nat) (xs : List Nat) : test dropPR n (vec xs) = vec (xs.drop n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change unary tailPR (test dropPR n (vec xs)) = vec (xs.drop (n+1))
    rw [ih,tailVec,List.drop_drop]

theorem lookupVec (n : Nat) (xs : List Nat) :
    test lookupPR n (vec xs) = (xs[n]?).elim 0 Nat.succ := by
  unfold lookupPR test
  rw [runOne,runTwo]
  change unary headPR (test dropPR n (vec xs)) = _
  rw [dropVec,headVec,List.getElem?_drop,Nat.add_zero]

def valuePR {n : Nat} (i xs : PR n) : PR n :=
  one pred (two lookupPR i xs)

theorem valueExact {n : Nat} (i xs : PR n) (args : Fin n → Nat) (vs : List Nat)
    (input : xs.eval args = vec vs) :
    (valuePR i xs).eval args = (vs[i.eval args]?).getD 0 := by
  rw [valuePR,runOne,runTwo,input,lookupVec,runPred]
  cases vs[i.eval args]? <;> rfl

def nodeCode (tag : Nat) (children : List Nat) : Nat := (encode tag (vec children))+1
def nodePR : PR 2 := inc (pair (.proj 0) (.proj 1))
theorem nodeExact (tag : Nat) (children : List Nat) :
    test nodePR tag (vec children) = nodeCode tag children := by
  unfold test nodePR nodeCode
  rw [runInc,runPair]
  rfl

end StockIndexedUnifiedPRScaffold

namespace StockIndexedUnifiedPRArithmetic
open Aperture.Bridge Aperture.Code Aperture.Batch
open StockIndexedUnifiedPRScaffold (vec nodeCode valuePR valueExact lookupPR lookupVec)

def inspectWord (w i : Nat) : Nat :=
  Aperture.Code.unary pred (test StockIndexedUnifiedPRScaffold.lookupPR i w)

theorem valueRun {n : Nat} (i w : PR n) (args : Fin n → Nat) :
    (valuePR i w).eval args = inspectWord (w.eval args) (i.eval args) := by
  rw [valuePR,runOne,runTwo]
  rfl

theorem inspectNode (tag : Nat) (xs : List Nat) (i : Nat) :
    inspectWord (nodeCode tag xs) i = ((tag::xs)[i]?).getD 0 := by
  change Aperture.Code.unary pred (test lookupPR i (vec (tag::xs))) = _
  rw [lookupVec,runPred]
  cases (tag::xs)[i]? <;> rfl

#print axioms inspectNode
end StockIndexedUnifiedPRArithmetic
