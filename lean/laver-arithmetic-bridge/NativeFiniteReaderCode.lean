import NativeFiniteReader
import NativeHistoricalCodec
import NativeMacroPRCore

/-! Actual primitive-recursive term-code producer for the finite
ignored-query fragment. The code uses literal tree constructors,
not an astronomically long unary constant for a Gödel number. -/
namespace NativeQuery.NativeFiniteReader
open NativeLongAsk NativeLongAsk.FinitePlan.Numeric HistoricalCodec
open Aperture.Bridge Aperture.Code

theorem rawRen (n : Nat) (f : Nat→Nat) : (raw n).ren f=raw n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [raw,Term.ren,ih]

def literalTree {n : Nat} : Tree → PR n
  | .atom a => one atomPR (constant a)
  | .fork a b => two forkPR (literalTree a) (literalTree b)

theorem literalTreeExact {n : Nat} (t : Tree) (v : Fin n→Nat) :
    (literalTree t).eval v=treeCode t := by
  induction t with
  | atom a => rw [literalTree,runOne,runConstant,treeCodeAtom]; rfl
  | fork a b ha hb =>
    rw [literalTree,runTwo,ha,hb,treeCodeFork]; rfl

def branchTree (ty body : Tree) : Tree :=
  .fork (.fork ty (.fork body (.atom 1))) (.atom 5)

def finiteBodyCode {n : Nat} (ty : Tree) (p : PR n) : PR n :=
  two forkPR (two forkPR (literalTree ty)
    (two forkPR p (literalTree (.atom 1)))) (literalTree (.atom 5))

theorem finiteBodyCodeExact {n : Nat} (ty : Tree) (p : PR n) (v : Fin n→Nat) (b : Tree)
    (h : p.eval v=treeCode b) : (finiteBodyCode ty p).eval v=treeCode (branchTree ty b) := by
  unfold finiteBodyCode branchTree
  simp only [runTwo,literalTreeExact,h,treeCodeFork]
  rfl

def iterTree (ty base : Tree) : Nat→Tree
  | 0=>base
  | n+1=>branchTree ty (iterTree ty base n)

def iterCode (ty base : Tree) : PR 1 :=
  .recN (literalTree base) (finiteBodyCode ty (.proj 0))

theorem iterCodeExact (ty base : Tree) (n : Nat) :
    unary (iterCode ty base) n=treeCode (iterTree ty base n) := by
  induction n with
  | zero => exact literalTreeExact base Fin.elim0
  | succ n ih =>
    change (finiteBodyCode ty (.proj 0 : PR 2)).eval
      (cons (unary (iterCode ty base) n) (cons n Fin.elim0)) = _
    exact finiteBodyCodeExact ty _ _ _ ih

theorem rawTreeEq (n : Nat) :
    encTerm (raw n)=iterTree (encTy CN) (encTerm (raw 0)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change encTerm (.ask (.lam CN ((raw n).ren (·+1)))) = iterTree (encTy CN) (encTerm (raw 0)) (n+1)
    rw [rawRen]
    simp only [iterTree,encTerm,branchTree,ih]
def finiteReaderCodePR : PR 1 := iterCode (encTy CN) (encTerm (raw 0))

theorem finiteReaderCodeExact (n : Nat) :
    unary finiteReaderCodePR n=tCode (raw n) := by
  calc
    unary finiteReaderCodePR n = treeCode (iterTree (encTy CN) (encTerm (raw 0)) n) := iterCodeExact _ _ _
    _ = tCode (raw n) := congrArg treeCode (rawTreeEq n).symm
#print axioms rawRen
#print axioms iterCodeExact
#print axioms finiteReaderCodeExact
end NativeQuery.NativeFiniteReader
