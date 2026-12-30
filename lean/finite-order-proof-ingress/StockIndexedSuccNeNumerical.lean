import StockIndexedSuccNeEmitter

/-! Static primitive-recursive numeric opcode for the actual SuccNeZero
retained indexed literal. It has no host Tree input or syntax search.
Numeric frame/key/slot/bound words are already authenticated operands. -/
namespace StockIndexedSuccNeNumerical
open RichGentzen Z3Source
open StockIndexedSuccNeEmitter
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedFiniteWords (roleWord codeWord frameWord ArenaWords)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedCutTree (Read Role Frame bracket)
open Aperture.Bridge
open Aperture.Code (inc pair runPair runInc)

abbrev W := PR 4

def small : Nat → W
  | 0 => .zero
  | n+1 => inc (small n)

theorem runSmall (n : Nat) (xs : Fin 4 → Nat) : (small n).eval xs = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [small,runInc,ih]

def cells : List W → W
  | [] => .zero
  | x::xs => inc (pair x (cells xs))

theorem runCells (ws : List W) (args : Fin 4 → Nat) :
    (cells ws).eval args = vec (ws.map (fun p => p.eval args)) := by
  induction ws with
  | nil => rfl
  | cons x xs ih => simp only [cells,runInc,runPair,ih,vec,List.map_cons]

def pack (tag : Nat) (a : List W) : W := inc (pair (small tag) (cells a))

theorem runPack (tag : Nat) (a : List W) (args : Fin 4 → Nat) :
    (pack tag a).eval args = nodeCode tag (a.map (fun p => p.eval args)) := by
  simp only [pack,nodeCode,runPair,runInc,runSmall,runCells]

def key (depth i : Nat) : W :=
  pack 16 [cells ((1::List.replicate depth 0).map small),cells [small i]]

theorem runKey (i j : Nat) (xs : Fin 4 → Nat) :
    (key i j).eval xs = roleWord (roleAt i j) := by
  unfold key roleWord roleAt StockIndexedCutTree.Full.Lift.localRole
  simp only [runPack,List.map_cons,List.map_nil,runCells,List.map_map,Function.comp_def,runSmall,List.map_id']

def mark : Nat := 917

/-- The marker is private to this fixed finite authored expression, never
looked up from the runtime arena or compared to a runtime nominal. -/
def rename (n : Nat) : E → E
  | .p s i => if s = 0 ∧ i = mark then .p 0 n else .p s i
  | .slot i => .slot i
  | .zero => .zero
  | .bot => .bot
  | .succ a => .succ (rename n a)
  | .add a b => .add (rename n a) (rename n b)
  | .mul a b => .mul (rename n a) (rename n b)
  | .abs s a => .abs s (rename n a)
  | .eq a b => .eq (rename n a) (rename n b)
  | .ap a b => .ap (rename n a) (rename n b)
  | .neg a => .neg (rename n a)
  | .conj a b => .conj (rename n a) (rename n b)
  | .all s a => .all s (rename n a)

/-- Structural compile runs once on authored metalanguage literals. At
runtime the resulting PR term has no case analysis on emitted Trees. -/
def term : E → W
  | .p s i => if s = 0 ∧ i = mark then pack 0 [small 0,.proj 3] else pack 0 [small s,small i]
  | .slot i => pack 1 [small i]
  | .zero => pack 2 []
  | .succ a => pack 3 [term a]
  | .add a b => pack 4 [term a,term b]
  | .mul a b => pack 5 [term a,term b]
  | .abs s a => pack 6 [small s,term a]
  | .bot => pack 7 []
  | .eq a b => pack 8 [term a,term b]
  | .ap a b => pack 9 [term a,term b]
  | .neg a => pack 10 [term a]
  | .conj a b => pack 11 [term a,term b]
  | .all s a => pack 12 [small s,term a]

theorem runTerm (a : E) (xs : Fin 4 → Nat) :
    (term a).eval xs = termWord (rename (xs 3) a) := by
  induction a <;> simp_all only [term,rename,termWord,runPack,runSmall,List.map_cons,List.map_nil]
  · split <;> simp_all only [runPack,runSmall,PR.eval,List.map_cons,List.map_nil,termWord]

def readPR (slot key : W) (pol : Nat) (e : E) : W :=
  pack 20 [slot,key,pack pol [term e]]

theorem runRead (slot key : W) (pol : Nat) (e : E) (xs : Fin 4 → Nat) :
    (readPR slot key pol e).eval xs =
      readAtWord (slot.eval xs) (key.eval xs) pol (rename (xs 3) e) := by
  simp only [readPR,readAtWord,runPack,List.map_cons,List.map_nil,runTerm]

def body : W :=
  let x := E.p 0 mark
  let g := E.number x
  let a := E.neg (rel x)
  let b := rel x
  let e := E.eq (.succ x) .zero
  let z := E.number .zero
  let y := E.number (.succ x)
  let c := E.conj g (.neg a)
  let d := E.conj z e
  let L := pack 42 [term (.succ x),term .zero,readPR (small 1) (key 6 1) 17 e]
  let F := pack 93 [term x,L]
  let F := pack 96 [term z,term e,key 6 0,key 6 1,readPR (small 1) (key 5 1) 17 d,F]
  let F := pack 96 [term y,term d,key 5 0,key 5 1,readPR (small 0) (key 4 0) 17 b,F]
  let F := pack 95 [term b,key 4 0,readPR (small 0) (key 3 0) 18 (.neg b),F]
  let F := pack 94 [term a,key 3 0,readPR (small 1) (key 2 1) 17 (.neg a),F]
  let F := pack 96 [term g,term (.neg a),key 2 0,key 2 1,readPR (small 0) (key 1 0) 17 c,F]
  pack 95 [term c,key 1 0,readPR (small 0) (key 0 0) 18 (.neg c),F]

theorem bodyExact (xs : Fin 4 → Nat) : body.eval xs = bodyWord (xs 3) := by
  simp only [body,bodyWord,runPack,runKey,runTerm,runRead,runSmall,List.map_cons,List.map_nil]
  rfl

/-- Inputs are exactly: frameWord, original root roleWord, original
physical root read index, fresh roof bound. No material t is an input. -/
def opcode : W :=
  pack 39 [.proj 0,pack 99 [small 0,term family,.proj 3,key 0 0,readPR (.proj 2) (.proj 1) 18 (.all 0 family),body]]

theorem opcodeExact (xs : Fin 4 → Nat) :
    opcode.eval xs = numeric (xs 0) (xs 1) (xs 2) (xs 3) := by
  simp only [opcode,numeric,runPack,runRead,runKey,runTerm,runSmall,bodyExact,PR.eval,List.map_cons,List.map_nil]
  rfl

#print axioms opcodeExact
end StockIndexedSuccNeNumerical
