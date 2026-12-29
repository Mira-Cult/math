import SourceProofTransport.Indexed.StockIndexedUnifiedPRPaintThin
import ArithmeticCoding.TaggedVector

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRArithmetic
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Env Kont)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay (Action arithStep retLineStep)
open StockLazyUnifiedFront (Code next)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (badRoof noTree)
open StockIndexedUnifiedPRScaffold (vec nodeCode valuePR valueExact)
open StockIndexedUnifiedPRScope (run5)
open StockIndexedUnifiedPRPaint (termWord pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedFiniteWords (ArenaWords readWord frameWord lineWord captureWord cellWord envWords kontWord commandWord)

def field {n : Nat} (w : PR n) (i : Nat) : PR n := valuePR (constant i) w
def unary {n : Nat} (tag : Nat) (a : PR n) : PR n :=
  pushPR (constant tag) (pushPR a .zero)
def quad {n : Nat} (tag : Nat) (a b c d : PR n) : PR n :=
  pushPR (constant tag) (pushPR a (pushPR b (pushPR c (pushPR d .zero))))

theorem fieldRun {n : Nat} (w : PR n) (i : Nat) (args : Fin n → Nat) :
    (field w i).eval args = inspectWord (w.eval args) i := by
  rw [field,valueRun,constantExact]

theorem fieldExact {n : Nat} (w : PR n) (tag : Nat) (xs : List Nat) (i : Nat)
    (args : Fin n → Nat) (e : w.eval args = nodeCode tag xs) :
    (field w i).eval args = ((tag::xs)[i]?).getD 0 := by
  rw [field,valueExact _ _ _ (tag::xs) e,constantExact]

theorem unaryExact {n : Nat} (tag : Nat) (a : PR n) (args : Fin n → Nat) :
    (unary tag a).eval args = nodeCode tag [a.eval args] := by
  rw [unary,runPush,constantExact,runPush]
  rfl

theorem quadExact {n : Nat} (tag : Nat) (a b c d : PR n) (args : Fin n → Nat) :
    (quad tag a b c d).eval args = nodeCode tag [a.eval args,b.eval args,c.eval args,d.eval args] := by
  rw [quad,runPush,constantExact,runPush,runPush,runPush,runPush]
  rfl

def matchTag {n : Nat} (w : PR n) (tag : Nat) (yes no : PR n) : PR n :=
  eqIf (field w 0) (constant tag) yes no

theorem matchTagExact {n : Nat} (w : PR n) (tag actual : Nat) (fields : List Nat)
    (yes no : PR n) (args : Fin n → Nat) (e : w.eval args = nodeCode actual fields) :
    (matchTag w tag yes no).eval args = if actual = tag then yes.eval args else no.eval args := by
  rw [matchTag,runEq,fieldExact _ _ _ _ _ e,constantExact]
  rfl

theorem matchTagRun {n : Nat} (w : PR n) (tag : Nat) (yes no : PR n) (args : Fin n → Nat) :
    (matchTag w tag yes no).eval args =
      if inspectWord (w.eval args) 0 = tag then yes.eval args else no.eval args := by
  rw [matchTag,runEq,fieldRun,constantExact]

def arithWordPR {n : Nat} (ambient d g j : PR n) : PR n :=
  let ret := node3 88 ambient d j
  let recurse := fun child kont => quad 87 ambient child g kont
  let kBin := fun tag => node3 tag (field d 2) g j
  matchTag d 42
    (quad 86 ambient (valuePR (field (field d 3) 1) (field g 2))
      (unary 70 j) (unary 54 (node2 8 (field d 1) (field d 2))))
    (matchTag d 44 (recurse (field d 1) (unary 76 j))
    (matchTag d 45 (recurse (field d 1) (kBin 79))
    (matchTag d 46 (recurse (field d 1) (unary 77 j))
    (matchTag d 47 (recurse (field d 1) (kBin 81))
    (matchTag d 48 (recurse (field d 1) (kBin 83))
    (matchTag d 49 (recurse (field d 3) (unary 78 j)) ret))))))

def arithPR : PR 4 := arithWordPR (.proj 0) (.proj 1) (.proj 2) (.proj 3)

theorem hypothesisWord {R : Root} {k n : Nat} {C F : Frame} {r : Role} {m : Signed}
    (W : ArenaWords R k) (g : Env (Code R k) k C F) (p : Read F r m)
    (off rows : PR n) (args : Fin n → Nat) (o : off.eval args = p.slot)
    (e : rows.eval args = vec (envWords W g)) :
    (valuePR off rows).eval args = cellWord W (g.read p) := by
  rw [valueExact _ _ _ (envWords W g) e,o,StockIndexedUnifiedFiniteWords.envWordsExact]
  rw [StockIndexedUnifiedPRThin.selectedWord (cellWord W) g p]
  rfl

def goWord {R : Root} {k : Nat} {C : Frame} (W : ArenaWords R k)
    (a : Action (Code R k) k C) : Nat :=
  match a with
  | .go q => commandWord W q
  | _ => 0


theorem inspectVec (xs : List Nat) (i : Nat) :
    inspectWord (vec xs) i = (xs[i]?).getD 0 := by
  rw [inspectWord,StockIndexedUnifiedPRScaffold.lookupVec,runPred]
  cases xs[i]? <;> rfl

def arithModel (A D G J : Nat) : Nat :=
    let f := inspectWord D
    let t := f 0
    if t = 42 then nodeCode 86 [A,inspectWord (inspectWord G 2) (inspectWord (f 3) 1),
      nodeCode 70 [J],nodeCode 54 [nodeCode 8 [f 1,f 2]]]
    else if t = 44 then nodeCode 87 [A,f 1,G,nodeCode 76 [J]]
    else if t = 45 then nodeCode 87 [A,f 1,G,nodeCode 79 [f 2,G,J]]
    else if t = 46 then nodeCode 87 [A,f 1,G,nodeCode 77 [J]]
    else if t = 47 then nodeCode 87 [A,f 1,G,nodeCode 81 [f 2,G,J]]
    else if t = 48 then nodeCode 87 [A,f 1,G,nodeCode 83 [f 2,G,J]]
    else if t = 49 then nodeCode 87 [A,f 3,G,nodeCode 78 [J]]
    else nodeCode 88 [A,D,J]

theorem arithWordRun {n : Nat} (a d g j : PR n) (args : Fin n → Nat) :
    (arithWordPR a d g j).eval args =
      arithModel (a.eval args) (d.eval args) (g.eval args) (j.eval args) := by
  simp only [arithModel,arithWordPR,matchTagRun,quadExact,node3Exact,unaryExact,node2Exact,fieldRun,valueRun]

set_option linter.unusedSimpArgs false in
theorem actualArithmeticOpcode {R : Root} {k : Nat} {C F : Frame} {x y : E}
    (W : ArenaWords R k) (d : Full.ILine k F x y)
    (g : Env (Code R k) k C F) (j : Kont (Code R k) k C x y) :
    StockIndexedUnifiedPRScaffold.run4 arithPR (frameWord C) (lineWord d)
      (captureWord F (envWords W g)) (kontWord W j) = goWord W (arithStep d g j) := by
  unfold StockIndexedUnifiedPRScaffold.run4 arithPR
  rw [arithWordRun]
  change arithModel (frameWord C) (lineWord d) (captureWord F (envWords W g)) (kontWord W j) = _
  unfold arithModel
  cases d
  case hyp p =>
    simp [inspectNode, inspectVec, captureWord, readWord, arithStep, goWord, lineWord, commandWord,
      cellWord, StockIndexedUnifiedFiniteWords.zigWord, termWord,
      StockIndexedUnifiedFiniteWords.envWordsExact, StockIndexedUnifiedPRThin.selectedWord]
  all_goals
    simp [inspectNode, arithStep, goWord, lineWord, commandWord, kontWord]

theorem actualArithTryStep {R : Root} {k : Nat} (hk : 1 < k) {C F : Frame} {x y : E}
    (W : ArenaWords R k) (d : Full.ILine k F x y) (g : Env (Code R k) k C F)
    (j : Kont (Code R k) k C x y) (bad : badRoof (bracket C) = true) :
    (tryStep hk (⟨C,.arith d g j,bad⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (StockIndexedUnifiedPRScaffold.run4 arithPR (frameWord C) (lineWord d)
        (captureWord F (envWords W g)) (kontWord W j)) := by
  rw [actualArithmeticOpcode]
  cases d <;> rfl

#print axioms actualArithmeticOpcode
#print axioms actualArithTryStep
end StockIndexedUnifiedPRArithmetic
