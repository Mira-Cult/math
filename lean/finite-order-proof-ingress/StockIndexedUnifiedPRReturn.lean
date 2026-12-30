import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRReturn
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Kont)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay (Action retLineStep)
open StockLazyUnifiedFront (Code)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (badRoof noTree)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRScope (run5)
open StockIndexedUnifiedPRScaffold (nodeCode)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedFiniteWords
  (ArenaWords frameWord lineWord captureWord cellWord envWords kontWord commandWord zigWord)

def retWordPR {n : Nat} (ambient d j x y : PR n) : PR n :=
  let ret := fun p => node3 88 ambient p (field j 1)
  let nextLeft := fun tag => quad 87 ambient (field j 1) (field j 2) (node2 tag d (field j 3))
  let nextRight := fun tag => node3 88 ambient (node2 tag (field j 1) d) (field j 2)
  matchTag j 74 (quad 86 ambient (unary 69 d) (field j 1) (unary 54 (node2 8 x y)))
    (matchTag j 76 (ret (unary 44 d))
    (matchTag j 77 (ret (unary 46 d))
    (matchTag j 78 (ret (node3 49 (field x 1) (field y 1) d))
    (matchTag j 79 (nextLeft 80)
    (matchTag j 80 (nextRight 45)
    (matchTag j 81 (nextLeft 82)
    (matchTag j 82 (nextRight 47)
    (matchTag j 83 (nextLeft 84)
    (matchTag j 84 (nextRight 48) .zero)))))))))

/-- x/y are the canonical encoded indices of the typed judgment.
The zero opcode is the refutation/invalid-tag case, never a successor. -/
def retPR : PR 5 := retWordPR (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4)

def retModel (A D J X Y : Nat) : Nat :=
  let f := inspectWord J
  let t := f 0
  let ret := fun p => nodeCode 88 [A,p,f 1]
  let nextLeft := fun tag => nodeCode 87 [A,f 1,f 2,nodeCode tag [D,f 3]]
  let nextRight := fun tag => nodeCode 88 [A,nodeCode tag [f 1,D],f 2]
  if t = 74 then nodeCode 86 [A,nodeCode 69 [D],f 1,nodeCode 54 [nodeCode 8 [X,Y]]]
  else if t = 76 then ret (nodeCode 44 [D])
  else if t = 77 then ret (nodeCode 46 [D])
  else if t = 78 then ret (nodeCode 49 [inspectWord X 1,inspectWord Y 1,D])
  else if t = 79 then nextLeft 80
  else if t = 80 then nextRight 45
  else if t = 81 then nextLeft 82
  else if t = 82 then nextRight 47
  else if t = 83 then nextLeft 84
  else if t = 84 then nextRight 48
  else 0

theorem retWordRun {n : Nat} (a d j x y : PR n) (args : Fin n → Nat) :
    (retWordPR a d j x y).eval args =
      retModel (a.eval args) (d.eval args) (j.eval args) (x.eval args) (y.eval args) := by
  simp only [retModel,retWordPR,matchTagRun,quadExact,node3Exact,unaryExact,node2Exact,fieldRun,PR.eval]

set_option linter.unusedSimpArgs false in
theorem actualReturnOpcode {R : Root} {k : Nat} {C : Frame} {x y : E}
    (W : ArenaWords R k) (d : Full.ILine k C x y) (j : Kont (Code R k) k C x y) :
    run5 retPR (frameWord C) (lineWord d) (kontWord W j) (termWord x) (termWord y) =
      goWord W (retLineStep d j) := by
  unfold run5 retPR
  rw [retWordRun]
  change retModel (frameWord C) (lineWord d) (kontWord W j) (termWord x) (termWord y) = _
  cases j <;>
    simp [retModel,inspectNode,retLineStep,goWord,lineWord,commandWord,kontWord,cellWord,zigWord,termWord]

theorem actualReturnTryStep {R : Root} {k : Nat} (hk : 1 < k) {C : Frame} {x y : E}
    (W : ArenaWords R k) (d : Full.ILine k C x y) (j : Kont (Code R k) k C x y)
    (bad : badRoof (bracket C) = true) :
    (tryStep hk (⟨C,.retLine d j,bad⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (run5 retPR (frameWord C) (lineWord d) (kontWord W j) (termWord x) (termWord y)) := by
  rw [actualReturnOpcode]
  cases j
  case refute t =>
    have checked : (Tree.impossible t d.erase).check k (bracket C) = true := by
      simp [Tree.check,d.erase_check]
    exact False.elim (noTree (.impossible t d.erase) bad checked)
  all_goals rfl

#print axioms actualReturnOpcode
#print axioms actualReturnTryStep
end StockIndexedUnifiedPRReturn
