import SourceProofTransport.Indexed.StockIndexedUnifiedPRTableAt
import SourceProofTransport.Lazy.StockLazyUnifiedAdminDebtCore

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawLineDebt
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockIndexedUnifiedPRScaffold (vec valuePR)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedUnifiedFiniteWords (lineWord readWord)
open StockLazyUnifiedAdminDebt (line)

def lineStep : PR 3 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let v := PR.proj 2
  let f := field w
  let h := valuePR (field (f 3) 1) v
  let k := fun i => priorPR w (f i) t
  let A := inc (inc (k 1))
  let B := inc (inc (inc (two plus (k 1) (k 2))))
  matchTag w 42 (inc (inc h))
    (matchTag w 44 A
    (matchTag w 45 B
    (matchTag w 46 A
    (matchTag w 47 B
    (matchTag w 48 B
    (matchTag w 49 (inc (inc (k 3))) (constant 1)))))))

def lineModel (w t v : Nat) : Nat :=
  let f := inspectWord w
  let get := fun i => inspectWord t (w-(f i+1))
  let hyp := inspectWord v (inspectWord (f 3) 1)
  let A := get 1+2
  let B := get 2+get 1+3
  let g := f 0
  if g = 42 then hyp+2
  else if g = 44 then A
  else if g = 45 then B
  else if g = 46 then A
  else if g = 47 then B
  else if g = 48 then B
  else if g = 49 then get 3+2
  else 1

theorem lineRun (w t v : Nat) : run3 lineStep w t v = lineModel w t v := by
  unfold run3 lineStep lineModel
  simp only [matchTagRun,fieldRun,priorEval,runInc,valueRun,runTwo,runPlus,constantExact,PR.eval]
  simp only [Nat.add_assoc]
  rfl

def LineRel (p : List Nat) (w r : Nat) : Prop :=
  ∀ {k : Nat} {C : Frame} {x y : E} (d : ILine k C x y), lineWord d = w → r = line p d

set_option linter.unusedSimpArgs false in
theorem lineLocal (p : List Nat) (w t : Nat) (below : OnTable (LineRel p) w t) :
    LineRel p w (run3 lineStep w t (vec p)) := by
  intro k C x y d same
  subst w
  rw [lineRun]
  have g {u v : E} (c : ILine k C u v) (lt : lineWord c < lineWord d) :=
    below (lineWord c) lt c rfl
  cases d
  case sym d =>
    have h := g d (inNodeStrict 44 _ _ (by simp))
    simp only [lineWord] at h
    simp [lineModel,lineWord,inspectNode,line,h]
    omega
  case trans d e =>
    have hl := g d (inNodeStrict 45 _ _ (by simp))
    have hr := g e (inNodeStrict 45 _ _ (by simp))
    simp only [lineWord] at hl hr
    simp [lineModel,lineWord,inspectNode,line,hl,hr]
    omega
  case succ d =>
    have h := g d (inNodeStrict 46 _ _ (by simp))
    simp only [lineWord] at h
    simp [lineModel,lineWord,inspectNode,line,h]
    omega
  case add d e =>
    have hl := g d (inNodeStrict 47 _ _ (by simp))
    have hr := g e (inNodeStrict 47 _ _ (by simp))
    simp only [lineWord] at hl hr
    simp [lineModel,lineWord,inspectNode,line,hl,hr]
    omega
  case mul d e =>
    have hl := g d (inNodeStrict 48 _ _ (by simp))
    have hr := g e (inNodeStrict 48 _ _ (by simp))
    simp only [lineWord] at hl hr
    simp [lineModel,lineWord,inspectNode,line,hl,hr]
    omega
  case inj d =>
    have h := g d (inNodeStrict 49 _ _ (by simp))
    simp only [lineWord] at h
    simp [lineModel,lineWord,inspectNode,line,h]
    omega
  all_goals simp [lineModel,lineWord,readWord,inspectNode,inspectVec,line,Nat.add_comm]

def lineDebtPR : PR 2 := appendAt lineStep

theorem lineDebtExact {k : Nat} {C : Frame} {x y : E} (p : List Nat) (d : ILine k C x y) :
    test lineDebtPR (lineWord d) (vec p) = line p d :=
  courseAtExact lineStep (vec p) (LineRel p) (lineLocal p) (lineWord d) d rfl

#print axioms lineDebtExact
end StockIndexedUnifiedPRRawLineDebt
