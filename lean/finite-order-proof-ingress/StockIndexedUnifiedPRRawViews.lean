import StockIndexedUnifiedPRRawZig
import StockIndexedUnifiedPRModal

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawViews
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockReadyMath (Zig rootBeta)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code)
open StockLazyUnifiedPlay (signedView PHead NHead ViewOf)
open StockIndexedUnifiedPRScaffold (nodeCode)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRRawZig (seqPR seqExact)
open StockIndexedUnifiedFiniteWords (ArenaWords cellWord zigWord)

def attach (data atEnd : Nat) : Nat :=
  if data = 0 then nodeCode 54 [atEnd] else data

def attachPR {n : Nat} (data atEnd : PR n) : PR n :=
  chooseZero data (unary 54 atEnd) data

theorem attachExact {n : Nat} (d atEnd : PR n) (args : Fin n → Nat) :
    (attachPR d atEnd).eval args = attach (d.eval args) (atEnd.eval args) := by
  rw [attachPR,runChoose,unaryExact,attach]

def viewStep : PR 2 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let z := field w 1
  let old := priorPR w (field w 2) tab
  let core := one first old
  let path := attachPR (one second old) (field z 1)
  let shifted := pair core (two seqPR path z)
  matchTag w 72 shifted (matchTag w 73 shifted (pair w .zero))

def viewModel (w tab : Nat) : Nat :=
  let f := inspectWord w
  let z := f 1
  let old := decode (inspectWord tab (w-(f 2+1)))
  let next := encode old.1 (test seqPR (attach old.2 (inspectWord z 1)) z)
  if f 0 = 72 then next
  else if f 0 = 73 then next
  else encode w 0

theorem viewStepRun (w tab : Nat) : test viewStep w tab = viewModel w tab := by
  unfold test viewStep viewModel
  simp only [matchTagRun,runPair,runTwo,runOne,runFirst,runSecond,attachExact,fieldRun,priorEval,PR.eval]
  rfl

theorem zigStart {a b : E} {n : Nat} (z : Zig rootBeta a b n) :
    inspectWord (zigWord z) 1 = termWord a := by
  cases z <;> simp [zigWord,inspectNode]

def Stored {R : Root} {k : Nat} {C : Frame} {m : Signed}
    (W : ArenaWords R k) (v : Cell (Code R k) k C m) (data : Nat) : Prop :=
  match m,signedView v with
  | .pos a,h => (decode data).1 = cellWord W h.head.value ∧
      attach (decode data).2 (termWord a) = zigWord h.path
  | .neg a,h => (decode data).1 = cellWord W h.head.value ∧
      attach (decode data).2 (termWord a) = zigWord h.path

def ViewRel {R : Root} {k : Nat} (W : ArenaWords R k) (w out : Nat) : Prop :=
  ∀ {C : Frame} {m : Signed} (v : Cell (Code R k) k C m),
    cellWord W v = w → Stored W v out

theorem nonzeroZig {a b : E} {n : Nat} (z : Zig rootBeta a b n) : zigWord z ≠ 0 := by
  cases z <;> simp [zigWord,nodeCode,StockIndexedUnifiedPRScaffold.vec]

set_option linter.unusedSimpArgs false in
theorem viewsLocal {R : Root} {k : Nat} (W : ArenaWords R k) (w tab : Nat)
    (all : OnTable (ViewRel W) w tab) : ViewRel W w (test viewStep w tab) := by
  intro C m v e
  subst w
  rw [viewStepRun]
  have child {U : Signed} (p : Cell (Code R k) k C U) (lt : cellWord W p < cellWord W v) :=
    all (cellWord W p) lt p rfl
  cases v
  case neutral p =>
    cases m <;> simp [viewModel,inspectNode,cellWord,decoded,Stored,signedView,PHead.value,NHead.value,attach,zigWord]
  case castP z p =>
    have h := child p (inNodeStrict 72 _ _ (by simp))
    simp only [Stored,cellWord] at h
    unfold Stored
    simp only [viewModel,cellWord,inspectNode,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,ite_eq_left rfl,decoded,signedView]
    rw [zigStart,h.1,h.2,seqExact]
    simp [attach,decoded,nonzeroZig]
  case castN z p =>
    have h := child p (inNodeStrict 73 _ _ (by simp))
    simp only [Stored,cellWord] at h
    unfold Stored
    simp only [viewModel,cellWord,inspectNode,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,ite_eq_right (by decide : 73 ≠ 72),ite_eq_left rfl,decoded,signedView]
    rw [zigStart,h.1,h.2,seqExact]
    simp [attach,decoded,nonzeroZig]
  all_goals
    simp [viewModel,inspectNode,cellWord,decoded,Stored,signedView,PHead.value,NHead.value,
      StockLazyUnifiedPlay.PCore.value,StockLazyUnifiedPlay.NCore.value,attach,zigWord]

def stripPR : PR 1 := appendPR viewStep

theorem exactStrip {R : Root} {k : Nat} {C : Frame} {m : Signed}
    (W : ArenaWords R k) (v : Cell (Code R k) k C m) :
    Stored W v (Aperture.Code.unary stripPR (cellWord W v)) :=
  courseCorrect viewStep (ViewRel W) (viewsLocal W) _ v rfl

#print axioms exactStrip
end StockIndexedUnifiedPRRawViews
