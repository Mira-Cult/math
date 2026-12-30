import SourceProofTransport.Indexed.StockIndexedUnifiedPRTable
import StockIndexedUnifiedPRZig

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawZig
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockReadyAll
open StockReadyMath (Zig rootBeta)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRScope (run5)
open StockIndexedUnifiedPRPaint (termWord pushPR runPush)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRPaintThin (constant node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedFiniteWords (zigWord)
open StockIndexedUnifiedPRZig (Edge Edge.word trace traceAppend traceReverse traceWord runFold runPath forwardPath backwardPath)
open StockIndexedUnifiedPRTable

def zigScan : PR 2 :=
  let here := PR.proj 0
  let table := PR.proj 1
  let src := field here 1
  let old := priorPR here (field here 2) table
  let atom := fun side => node2 side src (field old 3)
  let make := fun side => quad 124 (inc (field old 1)) (pushPR (atom side) (field old 2)) src (field old 4)
  matchTag here 54 (quad 124 .zero .zero src src)
    (matchTag here 55 (make 0)
    (matchTag here 56 (make 1) .zero))

def scanModel (w t : Nat) : Nat :=
  let f := inspectWord w
  let next := f 2
  let src := f 1
  let g := inspectWord (inspectWord t (w-(next+1)))
  let make := fun bit => nodeCode 124 [g 1+1,encode (nodeCode bit [src,g 3]) (g 2)+1,src,g 4]
  if f 0 = 54 then nodeCode 124 [0,0,src,src]
  else if f 0 = 55 then make 0
  else if f 0 = 56 then make 1
  else 0

theorem scanRun (w tab : Nat) : test zigScan w tab = scanModel w tab := by
  unfold test zigScan scanModel
  simp only [matchTagRun,quadExact,node2Exact,runPush,runInc,fieldRun,priorEval,PR.eval]
  rfl

def contour {a b : E} {n : Nat} (z : Zig rootBeta a b n) : Nat :=
  let xs := trace z
  nodeCode 124 [xs.length,vec (xs.map Edge.word),termWord a,termWord b]

def TraceRel (w data : Nat) : Prop :=
  ∀ {a b : E} {n : Nat} (z : Zig rootBeta a b n), zigWord z = w → data = contour z

set_option linter.unusedSimpArgs false in
theorem traceLocal (w tab : Nat) (all : OnTable TraceRel w tab) :
    TraceRel w (test zigScan w tab) := by
  intro a b n z e
  subst w
  rw [scanRun]
  have ready {i j : E} {d : Nat} (sub : Zig rootBeta i j d) (lt : zigWord sub < zigWord z) :=
    all (zigWord sub) lt sub rfl
  cases z with
  | nil => simp [scanModel,zigWord,trace,contour,inspectNode,vec]
  | forth e p =>
    have h := ready p (inNodeStrict 55 _ _ (by simp))
    simp only [zigWord] at h
    simp [scanModel,zigWord,trace,contour,inspectNode,h,vec,Edge.word]
  | back e p =>
    have h := ready p (inNodeStrict 56 _ _ (by simp))
    simp only [zigWord] at h
    simp [scanModel,zigWord,trace,contour,inspectNode,h,vec,Edge.word]

def zigTracePR : PR 1 := appendPR zigScan

theorem extractTrace {a b : E} {n : Nat} (z : Zig rootBeta a b n) :
    Aperture.Code.unary zigTracePR (zigWord z) = contour z :=
  courseCorrect zigScan TraceRel traceLocal (zigWord z) z rfl

def paintZig {n : Nat} (w flip acc : PR n) : PR n :=
  let trace := one zigTracePR w
  let count := field trace 1
  .comp StockIndexedUnifiedPRZig.zigFoldSized
    (Fin.cases count (Fin.cases count (Fin.cases flip (Fin.cases (field trace 2) (fun _ => acc)))))

theorem paintZigRun {a b : E} {d n : Nat} (z : Zig rootBeta a b d) (flip : Bool) (seed : Nat)
    (w f acc : PR n) (args : Fin n → Nat)
    (hw : w.eval args = zigWord z) (hf : f.eval args = flip.toNat) (ha : acc.eval args = seed) :
    (paintZig w f acc).eval args = runPath (trace z) flip seed := by
  have source : (one zigTracePR w).eval args = contour z := by rw [runOne,hw,extractTrace]
  have len : (field (one zigTracePR w) 1).eval args = (trace z).length := by
    simp [fieldRun,source,contour,inspectNode]
  have xs : (field (one zigTracePR w) 2).eval args = vec ((trace z).map Edge.word) := by
    simp [fieldRun,source,contour,inspectNode]
  unfold paintZig runPath runFold run5
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases len ?_ i
  intro j
  refine Fin.cases len ?_ j
  intro v
  refine Fin.cases hf ?_ v
  intro q
  refine Fin.cases xs ?_ q
  intro b
  exact Fin.cases ha (fun t => Fin.elim0 t) b

def seqPR : PR 2 := paintZig (.proj 0) .zero (.proj 1)

theorem seqExact {a b c : E} {m n : Nat} (p : Zig rootBeta a b m) (q : Zig rootBeta b c n) :
    test seqPR (zigWord p) (zigWord q) = zigWord (appendZig p q) := by
  unfold seqPR test
  rw [paintZigRun p false (zigWord q) _ _ _ _ rfl rfl rfl,
    forwardPath,← traceWord (appendZig p q),traceAppend,List.foldr_append,traceWord]

def invertPR : PR 1 :=
  let w := PR.proj 0
  paintZig w (constant 1) (unary 54 (field w 1))

theorem invertExact {a b : E} {n : Nat} (p : Zig rootBeta a b n) :
    Aperture.Code.unary invertPR (zigWord p) = zigWord (reverseZig p) := by
  let args := cons (zigWord p) Fin.elim0
  have source : (field (PR.proj (0 : Fin 1)) 1).eval args = termWord a := by
    rw [fieldRun]
    change inspectWord (zigWord p) 1 = _
    cases p <;> simp [zigWord,inspectNode]
  change (paintZig (.proj 0) (constant 1) (unary 54 (field (.proj 0) 1))).eval args = _
  rw [paintZigRun p true (nodeCode 54 [termWord a]) _ _ _ args rfl (by rw [StockIndexedUnifiedPRPaintThin.constantExact]; rfl)
    (by rw [unaryExact,source]),backwardPath,← traceWord (reverseZig p),traceReverse]

#print axioms extractTrace
#print axioms seqExact
#print axioms invertExact
end StockIndexedUnifiedPRRawZig
