import SourceProofTransport.Indexed.StockIndexedUnifiedPRTable
import SourceProofTransport.Indexed.StockIndexedUnifiedPRLift

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawLift
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockReadyMath (liftRead)
open StockTheoryLeafEnvelope (Root)
open StockIndexedCutTree.Full (ILine)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyUnifiedFront (Code)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedFiniteWords

inductive Route where
  | k (i : Nat)  -- keep old static field
  | i (i : Nat)  -- increment old ambient physical slot
  | o (i : Nat)  -- descend into ambient-relative object
  | e (i : Nat)  -- descend into ordered environment vector

def recipes : List (Nat × List Route) :=
  [(20,[.i 1,.k 2,.k 3]),
   (42,[.k 1,.k 2,.o 3]),
   (44,[.o 1]),
   (45,[.o 1,.o 2]),
   (46,[.o 1]),
   (47,[.o 1,.o 2]),
   (48,[.o 1,.o 2]),
   (49,[.k 1,.k 2,.o 3]),
   (57,[.k 1,.e 2]),
   (58,[.o 1]),
   (59,[.k 1,.k 2,.k 3,.o 4]),
   (60,[.o 1,.o 2]),
   (61,[.k 1,.k 2,.k 3,.k 4,.k 5,.o 6]),
   (62,[.k 1,.k 2,.k 3,.k 4,.k 5,.o 6]),
   (63,[.o 1]),
   (64,[.o 1]),
   (65,[.o 1]),
   (66,[.o 1]),
   (67,[.k 1,.k 2,.k 3,.o 4]),
   (68,[.k 1,.k 2,.k 3,.o 4]),
   (69,[.o 1]),
   (70,[.o 1]),
   (72,[.k 1,.o 2]),
   (73,[.k 1,.o 2]),
   (74,[.o 1]),
   (76,[.o 1]),
   (77,[.o 1]),
   (78,[.o 1]),
   (79,[.k 1,.o 2,.o 3]),
   (80,[.o 1,.o 2]),
   (81,[.k 1,.o 2,.o 3]),
   (82,[.o 1,.o 2]),
   (83,[.k 1,.o 2,.o 3]),
   (84,[.o 1,.o 2])]

def routePR {n : Nat} (w tab : PR n) : Route → PR n
  | .k i => field w i
  | .i i => inc (field w i)
  | .o i => one first (priorPR w (field w i) tab)
  | .e i => one second (priorPR w (field w i) tab)

def routeModel (w tab : Nat) : Route → Nat
  | .k i => inspectWord w i
  | .i i => inspectWord w i+1
  | .o i => (decode (inspectWord tab (w-(inspectWord w i+1)))).1
  | .e i => (decode (inspectWord tab (w-(inspectWord w i+1)))).2

theorem routeRun {n : Nat} (w tab : PR n) (args : Fin n → Nat) (m : Route) :
    (routePR w tab m).eval args = routeModel (w.eval args) (tab.eval args) m := by
  cases m <;> simp [routePR,routeModel,fieldRun,priorEval,runInc,runOne,runFirst,runSecond]

def nodePR {n : Nat} (tag : Nat) (xs : List (PR n)) : PR n :=
  pushPR (constant tag) (xs.foldr pushPR .zero)

theorem nodeRun {n : Nat} (tag : Nat) (xs : List (PR n)) (args : Fin n → Nat) :
    (nodePR tag xs).eval args = nodeCode tag (xs.map (fun x => x.eval args)) := by
  have ev : ∀ es : List (PR n), (es.foldr pushPR .zero).eval args = vec (es.map (fun x => x.eval args)) := by
    intro es
    induction es with
    | nil => rfl
    | cons p t ih =>
      change (pushPR p (t.foldr pushPR .zero)).eval args = _
      rw [runPush,ih]
      rfl
  rw [nodePR,runPush,constantExact,ev]
  rfl

def choose {n : Nat} (w tab : PR n) : List (Nat × List Route) → PR n
  | [] => w
  | (t,r)::rs => matchTag w t (nodePR t (r.map (routePR w tab))) (choose w tab rs)

def objectModel (w tab : Nat) : List (Nat × List Route) → Nat
  | [] => w
  | (t,r)::rs => if inspectWord w 0 = t then nodeCode t (r.map (routeModel w tab)) else objectModel w tab rs

theorem objectRun {n : Nat} (w tab : PR n) (args : Fin n → Nat) (r : List (Nat × List Route)) :
    (choose w tab r).eval args = objectModel (w.eval args) (tab.eval args) r := by
  induction r with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨tag,r⟩
    simp [choose,objectModel,matchTagRun,nodeRun,ih,List.map_map,Function.comp_def,routeRun]

def envPR {n : Nat} (w tab : PR n) : PR n :=
  let raw := one pred w
  let h := one first raw
  let t := one second raw
  chooseZero w .zero (pushPR (one first (priorPR w h tab)) (one second (priorPR w t tab)))

def envModel (w tab : Nat) : Nat :=
  if w = 0 then 0
  else
    let p := decode (w-1)
    encode (decode (inspectWord tab (w-(p.1+1)))).1
      (decode (inspectWord tab (w-(p.2+1)))).2 + 1

theorem envRun {n : Nat} (w tab : PR n) (args : Fin n → Nat) :
    (envPR w tab).eval args = envModel (w.eval args) (tab.eval args) := by
  simp [envPR,envModel,runChoose,runPush,priorEval,runOne,runFirst,runSecond,runPred,PR.eval]

def liftStep : PR 2 := pair (choose (.proj 0) (.proj 1) recipes) (envPR (.proj 0) (.proj 1))

theorem stepRun (w tab : Nat) :
    test liftStep w tab = encode (objectModel w tab recipes) (envModel w tab) := by
  unfold test liftStep
  rw [runPair,objectRun,envRun]
  rfl

structure LiftRel {R : Root} {k : Nat} (W : ArenaWords R k) (row : Row) (w out : Nat) : Prop where
  read : ∀ {C : Frame} {r : Role} {m : Signed} (p : Read C r m), readWord p = w →
    (decode out).1 = readWord (liftRead p row)
  line : ∀ {C : Frame} {a b : E} (d : ILine k C a b), lineWord d = w →
    (decode out).1 = lineWord (StockReadyAll.lineLift d row)
  cell : ∀ {C : Frame} {m : Signed} (v : Cell (Code R k) k C m), cellWord W v = w →
    (decode out).1 = cellWord W (v.lift row)
  kont : ∀ {C : Frame} {x y : E} (j : Kont (Code R k) k C x y), kontWord W j = w →
    (decode out).1 = kontWord W (j.lift row)
  capture : ∀ {C F : Frame} (g : Env (Code R k) k C F), captureWord F (envWords W g) = w →
    (decode out).1 = captureWord F (envWords W (g.lift row))
  env : ∀ {C F : Frame} (g : Env (Code R k) k C F), vec (envWords W g) = w →
    (decode out).2 = vec (envWords W (g.lift row))

def captureOf {R : Root} {k : Nat} {C F : Frame}
    (W : ArenaWords R k) (g : Env (Code R k) k C F) : Nat := captureWord F (envWords W g)

/-! A lifting row declares its actual numeric constructor and typed child
objects. The original table supplies a strict child lookup, and the named
LiftRel projection selects the correct read/line/cell/kont/capture output.
The kernel still verifies that child's strict numeric descent and every
encoded result field against the actual recipe. -/
local macro "verifyLiftOne " ro:ident tag:num word:term:max project:ident arg:ident
    shape:ident lift:ident : tactic => do
  let sh ← `(Lean.Parser.Tactic.simpLemma| $shape:ident)
  let lf ← `(Lean.Parser.Tactic.simpLemma| $lift:ident)
  `(tactic| (
    have h0 := $project ($ro $word (inNodeStrict $tag _ _ (by simp [captureOf]))) $arg rfl
    simp only [$(⟨sh.raw⟩),captureOf] at h0
    simp [decoded,objectModel,recipes,routeModel,inspectNode,$(⟨sh.raw⟩),$(⟨lf.raw⟩),h0]))

local macro "verifyLiftTwo " ro:ident tag:num w0:term:max r0:ident a0:ident
    w1:term:max r1:ident a1:ident shape:ident lift:ident : tactic => do
  let sh ← `(Lean.Parser.Tactic.simpLemma| $shape:ident)
  let lf ← `(Lean.Parser.Tactic.simpLemma| $lift:ident)
  `(tactic| (
    have h0 := $r0 ($ro $w0 (inNodeStrict $tag _ _ (by simp [captureOf]))) $a0 rfl
    have h1 := $r1 ($ro $w1 (inNodeStrict $tag _ _ (by simp [captureOf]))) $a1 rfl
    simp only [$(⟨sh.raw⟩),captureOf] at h0 h1
    simp [decoded,objectModel,recipes,routeModel,inspectNode,$(⟨sh.raw⟩),$(⟨lf.raw⟩),h0,h1]))

set_option linter.unusedSimpArgs false in
theorem localExact {R : Root} {k : Nat} (W : ArenaWords R k) (bump : Row) (w tab : Nat)
    (sub : OnTable (LiftRel W bump) w tab) : LiftRel W bump w (test liftStep w tab) := by
  have ro (child : Nat) (h : child < w) := sub child h
  rw [stepRun]
  constructor
  · intro C r m p e
    subst w
    cases p
    simp [decoded,objectModel,recipes,routeModel,inspectNode,readWord,liftRead]
  · intro C a b d e
    subst w
    cases d
    case hyp p =>
      verifyLiftOne ro 42 (readWord p) LiftRel.read p lineWord StockReadyAll.lineLift
    case sym p =>
      verifyLiftOne ro 44 (lineWord p) LiftRel.line p lineWord StockReadyAll.lineLift
    case trans p q =>
      verifyLiftTwo ro 45 (lineWord p) LiftRel.line p (lineWord q) LiftRel.line q lineWord StockReadyAll.lineLift
    case succ p =>
      verifyLiftOne ro 46 (lineWord p) LiftRel.line p lineWord StockReadyAll.lineLift
    case add p q =>
      verifyLiftTwo ro 47 (lineWord p) LiftRel.line p (lineWord q) LiftRel.line q lineWord StockReadyAll.lineLift
    case mul p q =>
      verifyLiftTwo ro 48 (lineWord p) LiftRel.line p (lineWord q) LiftRel.line q lineWord StockReadyAll.lineLift
    case inj p =>
      verifyLiftOne ro 49 (lineWord p) LiftRel.line p lineWord StockReadyAll.lineLift
    all_goals simp [decoded,objectModel,recipes,routeModel,inspectNode,lineWord,StockReadyAll.lineLift]
  · intro C m v e
    subst w
    cases v
    case neutral q =>
      verifyLiftOne ro 58 (readWord q) LiftRel.read q cellWord Cell.lift
    case clos g =>
      verifyLiftOne ro 59 (captureOf W g) LiftRel.capture g cellWord Cell.lift
    case pair u v =>
      verifyLiftTwo ro 60 (cellWord W u) LiftRel.cell u (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case split g =>
      verifyLiftOne ro 61 (captureOf W g) LiftRel.capture g cellWord Cell.lift
    case family g =>
      verifyLiftOne ro 62 (captureOf W g) LiftRel.capture g cellWord Cell.lift
    case deny v =>
      verifyLiftOne ro 63 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case affirm v =>
      verifyLiftOne ro 64 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case negOut v =>
      verifyLiftOne ro 65 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case posOut v =>
      verifyLiftOne ro 66 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case specOut v =>
      verifyLiftOne ro 67 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case request v =>
      verifyLiftOne ro 68 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case line d =>
      verifyLiftOne ro 69 (lineWord d) LiftRel.line d cellWord Cell.lift
    case takeLine j =>
      verifyLiftOne ro 70 (kontWord W j) LiftRel.kont j cellWord Cell.lift
    case castP v =>
      verifyLiftOne ro 72 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    case castN v =>
      verifyLiftOne ro 73 (cellWord W v) LiftRel.cell v cellWord Cell.lift
    all_goals simp [decoded,objectModel,recipes,routeModel,inspectNode,cellWord,Cell.lift]
  · intro C a b j e
    subst w
    cases j
    case use v =>
      verifyLiftOne ro 74 (cellWord W v) LiftRel.cell v kontWord Kont.lift
    case sym j =>
      verifyLiftOne ro 76 (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case succ j =>
      verifyLiftOne ro 77 (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case inj j =>
      verifyLiftOne ro 78 (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case transL g j d =>
      verifyLiftTwo ro 79 (captureOf W g) LiftRel.capture g (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case addL d g j =>
      verifyLiftTwo ro 81 (captureOf W g) LiftRel.capture g (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case mulL d g j =>
      verifyLiftTwo ro 83 (captureOf W g) LiftRel.capture g (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case transR d j =>
      verifyLiftTwo ro 80 (lineWord d) LiftRel.line d (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case addR d j =>
      verifyLiftTwo ro 82 (lineWord d) LiftRel.line d (kontWord W j) LiftRel.kont j kontWord Kont.lift
    case mulR d j =>
      verifyLiftTwo ro 84 (lineWord d) LiftRel.line d (kontWord W j) LiftRel.kont j kontWord Kont.lift
    all_goals simp [decoded,objectModel,recipes,routeModel,inspectNode,kontWord,Kont.lift]
  · intro C F g e
    subst w
    have h := (ro (vec (envWords W g)) (inNodeStrict 57 _ _ (by simp))).env g rfl
    simp only [captureWord] at h
    simp [decoded,objectModel,recipes,routeModel,inspectNode,captureWord,h]
  · intro C F g e
    subst w
    cases g
    case nil => simp [decoded,envModel,vec,envWords,Env.lift]
    case cons v g =>
      let a := cellWord W v
      let t := vec (envWords W g)
      have h := (ro a (Nat.lt_succ_of_le (leEncodeLeft a t))).cell v rfl
      have j := (ro t (Nat.lt_succ_of_le (leEncodeRight a t))).env g rfl
      change (decode (encode _ (envModel (encode a t+1) tab))).2 =
        encode (cellWord W (v.lift bump)) (vec (envWords W (g.lift bump)))+1
      rw [decoded,envModel,ite_eq_right (by omega),Nat.add_sub_cancel,decoded]
      change (decode (inspectWord tab (encode a t+1-(a+1)))).1 = _ at h
      change (decode (inspectWord tab (encode a t+1-(t+1)))).2 = _ at j
      dsimp only
      rw [h,j]

def liftPR : PR 1 := appendPR liftStep

theorem exactCell {R : Root} {k : Nat} {C : Frame} {m : Signed}
    (W : ArenaWords R k) (bump : Row) (v : Cell (Code R k) k C m) :
    (decode (Aperture.Code.unary liftPR (cellWord W v))).1 = cellWord W (v.lift bump) :=
  (courseCorrect liftStep (LiftRel W bump) (localExact W bump) (cellWord W v)).cell v rfl

theorem exactVector {R : Root} {k : Nat} {C F : Frame}
    (W : ArenaWords R k) (bump : Row) (g : Env (Code R k) k C F) :
    (decode (Aperture.Code.unary liftPR (vec (envWords W g)))).2 = vec (envWords W (g.lift bump)) :=
  (courseCorrect liftStep (LiftRel W bump) (localExact W bump) (vec (envWords W g))).env g rfl

#print axioms exactCell
#print axioms exactVector
end StockIndexedUnifiedPRRawLift
