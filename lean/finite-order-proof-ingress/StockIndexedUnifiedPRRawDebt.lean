import StockIndexedUnifiedPRRawLineDebt

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawDebt
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedFront (Code)
open StockLazyUnifiedAdminDebt (cell env kont play command)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRRawLineDebt (lineDebtPR lineDebtExact)
open StockIndexedUnifiedFiniteWords (ArenaWords lineWord cellWord envWords kontWord commandWord
  captureWord frameWord)

def sum {n : Nat} (x y : PR n) : PR n := two plus y x

theorem sumRun {n : Nat} (x y : PR n) (args : Fin n → Nat) :
    (sum x y).eval args = x.eval args+y.eval args := by rw [sum,runTwo,runPlus]

def objStep {n : Nat} (w tab : PR n) : PR n :=
  let O := fun i => one first (priorPR w (field w i) tab)
  let V := fun i => one second (priorPR w (field w i) tab)
  matchTag w 57 (V 2)
    (matchTag w 60 (inc (sum (O 1) (O 2)))
    (matchTag w 63 (inc (O 1))
    (matchTag w 64 (inc (O 1))
    (matchTag w 65 (inc (inc (O 1)))
    (matchTag w 66 (inc (inc (O 1)))
    (matchTag w 67 (inc (inc (O 4)))
    (matchTag w 68 (inc (O 4))
    (matchTag w 70 (inc (O 1))
    (matchTag w 72 (O 2)
    (matchTag w 73 (O 2)
    (matchTag w 74 (inc (O 1))
    (matchTag w 75 (constant 1)
    (matchTag w 76 (inc (O 1))
    (matchTag w 77 (inc (O 1))
    (matchTag w 78 (inc (O 1))
    (matchTag w 79 (inc (inc (sum (two lineDebtPR (field w 1) (O 2)) (O 3))))
    (matchTag w 80 (inc (O 2))
    (matchTag w 81 (inc (inc (sum (two lineDebtPR (field w 1) (O 2)) (O 3))))
    (matchTag w 82 (inc (O 2))
    (matchTag w 83 (inc (inc (sum (two lineDebtPR (field w 1) (O 2)) (O 3))))
    (matchTag w 84 (inc (O 2))
    (.zero))))))))))))))))))))))

def objModel (w tab : Nat) : Nat :=
  let f := inspectWord w
  let out := fun i => decode (inspectWord tab (w-(f i+1)))
  let o := fun i => (out i).1
  let v := fun i => (out i).2
  if f 0 = 57 then v 2
  else if f 0 = 60 then o 1+o 2+1
  else if f 0 = 63 then o 1+1
  else if f 0 = 64 then o 1+1
  else if f 0 = 65 then o 1+1+1
  else if f 0 = 66 then o 1+1+1
  else if f 0 = 67 then o 4+1+1
  else if f 0 = 68 then o 4+1
  else if f 0 = 70 then o 1+1
  else if f 0 = 72 then o 2
  else if f 0 = 73 then o 2
  else if f 0 = 74 then o 1+1
  else if f 0 = 75 then 1
  else if f 0 = 76 then o 1+1
  else if f 0 = 77 then o 1+1
  else if f 0 = 78 then o 1+1
  else if f 0 = 79 then test lineDebtPR (f 1) (o 2)+o 3+1+1
  else if f 0 = 80 then o 2+1
  else if f 0 = 81 then test lineDebtPR (f 1) (o 2)+o 3+1+1
  else if f 0 = 82 then o 2+1
  else if f 0 = 83 then test lineDebtPR (f 1) (o 2)+o 3+1+1
  else if f 0 = 84 then o 2+1
  else 0

theorem objRun {n : Nat} (w t : PR n) (args : Fin n → Nat) :
    (objStep w t).eval args = objModel (w.eval args) (t.eval args) := by
  simp only [objStep,objModel,matchTagRun,runInc,runOne,runFirst,runSecond,priorEval,fieldRun,
    sumRun,runTwo,constantExact,PR.eval]

def profileStep {n : Nat} (w t : PR n) : PR n :=
  let p := one pred w
  let x := one first p
  let xs := one second p
  chooseZero w .zero (pushPR (one first (priorPR w x t)) (one second (priorPR w xs t)))

def profileModel (w t : Nat) : Nat :=
  if w = 0 then 0
  else
    let p := decode (w-1)
    encode (decode (inspectWord t (w-(p.1+1)))).1
      (decode (inspectWord t (w-(p.2+1)))).2 + 1

theorem profileRun {n : Nat} (w t : PR n) (args : Fin n → Nat) :
    (profileStep w t).eval args = profileModel (w.eval args) (t.eval args) := by
  simp [profileStep,profileModel,runChoose,runPush,priorEval,runOne,runFirst,runSecond,runPred,PR.eval]

def massStep : PR 2 := pair (objStep (.proj 0) (.proj 1)) (profileStep (.proj 0) (.proj 1))

theorem massRun (w t : Nat) :
    test massStep w t = encode (objModel w t) (profileModel w t) := by
  unfold test massStep
  rw [runPair,objRun,profileRun]
  rfl

def captureOf {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k)
    (e : Env (Code R k) k C F) : Nat := captureWord F (envWords W e)

structure MassRel {R : Root} {k : Nat} (W : ArenaWords R k) (w r : Nat) : Prop where
  cell : ∀ {C : Frame} {m : Signed} (p : Cell (Code R k) k C m),
    cellWord W p = w → (decode r).1 = cell p
  kont : ∀ {C : Frame} {x y : E} (j : Kont (Code R k) k C x y),
    kontWord W j = w → (decode r).1 = kont j
  env : ∀ {C F : Frame} (g : Env (Code R k) k C F),
    vec (envWords W g) = w → (decode r).2 = vec (env g)
  capture : ∀ {C F : Frame} (g : Env (Code R k) k C F),
    captureOf W g = w → (decode r).1 = vec (StockLazyUnifiedAdminDebt.env g)

set_option linter.unusedSimpArgs false in
theorem localExact {R : Root} {k : Nat} (W : ArenaWords R k) (w t : Nat)
    (sub : OnTable (MassRel W) w t) : MassRel W w (test massStep w t) := by
  have ro (child : Nat) (h : child < w) := sub child h
  rw [massRun]
  constructor
  · intro C m p e
    subst w
    cases p
    case pair p q =>
      have h0 := (ro (cellWord W p) (inNodeStrict 60 _ _ (by simp [captureOf]))).cell p rfl
      have h1 := (ro (cellWord W q) (inNodeStrict 60 _ _ (by simp [captureOf]))).cell q rfl
      simp only [cellWord,captureOf] at h0 h1
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0,h1]
      all_goals omega
    case deny p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 63 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case affirm p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 64 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case negOut p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 65 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case posOut p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 66 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case specOut p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 67 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case request p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 68 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case takeLine j =>
      have h0 := (ro (kontWord W j) (inNodeStrict 70 _ _ (by simp [captureOf]))).kont j rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case castP p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 72 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    case castN p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 73 _ _ (by simp [captureOf]))).cell p rfl
      simp only [cellWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,cellWord,cell,lineDebtExact,h0]
      all_goals omega
    all_goals simp [decoded,objModel,inspectNode,cellWord,cell]
  · intro C x y j e
    subst w
    cases j
    case use p =>
      have h0 := (ro (cellWord W p) (inNodeStrict 74 _ _ (by simp [captureOf]))).cell p rfl
      simp only [kontWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0]
      all_goals omega
    case sym j =>
      have h0 := (ro (kontWord W j) (inNodeStrict 76 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0]
      all_goals omega
    case succ j =>
      have h0 := (ro (kontWord W j) (inNodeStrict 77 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0]
      all_goals omega
    case inj j =>
      have h0 := (ro (kontWord W j) (inNodeStrict 78 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0]
      all_goals omega
    case transL g j d =>
      have h0 := (ro (captureOf W g) (inNodeStrict 79 _ _ (by simp [captureOf]))).capture g rfl
      have h1 := (ro (kontWord W j) (inNodeStrict 79 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0 h1
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0,h1]
      all_goals omega
    case addL d g j =>
      have h0 := (ro (captureOf W g) (inNodeStrict 81 _ _ (by simp [captureOf]))).capture g rfl
      have h1 := (ro (kontWord W j) (inNodeStrict 81 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0 h1
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0,h1]
      all_goals omega
    case mulL d g j =>
      have h0 := (ro (captureOf W g) (inNodeStrict 83 _ _ (by simp [captureOf]))).capture g rfl
      have h1 := (ro (kontWord W j) (inNodeStrict 83 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0 h1
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0,h1]
      all_goals omega
    case transR j =>
      have h0 := (ro (kontWord W j) (inNodeStrict 80 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0]
      all_goals omega
    case addR j =>
      have h0 := (ro (kontWord W j) (inNodeStrict 82 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0]
      all_goals omega
    case mulR j =>
      have h0 := (ro (kontWord W j) (inNodeStrict 84 _ _ (by simp [captureOf]))).kont j rfl
      simp only [kontWord,captureOf] at h0
      simp [decoded,objModel,inspectNode,kontWord,kont,lineDebtExact,h0]
      all_goals omega
    all_goals simp [decoded,objModel,inspectNode,kontWord,kont]
  · intro C F g e
    subst w
    cases g
    case nil => simp [decoded,profileModel,envWords,env,vec]
    case cons p g =>
      let a := cellWord W p
      let s := vec (envWords W g)
      have h := (ro a (Nat.lt_succ_of_le (leEncodeLeft a s))).cell p rfl
      have j := (ro s (Nat.lt_succ_of_le (leEncodeRight a s))).env g rfl
      change (decode (encode _ (profileModel (encode a s+1) t))).2 =
        encode (cell p) (vec (env g))+1
      rw [decoded,profileModel,ite_eq_right (by omega),Nat.add_sub_cancel,decoded]
      change (decode (inspectWord t (encode a s+1-(a+1)))).1 = _ at h
      change (decode (inspectWord t (encode a s+1-(s+1)))).2 = _ at j
      dsimp only
      rw [h,j]
  · intro C F g e
    subst w
    have h := (ro (vec (envWords W g)) (inNodeStrict 57 _ _ (by simp))).env g rfl
    simp only [captureOf,captureWord] at h
    simp [decoded,objModel,inspectNode,captureOf,captureWord,h]

def massPR : PR 1 := appendPR massStep

theorem cellMass {R : Root} {k : Nat} {C : Frame} {m : Signed} (W : ArenaWords R k)
    (v : Cell (Code R k) k C m) :
    (decode (Aperture.Code.unary massPR (cellWord W v))).1 = cell v :=
  (courseCorrect massStep (MassRel W) (localExact W) (cellWord W v)).cell v rfl

theorem kontMass {R : Root} {k : Nat} {C : Frame} {x y : E} (W : ArenaWords R k)
    (j : Kont (Code R k) k C x y) :
    (decode (Aperture.Code.unary massPR (kontWord W j))).1 = kont j :=
  (courseCorrect massStep (MassRel W) (localExact W) (kontWord W j)).kont j rfl

theorem captureMass {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k)
    (g : Env (Code R k) k C F) :
    (decode (Aperture.Code.unary massPR (captureWord F (envWords W g)))).1 = vec (env g) :=
  (courseCorrect massStep (MassRel W) (localExact W) (captureOf W g)).capture g rfl

def debtPR : PR 1 :=
  let w := PR.proj 0
  let f := field w
  let M := fun i => one first (one massPR (f i))
  matchTag w 86 (sum (M 2) (M 3))
    (matchTag w 87 (sum (two lineDebtPR (f 2) (M 3)) (M 4))
      (matchTag w 88 (M 3) .zero))

def debtModel (w : Nat) : Nat :=
  let f := inspectWord w
  let M := fun i => (decode (Aperture.Code.unary massPR (f i))).1
  if f 0 = 86 then M 2+M 3
  else if f 0 = 87 then test lineDebtPR (f 2) (M 3)+M 4
  else if f 0 = 88 then M 3
  else 0

theorem debtRun (w : Nat) : Aperture.Code.unary debtPR w = debtModel w := by
  unfold Aperture.Code.unary debtPR debtModel
  simp only [matchTagRun,sumRun,fieldRun,runOne,runFirst,runTwo,PR.eval]
  rfl

set_option linter.unusedSimpArgs false in
theorem debtExact {R : Root} {k : Nat} {C : Frame} (W : ArenaWords R k) (x : Cmd (Code R k) k C) :
    Aperture.Code.unary debtPR (commandWord W x) = command x := by
  rw [debtRun]
  cases x <;>
    simp [debtModel,commandWord,command,play,inspectNode,lineDebtExact,cellMass,kontMass,captureMass]

#print axioms debtExact
end StockIndexedUnifiedPRRawDebt
