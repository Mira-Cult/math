import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRLift
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockIndexedCutTree.Full (ILine)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyUnifiedFront (Code)
open StockIndexedUnifiedPRScaffold (nodeCode vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords

/-- An exact structural descriptor, before producing the new word.
A moved occurrence has a distinguished slot instruction; opaque source
refs, roles, captured lexical frames and unaffected payloads stay literal. -/
inductive Data where
  | literal (n : Nat)
  | liftSlot (old : Nat)
  | push (x tail : Data)

def Data.node (tag : Nat) (xs : List Data) : Data :=
  .push (.literal tag) (xs.foldr .push (.literal 0))

def Data.word : Data → Nat
  | .literal n => n
  | .liftSlot i => i+1
  | .push x t => encode x.word t.word + 1

theorem nodeWord (tag : Nat) (ds : List Data) :
    (Data.node tag ds).word = nodeCode tag (ds.map Data.word) := by
  have e : ∀ es : List Data, (es.foldr Data.push (.literal 0)).word = vec (es.map Data.word) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a t ih =>
      change encode a.word (t.foldr Data.push (.literal 0)).word + 1 =
        encode a.word (vec (t.map Data.word)) + 1
      rw [ih]
  change encode tag (ds.foldr Data.push (.literal 0)).word + 1 =
    encode tag (vec (ds.map Data.word)) + 1
  rw [e]

def readData {F : Frame} {r : Role} {m : Signed} (p : Read F r m) : Data :=
  .node 20 [.liftSlot p.slot,.literal (roleWord r),.literal (signWord m)]

theorem readExact {C : Frame} {r : Role} {m : Signed} (p : Read C r m) (atTop : Row) :
    (readData p).word = readWord (StockReadyMath.liftRead p atTop) := by
  cases p
  rfl

def lineData {k : Nat} {C : Frame} {x y : E} : ILine k C x y → Data
  | .hyp x y p => .node 42 [.literal (termWord x),.literal (termWord y),readData p]
  | .sym p => .node 44 [lineData p]
  | .trans p q => .node 45 [lineData p,lineData q]
  | .succ p => .node 46 [lineData p]
  | .add p q => .node 47 [lineData p,lineData q]
  | .mul p q => .node 48 [lineData p,lineData q]
  | .inj x y p => .node 49 [.literal (termWord x),.literal (termWord y),lineData p]
  | d => .literal (lineWord d)
termination_by structural d => d

set_option linter.unusedSimpArgs false in
theorem lineExact {k : Nat} {C : Frame} {x y : E} (d : ILine k C x y) (b : Row) :
    (lineData d).word = lineWord (StockReadyAll.lineLift d b) := by
  induction d with
  | hyp x y p =>
    simp [lineData,nodeWord,Data.word,readExact p b,lineWord,StockReadyAll.lineLift]
  | _ =>
    simp_all [lineData,nodeWord,Data.word,lineWord,StockReadyAll.lineLift]

def Data.capture (F : Frame) (g : Data) : Data := .node 57 [.literal (frameWord F),g]

mutual
def cellData {R : Root} {k : Nat} {C : Frame} {m : Signed} (W : ArenaWords R k) :
    Cell (Code R k) k C m → Data
  | .neutral p => .node 58 [readData p]
  | .clos (a:=a) (F:=F) (r:=r) p g =>
      .node 59 [.literal (termWord a),.literal (roleWord r),.literal (codeWord W p),Data.capture F (envData W g)]
  | .pair p q => .node 60 [cellData W p,cellData W q]
  | .split (a:=a) (b:=b) (F:=F) (l:=l) (r:=r) p g =>
      .node 61 [.literal (termWord a),.literal (termWord b),.literal (roleWord l),.literal (roleWord r),
        .literal (codeWord W p),Data.capture F (envData W g)]
  | .family (s:=s) (n:=n) (a:=a) (F:=F) (r:=r) _ _ p g =>
      .node 62 [.literal s,.literal n,.literal (termWord a),.literal (roleWord r),.literal (codeWord W p),
        Data.capture F (envData W g)]
  | .deny p => .node 63 [cellData W p]
  | .affirm p => .node 64 [cellData W p]
  | .negOut p => .node 65 [cellData W p]
  | .posOut p => .node 66 [cellData W p]
  | .specOut (s:=s) (a:=a) t _ p => .node 67 [.literal s,.literal (termWord a),.literal (termWord t),cellData W p]
  | .request (s:=s) (a:=a) t _ p => .node 68 [.literal s,.literal (termWord a),.literal (termWord t),cellData W p]
  | .line p => .node 69 [lineData p]
  | .takeLine j => .node 70 [kontData W j]
  | .stop => .node 71 []
  | .castP z p => .node 72 [.literal (zigWord z),cellData W p]
  | .castN z p => .node 73 [.literal (zigWord z),cellData W p]
termination_by structural p => p

def envData {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k) :
    Env (Code R k) k C F → Data
  | .nil => .literal 0
  | .cons v t => .push (cellData W v) (envData W t)
termination_by structural g => g

def kontData {R : Root} {k : Nat} {C : Frame} {x y : E} (W : ArenaWords R k) :
    Kont (Code R k) k C x y → Data
  | .use p => .node 74 [cellData W p]
  | .refute x => .node 75 [.literal (termWord x)]
  | .sym j => .node 76 [kontData W j]
  | .succ j => .node 77 [kontData W j]
  | .inj j => .node 78 [kontData W j]
  | .transL (F:=F) d g j => .node 79 [.literal (lineWord d),Data.capture F (envData W g),kontData W j]
  | .transR d j => .node 80 [lineData d,kontData W j]
  | .addL (F:=F) d g j => .node 81 [.literal (lineWord d),Data.capture F (envData W g),kontData W j]
  | .addR d j => .node 82 [lineData d,kontData W j]
  | .mulL (F:=F) d g j => .node 83 [.literal (lineWord d),Data.capture F (envData W g),kontData W j]
  | .mulR d j => .node 84 [lineData d,kontData W j]
termination_by structural j => j
end

set_option linter.unusedSimpArgs false in
mutual
theorem cellExact {R : Root} {k : Nat} {C : Frame} {m : Signed} (W : ArenaWords R k)
    (p : Cell (Code R k) k C m) (b : Row) :
    (cellData W p).word = cellWord W (p.lift b) :=
  match p with
  | .neutral q => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,readExact q b]
  | .clos _ g => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,envExact W g b]
  | .split _ g => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,envExact W g b]
  | .family _ _ _ g => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,envExact W g b]
  | .pair u v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W u b,cellExact W v b]
  | .line d => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,lineExact d b]
  | .takeLine j => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,kontExact W j b]
  | .deny v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .affirm v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .negOut v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .posOut v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .specOut _ _ v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .request _ _ v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .castP _ v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .castN _ v => by simp [cellData,Cell.lift,cellWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W v b]
  | .stop => rfl
termination_by structural p

theorem envExact {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k)
    (g : Env (Code R k) k C F) (b : Row) :
    (envData W g).word = vec (envWords W (g.lift b)) :=
  match g with
  | .nil => rfl
  | .cons v g => by simp [envData,Env.lift,envWords,Data.word,vec,cellExact W v b,envExact W g b]
termination_by structural g

theorem kontExact {R : Root} {k : Nat} {C : Frame} {x y : E} (W : ArenaWords R k)
    (j : Kont (Code R k) k C x y) (b : Row) :
    (kontData W j).word = kontWord W (j.lift b) :=
  match j with
  | .use q => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,cellExact W q b]
  | .sym j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,kontExact W j b]
  | .succ j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,kontExact W j b]
  | .inj j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,kontExact W j b]
  | .transL _ g j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,envExact W g b,kontExact W j b]
  | .addL _ g j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,envExact W g b,kontExact W j b]
  | .mulL _ g j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,envExact W g b,kontExact W j b]
  | .transR d j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,lineExact d b,kontExact W j b]
  | .addR d j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,lineExact d b,kontExact W j b]
  | .mulR d j => by simp [kontData,Kont.lift,kontWord,nodeWord,Data.word,Data.capture,captureWord,lineExact d b,kontExact W j b]
  | .refute _ => rfl
termination_by structural j
end

open StockIndexedUnifiedPRScaffold (valuePR valueExact tailPR tailVec)
open StockIndexedUnifiedPRPaint (runPush pushPR)
open StockIndexedUnifiedPRScope (run5)

inductive Op where
  | literal (n : Nat)
  | bump (i : Nat)
  | push

def Op.word : Op → Nat
  | .literal n => encode 0 n
  | .bump i => encode 1 i
  | .push => encode 2 0

def Op.act : Op → List Nat → List Nat
  | .literal n, t => n::t
  | .bump i, t => (i+1)::t
  | .push, y::x::t => (encode x y + 1) :: t
  | .push, t => t

def tape : Data → List Op
  | .literal n => [.literal n]
  | .liftSlot i => [.bump i]
  | .push x y => tape x ++ tape y ++ [.push]

def interpret (p : List Op) (s : List Nat) : List Nat := p.foldl (fun t o => o.act t) s

theorem tapeCorrect (d : Data) (s : List Nat) : interpret (tape d) s = d.word::s := by
  induction d generalizing s with
  | literal => rfl
  | liftSlot => rfl
  | push x y hx hy =>
    unfold interpret at hx hy ⊢
    rw [tape,List.foldl_append,List.foldl_append,hx,hy]
    rfl

def atom {n : Nat} (o s : PR n) : PR n :=
  let key := one first o
  let value := one second o
  let pop := one tailPR s
  chooseZero key (pushPR value s)
    (eqIf key (inc .zero) (pushPR (inc value) s)
      (chooseZero pop s (pushPR (pushPR (field s 1) (field s 0)) (one tailPR pop))))

set_option linter.unusedSimpArgs false in
theorem atomExact {n : Nat} (o : Op) (s : List Nat) (w v : PR n) (args : Fin n → Nat)
    (hw : w.eval args = o.word) (hv : v.eval args = vec s) :
    (atom w v).eval args = vec (o.act s) := by
  cases o with
  | literal z =>
    simp [atom,runOne,runFirst,runSecond,runChoose,hw,hv,Op.word,decoded,Op.act,runPush,vec]
  | bump z =>
    simp [atom,runOne,runFirst,runSecond,runChoose,runEq,runInc,PR.eval,hw,hv,Op.word,decoded,Op.act,runPush,vec]
  | push =>
    have popExact : (one tailPR v).eval args = vec (s.drop 1) := by rw [runOne,hv,tailVec]
    have restExact : (one tailPR (one tailPR v)).eval args = vec (s.drop 2) := by
      rw [runOne,popExact,tailVec,List.drop_drop]
    have topExact : (field v 0).eval args = (s[0]?).getD 0 := by rw [fieldRun,hv,inspectVec]
    have nextExact : (field v 1).eval args = (s[1]?).getD 0 := by rw [fieldRun,hv,inspectVec]
    have tagExact : (one first w).eval args = 2 := by rw [runOne,runFirst,hw,Op.word,decoded]
    unfold atom
    rw [runChoose,tagExact,ite_eq_right (by decide),runEq,tagExact,show (inc (.zero : PR n)).eval args = 1 from rfl,
      ite_eq_right (by decide : 2 ≠ 1),
      runChoose,popExact]
    cases s with
    | nil => rw [ite_eq_left (show vec (([] : List Nat).drop 1) = 0 from rfl),hv]; rfl
    | cons y s =>
      cases s with
      | nil => rw [ite_eq_left (show vec ([y].drop 1) = 0 from rfl),hv]; rfl
      | cons x t =>
        rw [ite_eq_right (by change encode x (vec t)+1 ≠ 0; omega),runPush,runPush,restExact,topExact,nextExact]
        rfl

def execute : PR 3 := .recN (.proj 1)
  (atom (valuePR (.proj 1) (.proj 2)) (.proj 0))

def run (fuel prog stack : Nat) : Nat := execute.eval (cons fuel (cons prog (cons stack Fin.elim0)))

theorem executePrefix (program : List Op) (stack : List Nat) (i : Nat) (room : i ≤ program.length) :
    run i (vec (program.map Op.word)) (vec stack) =
      vec (interpret (program.take i) stack) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have inRange : i < program.length := by omega
    let code := vec (program.map Op.word)
    let start := vec stack
    let args := cons (run i code start) (cons i (cons code (cons start Fin.elim0)))
    change (atom (valuePR (.proj 1) (.proj 2)) (.proj 0)).eval args = _
    have key : (valuePR (.proj 1) (.proj 2)).eval args = program[i].word := by
      rw [valueExact _ _ _ (program.map Op.word) rfl]
      change ((program.map Op.word)[i]?).getD 0 = _
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange]
      rfl
    have val : (PR.proj (0 : Fin 4)).eval args = vec (interpret (program.take i) stack) := ih (by omega)
    rw [atomExact program[i] (interpret (program.take i) stack) _ _ _ key val]
    rw [List.take_succ_eq_append_getElem inRange]
    unfold interpret
    rw [List.foldl_append]
    rfl

def prepared (d : Data) : Nat := vec ((tape d).map Op.word)
def prepareSize (d : Data) : Nat := (tape d).length

theorem runWord (d : Data) : run (prepareSize d) (prepared d) 0 = vec [d.word] := by
  rw [prepareSize,prepared,show (0 : Nat) = vec [] from rfl,
    executePrefix _ _ _ (Nat.le_refl _),List.take_length,tapeCorrect]

theorem computedCellLift {R : Root} {k : Nat} {C : Frame} {m : Signed}
    (W : ArenaWords R k) (p : Cell (Code R k) k C m) (b : Row) :
    run (prepareSize (cellData W p)) (prepared (cellData W p)) 0 = vec [cellWord W (p.lift b)] := by
  rw [runWord,cellExact W p b]

#print axioms computedCellLift
#print axioms cellExact
#print axioms envExact
#print axioms kontExact
end StockIndexedUnifiedPRLift
