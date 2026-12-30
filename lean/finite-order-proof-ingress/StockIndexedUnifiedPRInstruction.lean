import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceArena
import StockIndexedUnifiedPRRawThin
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPlug
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawLift

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRInstruction
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyUnifiedCommand (Instr Cmd exec)
open StockLazyUnifiedFront (Code next revealHead)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (badRoof)
open StockLazyShellLocal (Handle)
open StockIndexedUnifiedPRScaffold (vec nodeCode valuePR)
open StockIndexedUnifiedPRPaint (termWord pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTableAt (run3)
open StockIndexedUnifiedPRRawThin (rawLensPR lensFromWord)
open StockIndexedUnifiedPRRawPlug (plugPR plugFromWord)
open StockIndexedUnifiedPRRawLift (nodePR nodeRun)
open StockIndexedUnifiedPRSourceArena (instrWord)
open StockIndexedUnifiedFiniteWords

def newCap {n : Nat} (cap role sign cell : PR n) : PR n :=
  node2 57 (pushPR (node2 19 role sign) (field cap 1)) (pushPR cell (field cap 2))

def capNew (cap role sign value : Nat) : Nat :=
  nodeCode 57 [encode (nodeCode 19 [role,sign]) (inspectWord cap 1)+1,encode value (inspectWord cap 2)+1]

theorem newCapRun {n : Nat} (cap r a p : PR n) (args : Fin n → Nat) :
    (newCap cap r a p).eval args = capNew (cap.eval args) (r.eval args) (a.eval args) (p.eval args) := by
  simp only [newCap,capNew,node2Exact,fieldRun,runPush]

def lexical {n : Nat} (cap read : PR n) : PR n :=
  valuePR (field read 1) (field cap 2)

theorem lexicalRun {n : Nat} (cap read : PR n) (args : Fin n → Nat) :
    (lexical cap read).eval args =
      inspectWord (inspectWord (cap.eval args) 2) (inspectWord (read.eval args) 1) := by
  rw [lexical,valueRun,fieldRun,fieldRun]

theorem lexicalExact {R : Root} {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (W : ArenaWords R k) (g : Env (Code R k) k C F) (p : Read F r m) :
    inspectWord (vec (envWords W g)) p.slot = cellWord W (g.read p) := by
  rw [inspectVec,envWordsExact,StockIndexedUnifiedPRThin.selectedWord (cellWord W) g p]
  rfl

def runInstrWith (lens plugger : PR 2) : PR 3 :=
  let C := PR.proj 0
  let G := PR.proj 1
  let i := PR.proj 2
  let f := field i
  let L := lexical G
  let prep := fun K g => node3 85 C K g
  let play := fun p q a => quad 86 C p q (unary 54 a)
  let arith := fun d j => quad 87 C d G j
  let addSlot := fun K role sign v => prep K (newCap G role sign v)
  let clos := fun a r K => quad 59 a r K G
  let pos := unary 17
  let neg := unary 18
  let plug := fun a w => two plugger (pair a .zero) w
  let G' := two lens (f 1) (field G 2)
  let thin := prep (f 2) (node2 57 (one first G') (one second G'))
  let cut := addSlot (f 5) (f 3) (pos (f 1)) (clos (f 1) (f 2) (f 4))
  let andT := play (L (f 5)) (nodePR 61 [f 1,f 2,f 3,f 4,f 6,G]) (node2 11 (f 1) (f 2))
  let andF := play (node2 60 (clos (f 1) (f 3) (f 6)) (clos (f 2) (f 4) (f 7))) (L (f 5)) (node2 11 (f 1) (f 2))
  let fresh := play (nodePR 62 [f 1,f 3,f 2,f 4,f 6,G]) (L (f 5)) (node2 12 (f 1) (f 2))
  let notT := addSlot (f 4) (f 2) (neg (f 1)) (unary 65 (L (f 3)))
  let notF := addSlot (f 4) (f 2) (pos (f 1)) (unary 66 (L (f 3)))
  let inside := plug (f 2) (f 3)
  let allT := addSlot (f 6) (f 4) (pos inside) (quad 67 (f 1) (f 2) (f 3) (L (f 5)))
  let beta := node2 55 (node2 9 (node2 6 (f 1) (f 2)) (f 3)) (unary 54 inside)
  let betaT := addSlot (f 6) (f 4) (pos inside) (node2 72 beta (L (f 5)))
  let betaF := addSlot (f 6) (f 4) (neg inside) (node2 73 beta (L (f 5)))
  let bot := play (L (f 1)) (nodePR 71 []) (constant (termWord E.bot))
  let ident := play (L (f 2)) (L (f 3)) (f 1)
  let clash := arith (f 1) (unary 74 (L (f 2)))
  let impossible := arith (f 2) (unary 75 (f 1))
  matchTag i 140 thin
    (matchTag i 141 cut
    (matchTag i 142 andT
    (matchTag i 143 andF
    (matchTag i 144 fresh
    (matchTag i 145 notT
    (matchTag i 146 notF
    (matchTag i 147 allT
    (matchTag i 148 betaT
    (matchTag i 149 betaF
    (matchTag i 150 bot
    (matchTag i 151 ident
    (matchTag i 152 clash
    (matchTag i 153 impossible .zero)))))))))))))

def modelWith (lens plugger : PR 2) (C G i : Nat) : Nat :=
  let f := inspectWord i
  let L := fun r => inspectWord (inspectWord G 2) (inspectWord r 1)
  let prep := fun K g => nodeCode 85 [C,K,g]
  let play := fun p q a => nodeCode 86 [C,p,q,nodeCode 54 [a]]
  let arith := fun d j => nodeCode 87 [C,d,G,j]
  let addSlot := fun K role sign v => prep K (capNew G role sign v)
  let clos := fun a r K => nodeCode 59 [a,r,K,G]
  let pos := fun e => nodeCode 17 [e]
  let neg := fun e => nodeCode 18 [e]
  let G' := decode (test lens (f 1) (inspectWord G 2))
  let thin := prep (f 2) (nodeCode 57 [G'.1,G'.2])
  let cut := addSlot (f 5) (f 3) (pos (f 1)) (clos (f 1) (f 2) (f 4))
  let andT := play (L (f 5)) (nodeCode 61 [f 1,f 2,f 3,f 4,f 6,G]) (nodeCode 11 [f 1,f 2])
  let andF := play (nodeCode 60 [clos (f 1) (f 3) (f 6),clos (f 2) (f 4) (f 7)]) (L (f 5)) (nodeCode 11 [f 1,f 2])
  let fresh := play (nodeCode 62 [f 1,f 3,f 2,f 4,f 6,G]) (L (f 5)) (nodeCode 12 [f 1,f 2])
  let notT := addSlot (f 4) (f 2) (neg (f 1)) (nodeCode 65 [L (f 3)])
  let notF := addSlot (f 4) (f 2) (pos (f 1)) (nodeCode 66 [L (f 3)])
  let inside := test plugger (encode (f 2) 0) (f 3)
  let allT := addSlot (f 6) (f 4) (pos inside) (nodeCode 67 [f 1,f 2,f 3,L (f 5)])
  let beta := nodeCode 55 [nodeCode 9 [nodeCode 6 [f 1,f 2],f 3],nodeCode 54 [inside]]
  let betaT := addSlot (f 6) (f 4) (pos inside) (nodeCode 72 [beta,L (f 5)])
  let betaF := addSlot (f 6) (f 4) (neg inside) (nodeCode 73 [beta,L (f 5)])
  let bot := play (L (f 1)) (nodeCode 71 []) (termWord .bot)
  let ident := play (L (f 2)) (L (f 3)) (f 1)
  let clash := arith (f 1) (nodeCode 74 [L (f 2)])
  let impossible := arith (f 2) (nodeCode 75 [f 1])
  if f 0 = 140 then thin
  else if f 0 = 141 then cut
  else if f 0 = 142 then andT
  else if f 0 = 143 then andF
  else if f 0 = 144 then fresh
  else if f 0 = 145 then notT
  else if f 0 = 146 then notF
  else if f 0 = 147 then allT
  else if f 0 = 148 then betaT
  else if f 0 = 149 then betaF
  else if f 0 = 150 then bot
  else if f 0 = 151 then ident
  else if f 0 = 152 then clash
  else if f 0 = 153 then impossible
  else 0


theorem runWithEval (lens plugger : PR 2) (C G i : Nat) :
    run3 (runInstrWith lens plugger) C G i = modelWith lens plugger C G i := by
  unfold run3 runInstrWith modelWith
  simp only [matchTagRun,nodeRun,quadExact,node3Exact,node2Exact,unaryExact,fieldRun,newCapRun,
    lexicalRun,runOne,runTwo,runFirst,runSecond,runPair,constantExact,PR.eval,cons,Fin.cases_zero,List.map_cons,List.map_nil,
    Aperture.Bridge.test]
  try rfl

def runInstrPR : PR 3 := runInstrWith rawLensPR plugPR
def model := modelWith rawLensPR plugPR

theorem runInstrEval (C G i : Nat) : run3 runInstrPR C G i = model C G i :=
  runWithEval rawLensPR plugPR C G i

theorem capExact {R : Root} {k : Nat} {C F : Frame} {m : Signed} (W : ArenaWords R k)
    (r : Role) (g : Env (Code R k) k C F) (p : Cell (Code R k) k C m) :
    capNew (captureWord F (envWords W g)) (roleWord r) (signWord m) (cellWord W p) =
      captureWord (⟨r,m⟩::F) (envWords W (Env.cons (r:=⟨r,m⟩) p g)) := by
  simp [capNew,captureWord,inspectNode,frameWord,rowWord,signWord,envWords,vec]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem instructionExact {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k)
    (i : Instr (Code R k) k F) (g : Env (Code R k) k C F) :
    run3 runInstrPR (frameWord C) (captureWord F (envWords W g)) (instrWord W i) =
      commandWord W (exec i g) := by
  rw [runInstrEval]
  cases i <;>
    simp [model,modelWith,instrWord,exec,commandWord,cellWord,zigWord,kontWord,termWord,StockReadyMath.betaSeed,
      inspectNode,capNew,frameWord,rowWord,captureWord,envWords,readWord,signWord,
      lexicalExact,lensFromWord,plugFromWord,decoded,vec]

theorem exactRuleStep {R : Root} {k : Nat} (hk : 1 < k) {C F : Frame}
    (W : ArenaWords R k) (control : Code R k F) (g : Env (Code R k) k C F)
    (old : badRoof (bracket C) = true) (i : Instr (Code R k) k F)
    (head : revealHead hk control = .rule i) :
    (tryStep hk (⟨C,.exec control g,old⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (run3 runInstrPR (frameWord C) (captureWord F (envWords W g)) (instrWord W i)) := by
  rw [instructionExact]
  exact StockIndexedUnifiedPRModal.actualGo hk W _ _ old (by simp [next,head])

#print axioms instructionExact
#print axioms exactRuleStep
end StockIndexedUnifiedPRInstruction
