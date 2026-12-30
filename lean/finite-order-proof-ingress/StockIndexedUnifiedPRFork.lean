import SourceProofTransport.Indexed.StockIndexedUnifiedPRLift
import StockIndexedUnifiedPRModal

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRFork
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockReadyMath (Zig rootBeta)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay
open StockLazyUnifiedFront (Code next)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (bad badRoof)
open StockIndexedUnifiedPRScaffold (nodeCode vec)
open StockIndexedUnifiedPRPaint (termWord pushPR runPush)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRLift (cellData prepareSize prepared computedCellLift)
open StockIndexedUnifiedFiniteWords
  (ArenaWords frameWord roleWord rowWord signWord readWord cellWord commandWord zigWord)

def armPacket {R : Root} {k : Nat} {C : Frame} {a : E}
    (W : ArenaWords R k) (r : Role) (p : Cell (Code R k) k C (pos a)) : Nat :=
  let lift := cellData W p
  nodeCode 116 [roleWord r,termWord a,prepareSize lift,prepared lift]

def runLift {n : Nat} (fuel tape : PR n) : PR n :=
  .comp StockIndexedUnifiedPRLift.execute (Fin.cases fuel (Fin.cases tape (fun _ => .zero)))

theorem runLiftExact {n : Nat} (fuel tape : PR n) (v : Fin n → Nat) :
    (runLift fuel tape).eval v = StockIndexedUnifiedPRLift.run (fuel.eval v) (tape.eval v) 0 := by
  unfold runLift StockIndexedUnifiedPRLift.run
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro a
  exact Fin.cases rfl (fun w => Fin.elim0 w) a

def arm {n : Nat} (C p : PR n) : PR n :=
  let r := field p 1
  let a := field p 2
  let sign := unary 18 a
  let row := node2 19 r sign
  let pick := unary 58 (node3 20 .zero r sign)
  quad 86 (pushPR row C) (field (runLift (field p 3) (field p 4)) 0) pick (unary 54 a)

theorem armRun {n : Nat} (C p : PR n) (args : Fin n → Nat) :
    (arm C p).eval args =
      let f := inspectWord (p.eval args)
      let role := f 1
      let a := f 2
      let sign := nodeCode 18 [a]
      let row := nodeCode 19 [role,sign]
      let lifted := StockIndexedUnifiedPRLift.run (f 3) (f 4) 0
      nodeCode 86 [encode row (C.eval args)+1,inspectWord lifted 0,
        nodeCode 58 [nodeCode 20 [0,role,sign]], nodeCode 54 [a]] := by
  simp only [arm,quadExact,node3Exact,node2Exact,unaryExact,runPush,runLiftExact,fieldRun,PR.eval]

theorem inspectSingle (x : Nat) : inspectWord (encode x 0 + 1) 0 = x := by
  change inspectWord (vec [x]) 0 = x
  rw [inspectVec]
  rfl

theorem armExact {R : Root} {k n : Nat} {C : Frame} {a : E}
    (W : ArenaWords R k) (r : Role) (p : Cell (Code R k) k C (pos a))
    (old packet : PR n) (args : Fin n → Nat) (ambient : old.eval args = frameWord C)
    (canon : packet.eval args = armPacket W r p) :
    (arm old packet).eval args =
      commandWord W (.play (p.lift ⟨r,neg a⟩) (.neutral (r:=r) ⟨0,rfl⟩) (.nil a)) := by
  simp [armRun,ambient,canon,armPacket,inspectNode,inspectSingle,computedCellLift W p ⟨r,neg a⟩,
    commandWord,cellWord,readWord,zigWord,frameWord,rowWord,signWord,vec]

def forkPR : PR 4 := chooseZero (.proj 1) (arm (.proj 0) (.proj 2)) (arm (.proj 0) (.proj 3))

theorem selectedForkOpcode {R : Root} {k : Nat} (hk : 1 < k) {C : Frame} {a b : E} {r : Role}
    (W : ArenaWords R k) (x : Cmd (Code R k) k C) (l m : Role)
    (focus : Read C r (neg (.conj a b))) (u : Cell (Code R k) k C (pos a))
    (v : Cell (Code R k) k C (pos b)) (old : badRoof (bracket C) = true)
    (step : next hk x = .act (.andF a b l m focus
      (.play (u.lift ⟨l,neg a⟩) (.neutral ⟨0,rfl⟩) (.nil a))
      (.play (v.lift ⟨m,neg b⟩) (.neutral ⟨0,rfl⟩) (.nil b)))) :
    (tryStep hk (⟨C,x,old⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (StockIndexedUnifiedPRScaffold.run4 forkPR (frameWord C) (bad b).toNat
        (armPacket W l u) (armPacket W m v)) := by
  let args := cons (frameWord C) (cons (bad b).toNat (cons (armPacket W l u)
    (cons (armPacket W m v) Fin.elim0)))
  have left := armExact W l u (PR.proj (0 : Fin 4)) (.proj 2) args rfl rfl
  have right := armExact W m v (PR.proj (0 : Fin 4)) (.proj 3) args rfl rfl
  change _ = some (forkPR.eval args)
  rw [forkPR,runChoose,left,right,show (PR.proj (1 : Fin 4)).eval args = (bad b).toNat from rfl]
  unfold tryStep
  split
  · rename_i a eq
    have same := StockLazyUnifiedFront.Result.act.inj (eq.symm.trans step)
    cases same
    dsimp only [Action.badSuccessor,Option.map]
    by_cases pick : bad b = true
    · rw [dite_eq_left pick]
      simp [pick]
    · rw [dite_eq_right pick]
      have no : bad b = false := Bool.eq_false_iff.mpr pick
      simp [no]
  all_goals
    rename_i observed
    rw [step] at observed
    contradiction

#print axioms armExact
#print axioms selectedForkOpcode
end StockIndexedUnifiedPRFork
