import StockIndexedUnifiedPRRawViews
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles
import StockIndexedUnifiedPRRawBad
import StockIndexedUnifiedPRQuiet

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawPlay
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay
open StockLazyUnifiedFront (Code sourceScopes next Result)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (bad badRoof badNegative badPositive noTree)
open StockLazyUnifiedAdminDebt (enters)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRPaint (termWord pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRRawZig (zigTracePR contour extractTrace seqPR seqExact invertPR invertExact)
open StockIndexedUnifiedPRRawViews (stripPR Stored exactStrip attach attachPR attachExact zigStart)
open StockIndexedUnifiedPRRawLift (liftPR exactCell)
open StockIndexedUnifiedPRRawBad (rawBadPR badFromWord)
open StockIndexedUnifiedPRRawRoles (newRolePR run3 newRoleExact)
open StockIndexedUnifiedPRModal (modalPR)
open StockIndexedUnifiedFiniteWords (ArenaWords frameWord roleWord rowWord signWord readWord cellWord commandWord zigWord)

def node5 {n : Nat} (tag : Nat) (a b c d e : PR n) : PR n :=
  StockIndexedUnifiedPRRawLift.nodePR tag [a,b,c,d,e]

def node6 {n : Nat} (tag : Nat) (a b c d e f : PR n) : PR n :=
  StockIndexedUnifiedPRRawLift.nodePR tag [a,b,c,d,e,f]

theorem node5Run {n : Nat} (tag : Nat) (a b c d e : PR n) (args : Fin n → Nat) :
    (node5 tag a b c d e).eval args = nodeCode tag [a.eval args,b.eval args,c.eval args,d.eval args,e.eval args] := by
  rw [node5,StockIndexedUnifiedPRRawLift.nodeRun]
  rfl

theorem node6Run {n : Nat} (tag : Nat) (a b c d e f : PR n) (args : Fin n → Nat) :
    (node6 tag a b c d e f).eval args =
      nodeCode tag [a.eval args,b.eval args,c.eval args,d.eval args,e.eval args,f.eval args] := by
  rw [node6,StockIndexedUnifiedPRRawLift.nodeRun]
  rfl

def preludePR : PR 1 :=
  let f := field (PR.proj 0)
  let L := one stripPR (f 2)
  let R := one stripPR (f 3)
  let z := f 4
  let lp := attachPR (one second L) (field z 1)
  let rp := attachPR (one second R) (field (one zigTracePR z) 4)
  let all := two seqPR (two seqPR lp z) (one invertPR rp)
  node6 125 (f 1) (one first L) (one first R) (field lp 1) (field rp 1) all

def preludeModel (w : Nat) : Nat :=
  let f := inspectWord w
  let p := decode (Aperture.Code.unary stripPR (f 2))
  let q := decode (Aperture.Code.unary stripPR (f 3))
  let z := f 4
  let lp := attach p.2 (inspectWord z 1)
  let rp := attach q.2 (inspectWord (Aperture.Code.unary zigTracePR z) 4)
  let all := test seqPR (test seqPR lp z) (Aperture.Code.unary invertPR rp)
  nodeCode 125 [f 1,p.1,q.1,inspectWord lp 1,inspectWord rp 1,all]

theorem preludeRun (w : Nat) : Aperture.Code.unary preludePR w = preludeModel w := by
  unfold Aperture.Code.unary preludePR preludeModel
  simp only [node6Run,fieldRun,runOne,runTwo,runFirst,runSecond,attachExact,PR.eval]
  rfl

def headsWord {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat} (W : ArenaWords R k)
    (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b) (z : Zig rootBeta a b n) : Nat :=
  nodeCode 125 [frameWord C,cellWord W p.value,cellWord W q.value,termWord a,termWord b,zigWord z]

theorem preludeExact {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (W : ArenaWords R k) (p : Cell (Code R k) k C (pos a)) (q : Cell (Code R k) k C (neg b))
    (z : Zig rootBeta a b n) :
    Aperture.Code.unary preludePR (commandWord W (.play p q z)) =
      headsWord W (signedView p).head (signedView q).head
        (appendZig (appendZig (signedView p).path z) (reverseZig (signedView q).path)) := by
  rw [preludeRun]
  have l := exactStrip W p
  have r := exactStrip W q
  simp only [Stored] at l r
  simp [preludeModel,headsWord,commandWord,inspectNode,zigStart,extractTrace,contour,l.1,l.2,r.1,r.2,
    seqExact,invertExact]

def newRoleAt {n : Nat} (C r side : PR n) : PR n :=
  .comp newRolePR (Fin.cases C (Fin.cases r (fun _ => side)))

theorem newRoleAtRun {n : Nat} (C r side : PR n) (args : Fin n → Nat) :
    (newRoleAt C r side).eval args = run3 newRolePR (C.eval args) (r.eval args) (side.eval args) := by
  unfold newRoleAt run3
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro a
  exact Fin.cases rfl (fun x => Fin.elim0 x) a

def rawArm {n : Nat} (C r a v : PR n) : PR n :=
  let sign := unary 18 a
  let row := node2 19 r sign
  let new := unary 58 (node3 20 .zero r sign)
  quad 86 (pushPR row C) (one first (one liftPR v)) new (unary 54 a)

def armModel (C r a v : Nat) : Nat :=
  let sign := nodeCode 18 [a]
  let row := nodeCode 19 [r,sign]
  let new := nodeCode 58 [nodeCode 20 [0,r,sign]]
  nodeCode 86 [encode row C+1,(decode (Aperture.Code.unary liftPR v)).1,new,nodeCode 54 [a]]

theorem rawArmRun {n : Nat} (C r a v : PR n) (args : Fin n → Nat) :
    (rawArm C r a v).eval args = armModel (C.eval args) (r.eval args) (a.eval args) (v.eval args) := by
  simp only [rawArm,armModel,quadExact,node2Exact,node3Exact,unaryExact,runPush,runOne,runFirst,PR.eval]

theorem armModelExact {R : Root} {k : Nat} {C : Frame} {a : E} (W : ArenaWords R k)
    (r : Role) (v : Cell (Code R k) k C (pos a)) :
    armModel (frameWord C) (roleWord r) (termWord a) (cellWord W v) =
      commandWord W (.play (v.lift ⟨r,neg a⟩) (.neutral (r:=r) ⟨0,rfl⟩) (.nil a)) := by
  simp [armModel,exactCell W ⟨r,neg a⟩ v,commandWord,cellWord,readWord,zigWord,frameWord,rowWord,
    signWord,vec]

def rawHeadsPR : PR 1 :=
  let f := field (PR.proj 0)
  let C := f 1
  let p := f 2
  let q := f 3
  let a := f 4
  let b := f 5
  let z := f 6
  let inv := one invertPR z
  let h := fun x => two modalPR C x
  let role := field (field q 1) 2
  let L := rawArm C (newRoleAt C role .zero) (field a 1) (field p 1)
  let R := rawArm C (newRoleAt C role (inc .zero)) (field a 2) (field p 2)
  matchTag p 58 .zero
    (matchTag p 59 .zero
    (matchTag p 66 (h (quad 111 a q (field p 1) inv))
    (matchTag p 67 (h (node6 112 (field p 1) (field p 2) (field p 3) (field p 4) q inv))
    (matchTag q 65 (h (quad 113 b p (field q 1) z))
    (matchTag p 63 (matchTag q 64 (h (node3 114 (field a 1) (field q 1) (field p 1))) .zero)
    (matchTag p 69 (matchTag q 70 (h (node2 115 (field p 1) (field q 1))) .zero)
    (matchTag p 60 (matchTag q 58 (chooseZero (one rawBadPR (field a 2)) L R) .zero) .zero)))))))

def headsModel (w : Nat) : Nat :=
  let f := inspectWord w
  let C := f 1
  let p := f 2
  let q := f 3
  let a := f 4
  let b := f 5
  let z := f 6
  let inv := Aperture.Code.unary invertPR z
  let h := fun x => test modalPR C x
  let role := inspectWord (inspectWord q 1) 2
  let L := armModel C (run3 newRolePR C role 0) (inspectWord a 1) (inspectWord p 1)
  let R := armModel C (run3 newRolePR C role 1) (inspectWord a 2) (inspectWord p 2)
  if inspectWord p 0 = 58 then 0
  else if inspectWord p 0 = 59 then 0
  else if inspectWord p 0 = 66 then h (nodeCode 111 [a,q,inspectWord p 1,inv])
  else if inspectWord p 0 = 67 then
    h (nodeCode 112 [inspectWord p 1,inspectWord p 2,inspectWord p 3,inspectWord p 4,q,inv])
  else if inspectWord q 0 = 65 then h (nodeCode 113 [b,p,inspectWord q 1,z])
  else if inspectWord p 0 = 63 then
    if inspectWord q 0 = 64 then h (nodeCode 114 [inspectWord a 1,inspectWord q 1,inspectWord p 1]) else 0
  else if inspectWord p 0 = 69 then
    if inspectWord q 0 = 70 then h (nodeCode 115 [inspectWord p 1,inspectWord q 1]) else 0
  else if inspectWord p 0 = 60 then
    if inspectWord q 0 = 58 then
      if Aperture.Code.unary rawBadPR (inspectWord a 2) = 0 then L else R
    else 0
  else 0

theorem headsRun (w : Nat) : Aperture.Code.unary rawHeadsPR w = headsModel w := by
  unfold Aperture.Code.unary rawHeadsPR headsModel
  simp only [matchTagRun,fieldRun,node2Exact,node3Exact,node6Run,quadExact,runTwo,runOne,runChoose,
    rawArmRun,newRoleAtRun,runInc,PR.eval]
  rfl

theorem exactHeads {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (W : ArenaWords R k) (ops : ScopeOps (Code R k) k) (p : PHead (Code R k) k C a)
    (q : NHead (Code R k) k C b) (z : Zig rootBeta a b n)
    (old : badRoof (bracket C) = true) (quiet : ¬ enters ((heads ops p q z).badSuccessor old).2.1) :
    headsModel (headsWord W p q z) = commandWord W ((heads ops p q z).badSuccessor old).2.1 := by
  cases p with
  | neutral v => exact False.elim (badPositive old _ v.mem)
  | clos T g => exact False.elim (quiet trivial)
  | posOut w =>
    change _ = goWord W (heads ops (.posOut w) q z)
    rw [← StockIndexedUnifiedPRModal.posOutOpcode W ops w q z]
    simp [headsModel,headsWord,PHead.value,cellWord,inspectNode,invertExact]
  | specOut t type w =>
    change _ = goWord W (heads ops (.specOut t type w) q z)
    rw [← StockIndexedUnifiedPRModal.specOutOpcode W ops type w q z]
    simp [headsModel,headsWord,PHead.value,cellWord,inspectNode,invertExact]
  | core v =>
    cases q with
    | negOut q =>
      change _ = goWord W (heads ops (.core v) (.negOut q) z)
      rw [← StockIndexedUnifiedPRModal.negOutOpcode W ops v q z]
      cases v <;> simp [headsModel,headsWord,PHead.value,NHead.value,PCore.value,cellWord,inspectNode]
    | neutral h =>
      change _ = commandWord W ((coreToNeutral ops v h z).badSuccessor old).2.1
      unfold coreToNeutral
      obtain ⟨⟨_,walk⟩,_⟩ := (reverseZig z).toRigid v.rigid
      cases walk with
      | cons e rest =>
        obtain ⟨s,body,term,h0,_⟩ := StockReadyAll.betaHead e
        cases h0
        have impossible := badNegative old h.mem
        cases impossible
      | nil =>
        change _ = commandWord W ((emitPosCore ops v h).badSuccessor old).2.1
        cases v
        case pair a b u v bound =>
          simp only [emitPosCore,Action.badSuccessor]
          by_cases pick : bad b = true
          · rw [dite_eq_left pick]
            simp [headsModel,headsWord,PHead.value,NHead.value,PCore.value,cellWord,inspectNode,readWord,
              termWord,newRoleExact,badFromWord,pick,armModelExact]
          · rw [dite_eq_right pick]
            have no := Bool.eq_false_iff.mpr pick
            simp [headsModel,headsWord,PHead.value,NHead.value,PCore.value,cellWord,inspectNode,readWord,
              termWord,newRoleExact,badFromWord,no,armModelExact]
        case family => have impossible := badNegative old h.mem; cases impossible
        case deny => have impossible := badNegative old h.mem; cases impossible
        case line a b d bound =>
          have ok : (Tree.clashE d.erase).check k (bracket C) = true := by
            simp only [Tree.check,d.erase_check,d.erase_ends,h.mem,decide_true,Bool.true_and]
          exact False.elim (noTree (.clashE d.erase) old ok)
    | core q =>
      have same := StockReadyAll.rigidEq z v.rigid q.rigid
      cases same
      change ¬ enters ((coreToCore ops v q).badSuccessor old).2.1 at quiet
      change _ = commandWord W ((coreToCore ops v q).badSuccessor old).2.1
      cases v <;> cases q
      case pair.split => exact False.elim (quiet trivial)
      case family.request => exact False.elim (quiet trivial)
      case deny.affirm q p =>
        change _ = goWord W (coreToCore ops (.deny q) (.affirm p))
        rw [← StockIndexedUnifiedPRModal.polarityOpcode W ops p q]
        simp [headsModel,headsWord,PHead.value,NHead.value,PCore.value,NCore.value,cellWord,inspectNode,termWord]
      case line.takeLine p q =>
        change _ = goWord W (coreToCore ops (.line p) (.takeLine q))
        rw [← StockIndexedUnifiedPRModal.lineOpcode W ops p q]
        simp [headsModel,headsWord,PHead.value,NHead.value,PCore.value,NCore.value,cellWord,inspectNode,termWord]

def rawPlayPR : PR 1 := one rawHeadsPR (one preludePR (.proj 0))

theorem stepFromWord {R : Root} {k : Nat} (hk : 1 < k) {C : Frame} {a b : E} {n : Nat}
    (W : ArenaWords R k) (p : Cell (Code R k) k C (pos a)) (q : Cell (Code R k) k C (neg b))
    (z : Zig rootBeta a b n) (old : badRoof (bracket C) = true)
    (quiet : ¬ enters ((playStep (sourceScopes R k) p q z).badSuccessor old).2.1) :
    (tryStep hk (⟨C,.play p q z,old⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (Aperture.Code.unary rawPlayPR (commandWord W (.play p q z))) := by
  have move : next hk (.play p q z) = .act (playStep (sourceScopes R k) p q z) := rfl
  unfold Aperture.Code.unary rawPlayPR
  rw [runOne,runOne]
  change _ = some (Aperture.Code.unary rawHeadsPR
    (Aperture.Code.unary preludePR (commandWord W (.play p q z))))
  rw [preludeExact,headsRun,exactHeads W (sourceScopes R k) _ _ _ old quiet]
  unfold tryStep
  split
  · rename_i picked act
    have e := Result.act.inj (act.symm.trans move)
    cases e
    rfl
  all_goals
    rename_i wrong
    rw [move] at wrong
    contradiction

#print axioms exactHeads
#print axioms stepFromWord
#print axioms preludeExact
#print axioms headsRun
end StockIndexedUnifiedPRRawPlay
