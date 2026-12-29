import SourceProofTransport.Indexed.StockIndexedUnifiedBadObservation

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedBadPublication
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedFront (Code Mount next revealHead)
open StockIndexedUnifiedBoundaries (MatKey MatReply)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedBadObservation (Challenge)
open StockIndexedUnifiedReads (envUnder cellUnder)
open StockIndexedCutTree.AndGate (readParent)
open TypedPartialObservation

def originalFrame {R : Root} {k : Nat} : MatKey R k → Frame
  | .leaf p => p.1
  | .guard F _ => F

def replyTree {R : Root} {k : Nat} {q : MatKey R k} (b : MatReply q) :
    Full.ITree k (originalFrame q) := by
  cases q <;> exact b

structure Publication (R : Root) (k : Nat) (C : Frame) (q : MatKey R k) where
  live : Frame
  selectedMount : Mount k (originalFrame q) live
  captured : Env (Code R k) k C live
  reply : MatReply q

def Publication.code {R : Root} {k : Nat} {C : Frame} {q : MatKey R k} (p : Publication R k C q) :
    Code R k p.live :=
  p.selectedMount.install (.ready (replyTree p.reply))

def Publication.cmd {R : Root} {k : Nat} {C : Frame} {q : MatKey R k} (p : Publication R k C q) :
    Cmd (Code R k) k C :=
  .exec p.code p.captured

/-- After an actual publication the physical command uses the captured
environment of the selected source boundary. A later Ready instruction
need not and cannot reconstruct the old key from its standalone bytes. -/
theorem exactInstallation {R : Root} {k : Nat} {hk : 1 < k} {s : Cursor R k} {q : MatKey R k}
    {f : MatReply q → Cursor R k} (need : Challenge hk s q f)
    (v : Valuation (MatReply (R:=R) (k:=k))) (b : MatReply q) (pub : v q = some b) :
    ∃ p : Publication R k s.ambient q,
      p.reply = b ∧ HEq (f b).cmd p.cmd ∧
      StockIndexedUnifiedBadPrefix.Edge hk v s (f b) := by
  cases need with
  | leaf p reached =>
    exact ⟨⟨p.live,p.mount,p.env,b⟩,rfl,HEq.rfl,.leaf p b reached pub⟩
  | guard g m e reached =>
    exact ⟨⟨_,m,e,b⟩,rfl,HEq.rfl,.guard g m e b reached pub⟩

/-- The next *actual* Thin of the installed proof is needed to select a
reused captured value: a same-print row is not an alternate donor. -/
theorem installedThinRead {R : Root} {k : Nat} {C D : Frame} (hk : 1 < k) {q : MatKey R k}
    (p : Publication R k C q) (l : ThinMap p.live D) (body : Code R k D)
    (actual : revealHead hk p.code = .rule (.thin l body))
    (scope : Frame) {r : Role} {m : Signed} (rd : Read D r m) :
    let transported := envUnder p.captured scope
    next hk (.exec p.code transported) = .act (.go (.exec body (transported.pull l))) ∧
      (transported.pull l).read rd = cellUnder (p.captured.read (readParent l rd)) scope := by
  exact ⟨by simp only [next,actual,StockLazyUnifiedCommand.exec],
    StockIndexedUnifiedReads.readUnderPull p.captured l rd scope⟩

#print axioms exactInstallation
#print axioms installedThinRead
end StockIndexedUnifiedBadPublication
