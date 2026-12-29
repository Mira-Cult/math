import SourceProofTransport.Common.TypedPartialObservation
import SourceProofTransport.Indexed.StockIndexedRecipePartial
import SourceProofTransport.Lazy.StockLazyNegativeLoan

set_option autoImplicit false

namespace StockIndexedNegativeObservation
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Read Role)
open StockIndexedCutTree.Full (ITree)
open StockLazyShellLocal (Handle Leaf)
open StockLazyNegativeLoan (Loan Entered)
open StockTheoryLeafEnvelope (Root)
open TypedPartialObservation

abbrev Key (R : Root) (k : Nat) := (F : Frame) × Handle R k F
abbrev Reply {R : Root} {k : Nat} (q : Key R k) := ITree k q.1

def key {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a) : Key R k :=
  l.original.family.code.source

/-- Only a proof projection. No source action or material publication is run here. -/
def withBody {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (p : Reply (key l)) : StockReadyAll.Value k C (neg a) :=
  .castN l.into (.affirm (.castP (StockReadyAll.reverseZig l.out)
    (.family l.original.family.roof l.original.family.matrix
      (StockIndexedRecipePartial.fill l.original.family.code p) l.original.old)))

theorem exactEager {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (o : StockLazyRun.Realization R k) :
    withBody l (o (key l).2) = l.eager o := by
  unfold withBody key Loan.eager
  rw [StockIndexedRecipePartial.fillExact]

def script {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a) :
    Script (Reply (R:=R) (k:=k)) (StockReadyAll.ViewOf k C (neg a)) :=
  .ask (key l) (fun p => .ret (StockReadyAll.signedView (withBody l p)))

theorem firstNeedsOwn {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (v : Valuation (Reply (R:=R) (k:=k))) (missing : v (key l) = none) :
    run v (script l) = ⟨[],.pending (key l)
      (fun p => .ret (StockReadyAll.signedView (withBody l p)))⟩ := by
  simp [script, run, missing]

theorem exactAfterOwn {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (v : Valuation (Reply (R:=R) (k:=k))) (p : Reply (key l))
    (isOwn : v (key l) = some p) :
    run v (script l) = ⟨[⟨key l,p⟩],.complete (StockReadyAll.signedView (withBody l p))⟩ := by
  simp [script, run, push, isOwn]

/-- Other typed keys are completely unrestricted, rather than assumed equal or total. -/
theorem unchangedOffOwn {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (v v' : Valuation (Reply (R:=R) (k:=k))) (same : v (key l) = v' (key l)) :
    run v (script l) = run v' (script l) := by
  unfold script run
  rw [same]
  cases v' (key l) <;> rfl

theorem chosenMatchesReturns {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (v : Valuation (Reply (R:=R) (k:=k))) (o : StockLazyRun.Realization R k)
    (chosen : v (key l) = some (o (key l).2)) :
    run v (script l) = ⟨[⟨key l,o (key l).2⟩],.complete
      ⟨.neg l.base,l.inDegree,l.into,
        .core (.affirm (.castP (StockReadyAll.reverseZig l.out)
          (.family l.original.family.roof l.original.family.matrix
            (l.original.family.code.eager o) l.original.old)))⟩⟩ := by
  rw [exactAfterOwn _ _ _ chosen, exactEager, l.returns]

/-- Proof-side admissible material for the exact original singleton
selection. Live generation authority is separate. -/
structure SourcePublication {R : Root} {k : Nat} {C : Frame} {a : E}
    (l : Loan R k C a) where
  leaf : Leaf (key l).2
  selected : Leaf.prepare (key l).2 = some leaf
  hasMaterial : (StockIndexedCutTree.Full.Graft.ScopedSelected.originalCode leaf).isSome = true

def SourcePublication.body {R : Root} {k : Nat} {C : Frame} {a : E} {l : Loan R k C a}
    (p : SourcePublication l) : Reply (key l) :=
  ((StockIndexedCutTree.Full.Graft.ScopedSelected.originalCode p.leaf).get p.hasMaterial).val.2

theorem publishedOwn {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (pub : SourcePublication l) (before after : Valuation (Reply (R:=R) (k:=k)))
    (first : before (key l) = none) (stored : after (key l) = some pub.body) :
    resume after (run before (script l)) =
      ⟨[⟨key l,pub.body⟩],.complete (StockReadyAll.signedView (withBody l pub.body))⟩ := by
  simp [firstNeedsOwn l before first,resume,stored,run]

theorem publishedStable {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (pub : SourcePublication l) (after after' : Valuation (Reply (R:=R) (k:=k)))
    (stored : after (key l) = some pub.body) (stored' : after' (key l) = some pub.body) :
    run after (script l) = run after' (script l) :=
  unchangedOffOwn l after after' (stored.trans stored'.symm)


/-- Same selected lawful publication, genuinely distinct mathematical data
at a different typed original key. The new values need not be published,
and this theorem confers no authorization on them. -/
theorem offOwnVariation {R : Root} {k : Nat} {C : Frame} {a : E} (l : Loan R k C a)
    (pub : SourcePublication l) (base : Valuation (Reply (R:=R) (k:=k)))
    {other : Key R k} (different : other ≠ key l) {p q : Reply other} (changed : p ≠ q) :
    let chosen := put base (key l) pub.body
    let v := put chosen other p
    let v' := put chosen other q
    v other ≠ v' other ∧
      (run v (script l) = ⟨[⟨key l,pub.body⟩],
        .complete (StockReadyAll.signedView (withBody l pub.body))⟩) ∧
      run v (script l) = run v' (script l) := by
  dsimp only
  have one : put (put base (key l) pub.body) other p (key l) = some pub.body :=
    (putOther _ _ different).trans (putHere _ _ _)
  have two : put (put base (key l) pub.body) other q (key l) = some pub.body :=
    (putOther _ _ different).trans (putHere _ _ _)
  refine ⟨?_, exactAfterOwn _ _ _ one, publishedStable _ _ _ _ one two⟩
  simpa using changed

def receivedWith {R : Root} {k : Nat} {C : Frame} (e : Entered R k C)
    (p : Reply (key e.packet)) : StockReadyAll.Env k C (⟨e.role,neg e.a⟩::e.F) :=
  .cons (withBody e.packet p) e.old

theorem realReceived {R : Root} {k : Nat} {C : Frame} (e : Entered R k C)
    (o : StockLazyRun.Realization R k) :
    receivedWith e (o (key e.packet).2) = e.realized o := by
  unfold receivedWith Entered.realized
  rw [exactEager]

theorem receivedNew {R : Root} {k : Nat} {C : Frame} (e : Entered R k C)
    (p : Reply (key e.packet)) :
    StockReadyAll.signedView ((receivedWith e p).read (r:=e.role) (m:=neg e.a) ⟨0,rfl⟩) =
      StockReadyAll.signedView (withBody e.packet p) := rfl

theorem receivedOldWithoutPublication {R : Root} {k : Nat} {C : Frame}
    (e : Entered R k C) {r : Role} {m : Signed} (x : Read e.F r m)
    (o : StockLazyRun.Realization R k) :
    (e.realized o).read (StockReadyMath.liftRead x ⟨e.role,neg e.a⟩) = e.old.read x :=
  e.oldRead o x

#print axioms exactEager
#print axioms firstNeedsOwn
#print axioms exactAfterOwn
#print axioms unchangedOffOwn
#print axioms chosenMatchesReturns
#print axioms publishedOwn
#print axioms publishedStable
#print axioms offOwnVariation
#print axioms realReceived
#print axioms receivedNew
#print axioms receivedOldWithoutPublication
end StockIndexedNegativeObservation
