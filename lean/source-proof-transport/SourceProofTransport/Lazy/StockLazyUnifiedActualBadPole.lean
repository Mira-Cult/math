import SourceProofTransport.Lazy.StockLazyUnifiedClosedBadFunded
import SourceProofTransport.Lazy.StockLazyUnifiedQuantifierFund

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badRoof badNegative badPositive bad)

def Earlier {R : Root} {k : Nat} (hk : 1 < k) (child parent : BadCfg R k) : Prop :=
  ClosedBadStep hk parent.cmd parent.bad child.cmd child.bad

/-- A concrete pole, not a well-foundedness assumption. All actual
closed-bad material and logical edges are in the relation. -/
def accessible {R : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    (cmd : CCmd R k C) : Prop :=
  ∀ (h : badRoof (bracket C) = true), Acc (Earlier hk) ⟨C,cmd,h⟩

theorem accessible_go {R : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    {x y : CCmd R k C} (actual : next hk x = .act (.go y)) (child : accessible hk y) :
    accessible hk x := by
  intro h
  constructor
  intro a edge
  rcases a with ⟨D,a,ha⟩
  unfold Earlier at edge
  cases edge with
  | action p e =>
    have same := Result.act.inj (e.symm.trans actual)
    cases same
    exact child h
  | theory p e pub => rw [actual] at e; cases e
  | guard e pub => rw [actual] at e; cases e

def badOrderedPole (R : Root) (k : Nat) (hk : 1 < k) : OrderedPole R k hk where
  Accepts := accessible hk
  go := accessible_go hk
  identity := by
    intro C A r l x p q step old
    exact False.elim (badPositive old A p.mem)
  fresh := by
    intro C s a n r z x q hf y step good old
    have impossible : bad (E.all s a) = true := badNegative old q.mem
    cases impossible
  allT := by
    intro C s a t r z x q ht y step good old
    exact False.elim (badPositive old (E.all s a) q.mem)

theorem advance_theory_accessible {R : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    {x : CCmd R k C} (p : Pending R k C) (actual : next hk x = .pending p)
    (children : ∀ y, p.attempt StockAllTheoryReadyUnified.policy = some y → accessible hk y) :
    accessible hk x := by
  intro h
  constructor
  intro a edge
  rcases a with ⟨D,a,ha⟩
  unfold Earlier at edge
  cases edge with
  | action p e => rw [actual] at e; cases e
  | theory q e pub =>
    have same := Result.pending.inj (e.symm.trans actual)
    cases same
    exact children _ pub h
  | guard e pub => rw [actual] at e; cases e

theorem advance_guard_accessible {R : Root} {k : Nat} (hk : 1 < k) {C F D : Frame}
    {x : CCmd R k C} (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k C D)
    (actual : next hk x = .guard g m e)
    (children : ∀ (b : StockLazyUnifiedGuardPublish.GuardBody g), accessible hk (b.resume m e)) :
    accessible hk x := by
  intro h
  constructor
  intro a edge
  rcases a with ⟨E,a,ha⟩
  unfold Earlier at edge
  cases edge with
  | action p step => rw [actual] at step; cases step
  | theory q step pub => rw [actual] at step; cases step
  | guard step pub =>
    have same := step.symm.trans actual
    cases same
    exact children pub h

/-- Actual scoped modal application now specializes the concrete
closed-bad pole. The remaining premise is the genuine family body for
every typed scoped input; no uniform scalar bound is assumed. -/
theorem bad_specialize_hereditary {R : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    {s : Nat} {a t : E} (X : InstanceTests (badOrderedPole R k hk) s a)
    (ht : t.kind k [] = some (.obj s))
    (p : CCell R k C (pos (E.all s a))) (hp : ForallPos X p) :
    ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg (E.plug t 0 a))),
      X.negative q → accessible hk (samePlay (w.cell (.specOut t ht p)) q) :=
  specialize_hereditary X ht p hp

#print axioms badOrderedPole
#print axioms advance_theory_accessible
#print axioms advance_guard_accessible
#print axioms bad_specialize_hereditary
end StockLazyUnifiedFront.ScopeCredit

