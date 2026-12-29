import SourceProofTransport.Sponsor.StockSponsorPrice

/-!
**Search terms** · exact play price | functional activation |
SpecOut | family request | polarity | actual conjunction selector |
three withdrawals | administrative transition

The control split follows StockLazyUnifiedAdminPlay. Here the invariant
is equality of the whole residual budget under bounded withdrawal.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockArithmeticTerminal (bad badRoof badPositive badNegative)
open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

def after (hk : 1 < k) (old : badRoof (bracket C) = true)
    (a : Action (Code R k) k C) : Bill :=
  price hk (a.badSuccessor old).2.1

variable {a b : E} {n : Nat} {r : Role}

def principalCount (p : PCore (Code R k) k C a) : Nat :=
  match p with
  | .pair .. | .deny .. => 2
  | .family .. => 3
  | .line .. => 1

def headCount (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b) : Nat :=
  match p with
  | .core pc =>
    match q with
    | .neutral _ => 3
    | .negOut _ => 2
    | .core _ => principalCount pc
  | _ => 1

theorem headCount_range (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b) :
    0 < headCount p q ∧ headCount p q ≤ 3 := by
  cases p <;> try exact ⟨Nat.zero_lt_succ 0,by exact Nat.le_succ_of_le (Nat.le_succ _)⟩
  case core pc => cases pc <;> cases q <;> simp [headCount,principalCount]

theorem ambient (hk : 1 < k) (p : PCore (Code R k) k C a) (q : Read C r (neg a))
    (h : badRoof (bracket C) = true) :
    Spends 3 (.apply (cell hk p.value) (sink a))
      (after hk h (emitPosCore (sourceScopes R k) p q)) := by
  cases p with
  | @pair a b u v =>
    apply withdraw_iff.mp
    simp only [after,emitPosCore,Action.badSuccessor]
    by_cases e : bad b = true
    · erw [dite_eq_left e]
      rw [price,cell_lift]
      change some (if bad b then _ else _) = _
      rw [ite_eq_left e]
      rfl
    · erw [dite_eq_right e]
      rw [price,cell_lift]
      change some (if bad b then _ else _) = _
      rw [ite_eq_right e]
      rfl
  | family _ _ _ _ | deny _ => have no := badNegative h q.mem; cases no
  | line d =>
    have impossible : (Tree.clashE d.erase).check k (bracket C) = true := by
      simp only [Tree.check,d.erase_check,d.erase_ends,q.mem,decide_true,Bool.true_and]
    exact False.elim (StockArithmeticTerminal.noTree (.clashE d.erase) h impossible)

theorem nearAmbient (hk : 1 < k) (p : PCore (Code R k) k C a) (q : Read C r (neg b))
    (z : Zig rootBeta a b n) (h : badRoof (bracket C) = true) :
    Spends 3 (.apply (cell hk p.value) (sink b))
      (after hk h (coreToNeutral (sourceScopes R k) p q z)) := by
  unfold coreToNeutral
  obtain ⟨⟨_,walk⟩,_⟩ := (reverseZig z).toRigid p.rigid
  cases walk with
  | nil => exact ambient hk p q h
  | cons e _ =>
    obtain ⟨_,_,_,h0,_⟩ := StockReadyAll.betaHead e
    cases h0
    have impossible := badNegative h q.mem
    cases impossible

/-- Family/request opens the very same lexical code by specialization,
retaining the caller's actual continuation. Both applications and the
intervening delivery are reserved before this step. -/
theorem principal (hk : 1 < k) (p : PCore (Code R k) k C a) (q : NCore (Code R k) k C a)
    (h : badRoof (bracket C) = true) :
    Spends (principalCount p) (.apply (cell hk p.value) (cell hk q.value))
      (after hk h (coreToCore (sourceScopes R k) p q)) := by
  cases p <;> cases q
  case pair.split => exact (withdraw_iff (n:=2)).mp rfl
  case family.request => exact (withdraw_iff (n:=3)).mp rfl
  case deny.affirm => exact (withdraw_iff (n:=2)).mp rfl
  case line.takeLine => exact Spends.one rfl

theorem play_heads (hk : 1 < k) (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b)
    (z : Zig rootBeta a b n) (h : badRoof (bracket C) = true) :
    Spends (headCount p q) (.apply (cell hk p.value) (cell hk q.value))
      (after hk h (heads (sourceScopes R k) p q z)) := by
  cases p with
  | neutral hp => exact False.elim (badPositive h _ hp.mem)
  | clos | posOut | specOut => exact Spends.one rfl
  | core pc =>
    cases q with
    | neutral q => exact nearAmbient hk pc q z h
    | negOut q => cases pc <;> exact (withdraw_iff (n:=2)).mp rfl
    | core nc =>
      unfold heads
      have same := rigidEq z pc.rigid nc.rigid
      cases same
      exact principal hk pc nc h

theorem play_spends (hk : 1 < k)
    (p : Cell (Code R k) k C (pos a)) (q : Cell (Code R k) k C (neg b))
    (z : Zig rootBeta a b n) (h : badRoof (bracket C) = true) :
    Spends (headCount (signedView p).head (signedView q).head) (price hk (.play p q z))
     (after hk h (playStep (sourceScopes R k) p q z)) := by
  unfold playStep
  simpa only [price,positive_price,negative_price] using play_heads hk (signedView p).head
    (signedView q).head (appendZig (appendZig (signedView p).path z) (reverseZig (signedView q).path)) h

#print axioms principal
#print axioms play_spends

end StockSponsor
