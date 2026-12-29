import SourceProofTransport.Lazy.StockLazyUnifiedAdminEngine
import SourceProofTransport.Lazy.StockLazyUnifiedClosedBadStep

set_option warningAsError true

namespace StockLazyUnifiedAdminDebt
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyUnifiedFront
open StockLazyUnifiedGuardPublish (GuardBody)
open StockArithmeticTerminal (badRoof noTree)

def isPlay {S : Frame → Type} {k : Nat} {C : Frame} : Cmd S k C → Prop
  | .play .. => True
  | _ => False

theorem actualTheoryOrigin {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (p : Pending R k C) (actual : next hk x = .pending p) :
    ∃ T : Code R k p.live, x = .exec T p.env ∧ revealHead hk T = .demand p.leaf p.mount := by
  cases x <;> try contradiction
  case exec T g =>
    cases h : revealHead hk T <;> simp only [next,h] at actual <;> try contradiction
    case demand =>
      cases actual
      exact ⟨T,rfl,h⟩

theorem actualGuardOrigin {R : Root} {k : Nat} {C F D : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k C D)
    (actual : next hk x = .guard g m e) :
    ∃ T : Code R k D, x = .exec T e ∧ revealHead hk T = .guard g m := by
  cases x <;> try contradiction
  case exec T rho =>
    cases h : revealHead hk T <;> simp only [next,h] at actual <;> try contradiction
    case guard =>
      cases actual
      exact ⟨T,rfl,h⟩

theorem arithNotEntry {R : Root} {k : Nat} {C D F : Frame} {a b : E}
    (d : Full.ILine k F a b) (g : Env (Code R k) k C F) (j : Kont (Code R k) k C a b)
    (h : badRoof (bracket C) = true) (y : Cmd (Code R k) k D) (good : badRoof (bracket D) = true)
    (actual : (arithStep d g j).badSuccessor h = ⟨D,⟨y,good⟩⟩) : ¬ enters y := by
  cases d <;> simp only [arithStep,Action.badSuccessor] at actual <;>
    cases actual <;> exact id

theorem returnNotEntry {R : Root} {k : Nat} {C D : Frame} {a b : E}
    (d : Full.ILine k C a b) (j : Kont (Code R k) k C a b)
    (h : badRoof (bracket C) = true) (y : Cmd (Code R k) k D) (good : badRoof (bracket D) = true)
    (actual : (retLineStep d j).badSuccessor h = ⟨D,⟨y,good⟩⟩) : ¬ enters y := by
  cases j
  case refute x =>
    have chk : (Tree.impossible x d.erase).check k (bracket C) = true := by
      simp [Tree.check,d.erase_check]
    exact False.elim (noTree (.impossible x d.erase) h chk)
  all_goals
    simp only [retLineStep,Action.badSuccessor] at actual
    cases actual
    exact id

/-- Exact constructors of the one closed transition relation. Passive
decomposition never advances a dormant child or prices a later body.
A receiver reset is the one existing Play action, not a ghost Go. -/
inductive Breakdown {R : Root} {k : Nat} (hk : 1 < k) :
    {C : Frame} → Cmd (Code R k) k C → {D : Frame} → Cmd (Code R k) k D → Prop where
  | quiet {C D : Frame} {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D} :
      ¬ enters x → ¬ enters y → command y < command x → Breakdown hk x y
  | invoke {C : Frame} {x y : Cmd (Code R k) k C} :
      isPlay x → enters y → next hk x = .act (.go y) → Breakdown hk x y
  | rule {C F : Frame} (T : Code R k F) (e : Env (Code R k) k C F)
      (i : Instr (Code R k) k F) (head : revealHead hk T = .rule i) :
      Breakdown hk (.exec T e) (exec i e)
  | ident {C F : Frame} {A : E} {l r : Role}
      (T : Code R k F) (e : Env (Code R k) k C F)
      (p : Read F l (pos A)) (q : Read F r (neg A)) (head : revealHead hk T = .ident p q) :
      Breakdown hk (.exec T e) (.play (e.read p) (e.read q) (.nil A))
  | material {C : Frame} {x y : Cmd (Code R k) k C} (p : Pending R k C)
      (T : Code R k p.live) (head : revealHead hk T = .demand p.leaf p.mount)
      (same : x = .exec T p.env) (issued : p.attempt StockAllTheoryReadyUnified.policy = some y) :
      Breakdown hk x y
  | guard {C F D : Frame} (g : Guard R k F) (m : Mount k F D)
      (e : Env (Code R k) k C D) (T : Code R k D) (head : revealHead hk T = .guard g m)
      (b : GuardBody g) : Breakdown hk (.exec T e) (b.resume m e)

theorem playAssent {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat} (hk : 1 < k)
    (p : Cell (Code R k) k C (pos a)) (q : Cell (Code R k) k C (neg b))
    (z : StockReadyMath.Zig StockReadyMath.rootBeta a b n) (h : badRoof (bracket C) = true) :
    let act := playStep (sourceScopes R k) p q z
    let y := (act.badSuccessor h).2.1
    enters y → Breakdown hk (.play p q z) y := by
  dsimp only
  have billed := playPriced (sourceScopes R k) p q z h
  have step : next hk (.play p q z) = .act (playStep (sourceScopes R k) p q z) := rfl
  generalize eq : playStep (sourceScopes R k) p q z = act at billed step ⊢
  cases billed
  case peel => intro wrong; exact False.elim wrong
  case arithmetic => intro wrong; exact False.elim wrong
  case enters => intro right; exact .invoke True.intro right step
  case branch a b l r f u v _ _ =>
    simp only [Action.badSuccessor]
    by_cases c : StockArithmeticTerminal.bad b = true
    · rw [dite_eq_left c]
      exact False.elim
    · rw [dite_eq_right c]
      exact False.elim

theorem closedBreakdown {R : Root} {k : Nat} {C D : Frame} {hk : 1 < k}
    {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D}
    {old : badRoof (bracket C) = true} {good : badRoof (bracket D) = true}
    (s : ClosedBadStep hk x old y good) : Breakdown hk x y := by
  classical
  cases s with
  | theory p actual pub =>
    obtain ⟨T,e,head⟩ := actualTheoryOrigin hk _ p actual
    exact .material p T head e pub
  | guard actual pub =>
    obtain ⟨T,e,head⟩ := actualGuardOrigin hk _ _ _ _ actual
    cases e
    exact .guard _ _ _ T head pub
  | action a actual =>
    cases x
    case exec T e =>
      cases rr : revealHead hk T <;> simp only [next,rr] at actual <;> try contradiction
      case rule i => cases actual; exact .rule T e i rr
      case ident p q => cases actual; exact .ident T e p q rr
    case play p q z =>
      have e : a = playStep (sourceScopes R k) p q z := (Result.act.inj actual).symm
      subst a
      let step := playStep (sourceScopes R k) p q z
      let y := (step.badSuccessor old).2.1
      by_cases can : enters y
      · exact playAssent hk p q z old can
      · have less := actionBadPaid step old (paidPlay (sourceScopes R k) p q z old)
        exact .quiet (fun h => h) can (less.resolve_left can)
    case arith d g j =>
      have e : a = arithStep d g j := (Result.act.inj actual).symm
      subst a
      let step := arithStep d g j
      have no := arithNotEntry d g j old _ _ rfl
      have less := actionBadPaid step old (paidArith d g j)
      exact .quiet (fun h => h) no (less.resolve_left no)
    case retLine d j =>
      have e : a = retLineStep d j := (Result.act.inj actual).symm
      subst a
      let step := retLineStep d j
      have no := returnNotEntry d j old _ _ rfl
      have less := actionBadPaid step old (paidReturn d j old)
      exact .quiet (fun h => h) no (less.resolve_left no)

#print axioms closedBreakdown
end StockLazyUnifiedAdminDebt
