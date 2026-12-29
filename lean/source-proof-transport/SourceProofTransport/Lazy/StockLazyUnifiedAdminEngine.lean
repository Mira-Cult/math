import SourceProofTransport.Lazy.StockLazyUnifiedAdminClosed
import SourceProofTransport.Lazy.StockLazyUnifiedFrontBad

set_option warningAsError true

namespace StockLazyUnifiedAdminDebt
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyUnifiedFront (Code next nextBad BadResult Result)
open StockArithmeticTerminal (bad badRoof)

universe u
variable {S : Frame → Type u}

theorem actionBadPaid {k : Nat} {C : Frame} {old : Nat} (a : Action S k C)
    (roof : badRoof (bracket C) = true) (receipt : Pays old a) :
    let y := (a.badSuccessor roof).2.1
    enters y ∨ command y < old := by
  cases a <;> try exact False.elim receipt
  case go => exact receipt
  case andF a b l r f p q =>
    simp only [Pays] at receipt
    simp only [Action.badSuccessor]
    by_cases h : bad b = true
    · rw [dite_eq_left h]
      exact Or.inr receipt.2
    · rw [dite_eq_right h]
      exact Or.inr receipt.1

theorem actualActionPaid {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true)
    (a : Action (Code R k) k C) (actual : next hk x = .act a) :
    enters x ∨ Pays (command x) a := by
  cases x with
  | exec p g => exact Or.inl True.intro
  | play p q z =>
    exact Or.inr (Result.act.inj actual ▸ paidPlay (StockLazyUnifiedFront.sourceScopes R k) p q z old)
  | arith d g j =>
    exact Or.inr (Result.act.inj actual ▸ paidArith d g j)
  | retLine d j =>
    exact Or.inr (Result.act.inj actual ▸ paidReturn d j old)

theorem exactSelectedAction {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true)
    (a : Action (Code R k) k C) (actual : next hk x = .act a) :
    let y := (a.badSuccessor old).2.1
    enters x ∨ enters y ∨ command y < command x := by
  rcases actualActionPaid hk x old a actual with e|p
  · exact Or.inl e
  · exact Or.inr (actionBadPaid a old p)

theorem exactSelectedMove {R : Root} {k : Nat} {C D : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true)
    (q : Cmd (Code R k) k D) (good : badRoof (bracket D) = true)
    (actual : nextBad hk x old = .step D q good) :
    enters x ∨ enters q ∨ command q < command x := by
  unfold nextBad at actual
  split at actual <;> try contradiction
  rename_i a checked
  have f := exactSelectedAction hk x old a checked
  cases actual
  exact f

#print axioms exactSelectedMove
end StockLazyUnifiedAdminDebt
