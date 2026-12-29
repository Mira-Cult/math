import SourceProofTransport.Lazy.StockLazyUnifiedAdminEngine

set_option warningAsError true

namespace StockLazyUnifiedAdminDebt
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyUnifiedFront (Code nextBad)
open StockArithmeticTerminal (badRoof)

theorem nonEntryCanStep {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true) (live : ¬ enters x) :
    ∃ (D : Frame) (y : Cmd (Code R k) k D) (good : badRoof (bracket D) = true),
      nextBad hk x old = .step D y good := by
  cases x
  case exec => exact False.elim (live True.intro)
  all_goals
    refine ⟨_,_,_,rfl⟩

/-- Proof-bearing finite cut just before the first actual execution
boundary. All proper prefixes use the real nextBad on a non-entry
state; no provider, dormant body or later checkpoint is invoked. -/
inductive Block {R : Root} {k : Nat} (hk : 1 < k) :
    {C : Frame} → Cmd (Code R k) k C → badRoof (bracket C) = true → Nat →
    {D : Frame} → Cmd (Code R k) k D → badRoof (bracket D) = true → Prop where
  | stop {C : Frame} {x : Cmd (Code R k) k C} {old : badRoof (bracket C) = true} :
      enters x → Block hk x old 0 x old
  | step {C D F : Frame} {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D} {z : Cmd (Code R k) k F}
      {old : badRoof (bracket C) = true} {good : badRoof (bracket D) = true} {final : badRoof (bracket F) = true}
      {n : Nat} :
      ¬ enters x → nextBad hk x old = .step D y good → Block hk y good n z final →
      Block hk x old (n+1) z final

theorem Block.bounded {R : Root} {k : Nat} {C D : Frame} {hk : 1 < k}
    {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D} {n : Nat}
    {old : badRoof (bracket C) = true} {good : badRoof (bracket D) = true}
    (b : Block hk x old n y good) : n ≤ command x + 1 := by
  induction b with
  | stop => omega
  | @step C D F x y z old good final n live actual tail ih =>
    have e := exactSelectedMove hk x old y good actual
    rcases e with e|e|e
    · exact False.elim (live e)
    · cases tail with
      | stop => omega
      | step no _ _ => exact False.elim (no e)
    · omega

theorem Block.existsFirst {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true) :
    ∃ (D : Frame) (y : Cmd (Code R k) k D) (good : badRoof (bracket D) = true)
      (n : Nat), n ≤ command x + 1 ∧ Block hk x old n y good := by
  classical
  generalize e : command x = n
  induction n using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases live : enters x
    · exact ⟨C,x,old,0,by omega,.stop live⟩
    · obtain ⟨D,y,good,actual⟩ := nonEntryCanStep hk x old live
      rcases exactSelectedMove hk x old y good actual with impossible|endHere|less
      · exact False.elim (live impossible)
      · exact ⟨D,y,good,1,by omega,.step live actual (.stop endHere)⟩
      · obtain ⟨F,z,fin,m,lev,tail⟩ := ih (command y) (e ▸ less) y good rfl
        exact ⟨F,z,fin,m+1,by omega,.step live actual tail⟩

theorem Block.endsEntry {R : Root} {k : Nat} {C D : Frame} {hk : 1 < k}
    {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D} {n : Nat}
    {old : badRoof (bracket C) = true} {good : badRoof (bracket D) = true}
    (b : Block hk x old n y good) : enters y := by
  induction b with
  | stop h => exact h
  | step _ _ _ ih => exact ih

#print axioms Block.existsFirst
end StockLazyUnifiedAdminDebt
