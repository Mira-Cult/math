import SourceProofTransport.Lazy.StockLazyUnifiedAdminBlock
import SourceProofTransport.Lazy.StockLazyUnifiedClosedBadFunded

set_option warningAsError true

namespace StockLazyUnifiedAdminDebt
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCommand StockLazyUnifiedPlay StockLazyUnifiedFront
open StockArithmeticTerminal (badRoof)

theorem actionOfBadReport {R : Root} {k : Nat} {C D : Frame} {hk : 1 < k}
    {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D}
    {old : badRoof (bracket C) = true} {good : badRoof (bracket D) = true}
    (actual : nextBad hk x old = .step D y good) : ClosedBadStep hk x old y good := by
  unfold nextBad at actual
  split at actual <;> try contradiction
  rename_i a h
  cases actual
  exact .action a h

theorem Block.rootedAfter {R : Root} {k : Nat} {C D : Frame} {hk : 1 < k}
    {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D} {n : Nat}
    {old : badRoof (bracket C) = true} {good : badRoof (bracket D) = true}
    (b : Block hk x old n y good) (start : SelectedReached hk x old) : SelectedReached hk y good := by
  induction b with
  | stop _ => exact start
  | step _ edge _ ih => exact ih (.step start (actionOfBadReport edge))

abbrev Boundary (R : Root) (k : Nat) (hk : 1 < k) :=
  {x : SourceBadCfg R k hk // enters x.val.cmd}

/-- The first exactly selected closed edge from an Exec, followed by the
genuine finite admin block up to the next Exec. No terminal/guard is
silently hidden in the block. -/
structure MacroEdge {R : Root} {k : Nat} {hk : 1 < k} (x z : Boundary R k hk) : Prop where
  path : ∃ (y : SourceBadCfg R k hk) (n : Nat),
    BadEdge x.val y ∧ Block hk y.val.cmd y.val.bad n z.val.val.cmd z.val.val.bad ∧
      n ≤ command y.val.cmd + 1

theorem nextBoundary {R : Root} {k : Nat} {hk : 1 < k} (x : Boundary R k hk) :
    ∃ z, MacroEdge x z := by
  obtain ⟨y,edge⟩ := badEdgeTotal x.val
  obtain ⟨F,w,bad,n,length,episode⟩ := Block.existsFirst hk y.val.cmd y.val.bad
  let z : SourceBadCfg R k hk := ⟨⟨F,w,bad⟩,episode.rootedAfter y.property⟩
  exact ⟨⟨z,episode.endsEntry⟩,⟨y,n,edge,episode,length⟩⟩

theorem noBadBoundaryOfQuote {R : Root} {k : Nat} {hk : 1 < k} {Q : Type}
    (lt : Q → Q → Prop) (wf : WellFounded lt) (grade : Boundary R k hk → Q)
    (descent : ∀ x y, MacroEdge x y → lt (grade y) (grade x)) (start : Boundary R k hk) : False := by
  refine wf.induction (C := fun q => ∀ x : Boundary R k hk, grade x = q → False) (grade start) ?_ start rfl
  intro q ih x eq
  obtain ⟨y,edge⟩ := nextBoundary x
  exact ih (grade y) (eq ▸ descent x y edge) y rfl

#print axioms nextBoundary
#print axioms noBadBoundaryOfQuote
end StockLazyUnifiedAdminDebt
