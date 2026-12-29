import SourceProofTransport.Lazy.StockLazyUnifiedClosedBadStep

set_option warningAsError true

namespace StockLazyUnifiedFront
open RichGentzen StockIndexedCutTree StockLazyUnifiedCommand
open StockTheoryLeafEnvelope (Root)
open StockArithmeticTerminal (badRoof)

structure BadCfg (R : Root) (k : Nat) where
  roof : Frame
  cmd : Cmd (Code R k) k roof
  bad : badRoof (bracket roof) = true

abbrev SourceBadCfg (R : Root) (k : Nat) (hk : 1 < k) :=
  {b : BadCfg R k // SelectedReached hk b.cmd b.bad}

/-- Only actual selected edges between same-source reachable configurations. -/
def BadEdge {R : Root} {k : Nat} {hk : 1 < k}
    (x y : SourceBadCfg R k hk) : Prop :=
  ClosedBadStep hk x.val.cmd x.val.bad y.val.cmd y.val.bad

theorem badEdgeTotal {R : Root} {k : Nat} {hk : 1 < k}
    (x : SourceBadCfg R k hk) : ∃ y, BadEdge x y := by
  obtain ⟨_,D,q,good,step,rooted⟩ := rootedClosedBadAdvance x.property
  exact ⟨⟨⟨D,q,good⟩,rooted⟩,step⟩

inductive BadTrace {R : Root} {k : Nat} {hk : 1 < k} :
    Nat → SourceBadCfg R k hk → SourceBadCfg R k hk → Prop where
  | nil (x : SourceBadCfg R k hk) : BadTrace 0 x x
  | cons {n : Nat} {x y z : SourceBadCfg R k hk} :
      BadEdge x y → BadTrace n y z → BadTrace (n + 1) x z

/-- Relational finite existence only: not a choice of executable compiler or PR driver. -/
theorem everyFiniteBadTrace {R : Root} {k : Nat} {hk : 1 < k} (n : Nat) :
    ∀ x : SourceBadCfg R k hk, ∃ y, BadTrace n x y := by
  induction n with
  | zero => intro x; exact ⟨x,.nil x⟩
  | succ n ih =>
    intro x
    obtain ⟨y,e⟩ := badEdgeTotal x
    obtain ⟨z,t⟩ := ih y
    exact ⟨z,.cons e t⟩

/-- It suffices to assign descending quotes to actual same-root, reachable bad
states. Neither a quote on arbitrary commands nor construction of an infinite
stream is needed for this implication. -/
theorem noBadCfgOfQuote {R : Root} {k : Nat} {hk : 1 < k} {Q : Type}
    (lt : Q → Q → Prop) (wf : WellFounded lt) (quote : SourceBadCfg R k hk → Q)
    (debits : ∀ x y, BadEdge x y → lt (quote y) (quote x))
    (x : SourceBadCfg R k hk) : False := by
  refine wf.induction (C := fun q => ∀ c : SourceBadCfg R k hk, quote c = q → False) (quote x) ?_ x rfl
  intro q ih c eq
  obtain ⟨next,edge⟩ := badEdgeTotal c
  exact ih (quote next) (eq ▸ debits c next edge) next rfl


/-- The certificate carrier may include source-authenticated history and live
receipts. It need not be reconstructible from the erased or typed command.
Only a funded *actual* successor from each admitted certificate is required. -/
theorem noFundedBadStart {R : Root} {k : Nat} {hk : 1 < k} {H Q : Type}
    (lt : Q → Q → Prop) (wf : WellFounded lt)
    (current : H → SourceBadCfg R k hk) (quote : H → Q)
    (advance : ∀ h : H, ∃ j : H,
      BadEdge (current h) (current j) ∧ lt (quote j) (quote h))
    (start : H) : False := by
  refine wf.induction (C := fun q => ∀ h : H, quote h = q → False) (quote start) ?_ start rfl
  intro q ih h eq
  obtain ⟨j,_,strict⟩ := advance h
  exact ih (quote j) (eq ▸ strict) j rfl

#print axioms everyFiniteBadTrace
#print axioms noFundedBadStart
#print axioms noBadCfgOfQuote
end StockLazyUnifiedFront
