import SourceProofTransport.Lazy.StockLazyUnifiedCrossFamily

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root construct)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockPreparedReady (Installed prepareStart prepareStartIff)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- This is data about the actual selected provider and actual resumption
state of a single pending request. The property does not assert that
each subsequent proof interaction decreases literal proof size. -/
structure ExactFiniteReady {C : Frame} (p : Pending R k C) (child : CCmd R k C) : Prop where
  finite :
    ∃ (t : Tree) (a : Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original),
      t.audit p.leaf.seal.request.context.length p.leaf.seal.request.target = true ∧
      prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy p.original p.leaf.exactRoof = some a ∧
      a.machine.typed.erase = StockLogicalBase.embed t ∧
      child = p.resume a

theorem exact_finite_ready (hk : 1 < k) {C : Frame} (p : Pending R k C) :
    ∃ child, p.attempt StockAllTheoryReadyUnified.policy = some child ∧ ExactFiniteReady p child := by
  have large : 1 < p.leaf.seal.request.context.length := by
    change 1 < p.leaf.request.context.length
    rw [p.leaf.exactHeight]
    exact hk
  obtain ⟨tree,audit,served,_⟩ := StockAllTheoryReadyUnified.all p.leaf.seal large
  have starts :
      (prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy p.original p.leaf.exactRoof).isSome = true := by
    exact (prepareStartIff p.leaf.seal StockAllTheoryReadyUnified.policy p.original p.leaf.exactRoof).trans
      (congrArg Option.isSome served)
  cases choice : prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
    p.original p.leaf.exactRoof with
  | none => simp [choice] at starts
  | some a =>
    have picked : a.reply = ⟨p.leaf.seal.request,StockLogicalBase.embed tree⟩ :=
      Option.some.inj (a.selected.symm.trans served)
    have erased : a.machine.typed.erase = StockLogicalBase.embed tree := by
      rw [a.machine.original,picked]
    exact ⟨p.resume a,p.attempt_exact _ a choice,⟨tree,a,audit,choice,erased,rfl⟩⟩

/-- The sibling provider (even one giving an extensionally equal proof)
does not replace the declared policy. Any actual successor of that
policy is exactly its one typed finite installation. -/
theorem exact_ready_of_attempt (hk : 1 < k) {C : Frame} (p : Pending R k C) (child : CCmd R k C)
    (actual : p.attempt StockAllTheoryReadyUnified.policy = some child) :
    ExactFiniteReady p child := by
  obtain ⟨actualChild,published,typed⟩ := exact_finite_ready hk p
  have eq : actualChild = child := Option.some.inj (published.symm.trans actual)
  exact eq ▸ typed

/-- Actual all-six leaf boundary. The remaining proof is exactly the
recursive literal-body judgment in the retained mounted ordered
environment. No accessibility oracle for arbitrary Ready states. -/
theorem actual_theory_ready_fund {C : Frame} {code : CCmd R k C}
    (p : Pending R k C) (actual : next hk code = .pending p)
    (literalIH : ∀ (tree : Tree)
      (a : Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original),
      tree.audit p.leaf.seal.request.context.length p.leaf.seal.request.target = true →
      prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy p.original p.leaf.exactRoof = some a →
      a.machine.typed.erase = StockLogicalBase.embed tree →
      accessible hk (p.resume a)) :
    accessible hk code := by
  apply advance_theory_accessible hk p actual
  intro child published
  obtain ⟨tree,a,audited,selected,exactTree,next⟩ :=
    (exact_ready_of_attempt hk p child published).finite
  rw [next]
  exact literalIH tree a audited selected exactTree

#print axioms exact_finite_ready
#print axioms exact_ready_of_attempt
#print axioms actual_theory_ready_fund
end StockLazyUnifiedFront.ScopeCredit

