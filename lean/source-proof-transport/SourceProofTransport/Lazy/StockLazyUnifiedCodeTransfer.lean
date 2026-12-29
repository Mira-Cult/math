import SourceProofTransport.Lazy.StockLazyUnifiedCodeInstances

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack eval visible pullNames tag)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Logical compatibility of two occurrences, at exactly the same
physically selected term. There is no lift from Signed equality. -/
def SameUseCoverage {s : Nat} (provider consumer : ActualInstances R k s) : Prop :=
  ∀ {t : E}, t.kind k [] = some (.obj s) → ∀ y,
    consumer.authorized t y → ∃ x, provider.authorized t x ∧ Included (provider.candidate x) (consumer.candidate y)

theorem selected_owner_transfer {s : Nat} {P Q : ActualInstances R k s}
    (coverage : SameUseCoverage P Q) : Included (selectedAlls (hk:=hk) P) (selectedAlls (hk:=hk) Q) := by
  intro C a core tested
  cases core with
  | family hf ha tail g =>
    change selectionTest (hk:=hk) P (.family hf ha tail g) at tested
    change selectionTest (hk:=hk) Q (.family hf ha tail g)
    simp only [selectionTest] at tested ⊢
    split at tested
    · rename_i same
      cases same
      simp only [↓reduceDIte] at tested ⊢
      intro D w t ht y authority q receipt
      obtain ⟨x,chosen,align⟩ := coverage ht y authority
      exact tested w ht x chosen q (cross_neg_antitone align receipt)
    · contradiction
  | _ => exact tested

/-- The selected-family refinement does not compare all semantic
objects sharing a printed tag. Only the scopes' evaluations of the
same actual admitted syntax enter this coverage hypothesis. -/
theorem code_owner_transfer {s : Nat} {a b : E}
    (ρ₁ ρ₂ : Objects (CoreTests R k)) (σ₁ σ₂ : Stack (CoreTests R k))
    (compatible : ∀ {t : E}, t.kind k [] = some (.obj s) →
      Included (eval (crossAlgebra R k hk) ρ₁ σ₁ (E.plug t 0 a)).2
               (eval (crossAlgebra R k hk) ρ₂ σ₂ (E.plug t 0 b)).2) :
    Included (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ₁ σ₁ s a))
             (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ₂ σ₂ s b)) := by
  apply selected_owner_transfer
  intro t ht y real
  refine ⟨markedSyntax R k s t,marked_syntax_tag R k s t,?_⟩
  change tag s y = t at real
  change Included (eval (crossAlgebra R k hk) ρ₁ σ₁ (E.plug (tag s (markedSyntax R k s t)) 0 a)).2
    (eval (crossAlgebra R k hk) ρ₂ σ₂ (E.plug (tag s y) 0 b)).2
  rw [real,marked_syntax_tag]
  exact compatible ht

/-- An instance-specific read in either scope agrees if the two actual
compiler-origin object valuations and raw matrix specialize coherently.
This compares tested candidates, not closure bytes or owner receipts. -/
theorem consume_actual_common_family {C : Frame} {s : Nat} {a b t : E}
    (ρ₁ ρ₂ : Objects (CoreTests R k)) (σ₁ σ₂ : Stack (CoreTests R k))
    (compatible : ∀ {u : E}, u.kind k [] = some (.obj s) →
      Included (eval (crossAlgebra R k hk) ρ₁ σ₁ (E.plug u 0 a)).2
               (eval (crossAlgebra R k hk) ρ₂ σ₂ (E.plug u 0 b)).2)
    (ht : t.kind k [] = some (.obj s))
    (p : CCell R k C (pos (E.all s b)))
    (held : CrossPos (hk:=hk) (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ₁ σ₁ s a)) p) :
    CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ₂ σ₂ (E.plug t 0 b)).2 (.specOut t ht p) :=
  code_test_actual_spec ρ₂ σ₂ ht p (cross_pos_monotone (code_owner_transfer ρ₁ ρ₂ σ₁ σ₂ compatible) held)

#print axioms selected_owner_transfer
#print axioms code_owner_transfer
#print axioms consume_actual_common_family
end StockLazyUnifiedFront.ScopeCredit

