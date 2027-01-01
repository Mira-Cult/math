import OrdinalAnalysisAdaptersTransfer436.ProofCost
import OrdinalAnalysisAdaptersEditor436.StockEdits
import OrdinalAnalysisAdaptersTransfer436.StockScopes
import OrdinalAnalysisAdaptersTransfer436.HilbertScopes

/-!
# Sequent edits, proof bit costs and model-based proof existence

Search terms · Stock patch | zipper | issued edit | exact bit spectrum |
minimum witness width | term-model completeness | finite PRA context

The editor preserves a context and a whole sequent. Charging an encoded
proof instead uses a closed sentence. Neither contract counts physical
steps. Semantic completeness concerns arbitrary finite PRA hypotheses.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.SourceLaws
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability
open OrdinalAnalysis.Operational
open StockSponsor.Live.Gentzen (Input)
open OrdinalAnalysisAdaptersEditor436.StockEdits
open Z3Source

variable (g : Nat)

def sequents : JudgmentPresentation where
  name := "Stock sequents"
  Formula := Stock.Sentence (g+2)
  Judgment := Ctx × Seq
  closed a := (Ctx.empty (g+2), ⟨[], [a.val]⟩)
  derives j := j.1.length = g+2 ∧ ∃ p, infer j.1 p = some j.2

/-- At this ceiling the admitted input type presents all these judgments. -/
theorem matchesInput (j : Ctx × Seq) :
    (sequents g).derives j ↔ ∃ i : Input (g+2), judge i = some j := by
  constructor
  · rintro ⟨len, p, ok⟩
    exact ⟨⟨by omega, ⟨j.1,p⟩,len,j.2,ok⟩,checked _⟩
  · rintro ⟨i,h⟩
    rw [checked] at h
    cases h
    exact ⟨i.len, i.root.original, i.ok⟩

abbrev S := sig (g+2)
abbrev Device := Target (S g) × Machine (S g)
def editor : Device g := ⟨target (k := g+2) (by omega), machine (g+2)⟩
def key : Adapters.AdapterKey := ⟨"Stock " ++ toString (g+2), "checked edits", none⟩

abbrev Patches := Scope (Device g) ((S g).Source → (S g).State → (S g).Port →
  (S g).Source → (S g).Source → Prop) Unmeasured
def patches : Patches g :=
  ⟨.component (sequents g), editor g, selected, .unmeasured, .host, none⟩
abbrev Actual (s : Patches g) := Reduction.ActualSourceEdit s.presentation.1 s.admitted
abbrev Preserved (s : Patches g) := Reduction.EditJudgmentPreservation s.presentation.1 s.admitted
abbrev Live (s : Patches g) := Reduction.EditScope s.presentation.2 s.admitted
abbrev TraceLaw (s : Patches g) :=
  Reduction.NonemptyEditHistory s.presentation.1 s.presentation.2 s.admitted
abbrev Law (C : Patches g → Prop) := At (patches g) (key g) (Fixed (patches g) C)

instance actualChange : Law g (Actual g) := install _ _ _ (actual (k := g+2) (by omega))
instance preserves : Law g (Preserved g) := install _ _ _ (judgment (k := g+2) (by omega))
instance inScope : Law g (Live g) := install _ _ _ (scope (g+2))
instance trace : Law g (TraceLaw g) := install _ _ _ (history (k := g+2) (by omega))

abbrev Sessions := Scope (Device g) ((S g).Source → (S g).State → Prop) Unmeasured
def sessions : Sessions g :=
  ⟨.component (sequents g), editor g, (machine (g+2)).invariant, .unmeasured, .host, none⟩
abbrev Final (s : Sessions g) :=
  Reduction.TerminalJudgmentPreserved s.presentation.1 s.presentation.2
instance stops : At (sessions g) (key g) (Fixed (sessions g) (Final g)) :=
  install _ _ _ (terminal (k := g+2) (by omega))

open CertificateCost ProofCost.Source
abbrev Costs := Scope ((Stock.stock (g+2)).Judgment → Pf → Nat)
  ((Stock.stock (g+2)).Judgment → Pf → Prop) Unmeasured
def costs : Costs g :=
  ⟨.component (.ofCalculus (Stock.stock (g+2))), typedCost (stockAt g).raw,
    accepted (C := Stock.stock (g+2)), .unmeasured, .host, none⟩
abbrev Minimum (s : Costs g) :=
  Resource.LeastWitnessCost s.admitted s.presentation (minimum s.admitted s.presentation)
abbrev Widths (s : Costs g) :=
  Resource.FeasibleCostEquivalence s.admitted s.presentation (rawValid (stockAt g).raw) (fun _ => bits)
instance leastWidth : At (costs g) (Stock.Selection.key g) (Fixed (costs g) (Minimum g)) :=
  install _ _ _ (leastBits (stockAt g))
instance spectrumExact : At (costs g) (Stock.Selection.key g) (Fixed (costs g) (Widths g)) :=
  install _ _ _ (sameSpectrum (stockAt g))

namespace Terms
open OrdinalAnalysisAdaptersPRA436.Certificates OrdinalAnalysisAdaptersPRA436.TermModels
abbrev Models := Scope (CalculusSemantics calculus) ((m : CalculusSemantics calculus) → m.Model → Prop) Unmeasured
def allTerms : Models :=
  ⟨.theory ArithmeticWitnesses.Selection.pra.native, termSemantics, fun _ _ => True,
    .unmeasured, .host, none⟩
abbrev Complete (s : Models) :=
  Derivation.SemanticCompleteness calculus s.presentation (s.admitted s.presentation)
instance proofExists : At allTerms ArithmeticWitnesses.Selection.pra.key (Fixed allTerms Complete) :=
  install _ _ _ complete
end Terms
end OrdinalAnalysisAdapters.SourceLaws
