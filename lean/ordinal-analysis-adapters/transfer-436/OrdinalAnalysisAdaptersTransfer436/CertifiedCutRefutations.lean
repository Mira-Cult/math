import OrdinalAnalysisAdaptersTransfer436.CertifiedCuts
import OrdinalAnalysis.ScopedRefutation
import OrdinalAnalysis.RefutationCriteria

/-! Exact-rank selection from the positive certified finite Buchholz cut
family is impossible on the whole union notation, even with host-level
realization, although the same certified cuts are strictly cofinal. -/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysis.Positions.CertifiedCuts.Refutations
open OrdinalAnalysis OrdinalAnalysis.Adapters OrdinalAnalysis.Scoped
open OrdinalAnalysis.Positions Bounded

abbrev Name := Presentation.union.names.order.Carrier
abbrev Program := {p : Input // check p = true}

structure RankPresentation where
  nameRank : Name → Level
  programRank : Program → Level

def rankPresentation : RankPresentation :=
  ⟨fun a => denote .union a.val, fun p => level p.val.1⟩

def sourcePresentation : JudgmentPresentation where
  name := "Pi11-CA0"
  Formula := L2Logic.L2.Form
  Judgment := L2Logic.L2.Form
  closed := id
  derives := L2Logic.Pi11CA0.Derives

abbrev Site := Scope RankPresentation (Type) Unmeasured

def site : Site :=
  ⟨.component sourcePresentation, rankPresentation, Program,
    .unmeasured, .host, none⟩

abbrev EveryRank (s : Site) :=
  Capability.Calibration.ExactRankSelector (fun _ : Name → Program => True)
    s.presentation.nameRank s.presentation.programRank Eq

def key : AdapterKey := ⟨"Pi11-CA0", "positive finite certified Buchholz cuts on all union names", none⟩

theorem missingName : ∃ a : Name, ∀ p : Program,
    site.presentation.nameRank a ≠ site.presentation.programRank p := by
  obtain ⟨z,_,hz,missing⟩ := missesZero
  obtain ⟨a,ha⟩ := ((Bounded.range .union).exact z).mp hz
  refine ⟨a,?_⟩
  intro p e
  have eq : z = level p.val.1 := ha.trans e
  apply missing p.val
  rw [eq]
  exact ⟨p.property,read_level p.val.1⟩

scoped instance everyRankRefuted : RefutedAt site key EveryRank := by
  obtain ⟨a,h⟩ := missingName
  apply installRefutation _ _ _
  exact Capability.Calibration.noExactRankSelectorOfMissingName a h

open scoped OrdinalAnalysis.Positions.CertifiedCuts.Refutations in
theorem exactSeparation :
    Capability.Calibration.CofinalAttainment verifier calibration ∧
      (EveryRank site → False) :=
  ⟨cofinal,readRefutation site key EveryRank⟩

#print axioms missingName
#print axioms everyRankRefuted
#print axioms exactSeparation
end OrdinalAnalysis.Positions.CertifiedCuts.Refutations
