import OrdinalAnalysis.Adapters
import PRALogic.Completeness
import OrdinalAnalysisAdaptersPRA436.Certificates
import OrdinalAnalysisAdaptersPRA436.QuantifiedCertificates

/-! The actual free-variable quantifier-free PRA calculus, with its
full arbitrary-model soundness and completeness. This profile does not
claim a numerical proof printer or an ordinal notation for PRA. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPRA436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open Aperture.PRA Aperture.PRA.Object

structure Judgment where
  context : List Fm
  conclusion : Fm

def presentation : JudgmentPresentation where
  name := "Free-variable quantifier-free PRA"
  Formula := Fm
  Judgment := Judgment
  closed p := ⟨[],p⟩
  derives j := Derives plain j.context j.conclusion

def allModelTruth (j : Judgment) : Prop :=
  Consequence plain j.context j.conclusion

def standardTruth (j : Judgment) : Prop :=
  ∀ ν : Nat → Nat, Assume ν j.context → j.conclusion.holds ν

theorem allModelSoundness :
    Capability.Derivation.ImplicitObjectSoundness presentation allModelTruth := by
  intro j d
  exact characterization.mp d

theorem allModelCompleteness :
    Capability.Derivation.ImplicitObjectCompleteness presentation allModelTruth := by
  intro j h
  exact complete h

theorem exactConsequence (j : Judgment) :
    presentation.derives j ↔ allModelTruth j :=
  ⟨allModelSoundness j,allModelCompleteness j⟩

theorem standardSoundness :
    Capability.Derivation.ImplicitObjectSoundness presentation standardTruth := by
  intro j d ν h
  exact sound d (M:=Nat) (fun _ a => False.elim a) ν h

theorem consistent : ¬ presentation.derives (presentation.closed Fm.bot) := by
  intro d
  exact standardSoundness ⟨[],.bot⟩ d (fun _ => 0) (fun _ h => False.elim (List.not_mem_nil h))

def profile : Profile ⟨"PRA", "free-variable quantifier-free proof calculus", none⟩ Unit := ⟨()⟩
abbrev SoundDictionary (_ : Unit) := Capability.Derivation.ImplicitObjectSoundness presentation allModelTruth
abbrev CompleteDictionary (_ : Unit) := Capability.Derivation.ImplicitObjectCompleteness presentation allModelTruth
abbrev StandardDictionary (_ : Unit) := Capability.Derivation.ImplicitObjectSoundness presentation standardTruth

instance providesSound : Provides profile SoundDictionary := provide _ _ allModelSoundness
instance providesComplete : Provides profile CompleteDictionary := provide _ _ allModelCompleteness
instance providesStandard : Provides profile StandardDictionary := provide _ _ standardSoundness

example : Capability.Derivation.LiteralObjectDerivation presentation
    (presentation.closed (.eq Tm.zero Tm.zero)) := Derives.refl _
example : Provides profile CompleteDictionary := inferInstance

#print axioms allModelSoundness
#print axioms allModelCompleteness
#print axioms exactConsequence
#print axioms standardSoundness
#print axioms consistent
end OrdinalAnalysisAdaptersPRA436
