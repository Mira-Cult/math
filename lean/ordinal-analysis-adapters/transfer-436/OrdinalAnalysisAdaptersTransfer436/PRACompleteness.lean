import OrdinalAnalysis.CertificateCompilation
import OrdinalAnalysisAdaptersPRA436
import PRALogic.Discharge

/-!
# Free-variable PRA certificates and term models

Search terms · semantic completeness | canonical countermodel | term algebra |
finite-context validity | quotient model

The class of all PRA models on arbitrary small carriers lives above the
universe of `CalculusSemantics.Model`. Use the original term model indexed
by each consistent finite context. The separating valuation is already
available as `Stage.names` in the proof of `Aperture.PRA.Object.complete`.
-/

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPRA436.TermModels
open OrdinalAnalysis OrdinalAnalysis.Adapters
open Aperture.PRA Aperture.PRA.Object
open OrdinalAnalysisAdaptersPRA436.Certificates

/-- A model includes a valuation of *all* free variables. -/
def termSemantics : CalculusSemantics calculus where
  Model := (s : Stage plain) × (Nat → s.World)
  formula m p := p.holds m.2
  judgment m j := Assume m.2 j.context → j.conclusion.holds m.2

theorem inhabitedModels : Nonempty termSemantics.Model :=
  let s : Stage plain := ⟨[],consistent⟩
  ⟨s,s.names⟩

theorem adequate (j : calculus.Judgment) :
    CalculusSemantics.Validity calculus termSemantics (fun _ => True) j ↔
      consequence j := by
  constructor
  · intro valid
    apply characterization.mp
    by_cases e : Consistent plain (j.conclusion.neg :: j.context)
    · let s : Stage plain := ⟨_,e⟩
      have a : Assume s.names j.context :=
        fun q h => s.inhabitedContext q (List.mem_cons_of_mem _ h)
      have n := s.inhabitedContext j.conclusion.neg (List.mem_cons_self ..)
      exact False.elim (((j.conclusion.holdsNeg _).mp n) (valid ⟨s,s.names⟩ trivial a))
    · exact .classical (Classical.byContradiction e)
  · rintro h ⟨s,ν⟩ _
    exact h s.World s.satisfies ν

theorem sound :
    Capability.Derivation.SemanticSoundness calculus termSemantics (fun _ => True) :=
  fun p j h => (adequate j).mpr (consequenceSound p j h)

theorem complete :
    Capability.Derivation.SemanticCompleteness calculus termSemantics (fun _ => True) :=
  fun j h => consequenceComplete j ((adequate j).mp h)

def profile : Profile ⟨"PRA","finite certificates, all term models",none⟩
    (CalculusSemantics calculus) := ⟨termSemantics⟩

instance providesComplete : Provides profile
    (fun S => Capability.Derivation.SemanticCompleteness calculus S (fun _ => True)) :=
  provide _ _ complete

end OrdinalAnalysisAdaptersPRA436.TermModels

namespace OrdinalAnalysisAdaptersPRA436.Discharge
open OrdinalAnalysis Aperture.PRA Aperture.PRA.Object Aperture.PRA.Object.Certificates
open OrdinalAnalysisAdaptersPRA436.Certificates TermModels

def translation :
    Capability.Derivation.SyntacticProofTranslation calculus calculus discharge where
  transform d j := closeProof j.context j.conclusion d
  sound _ _ h := accepted_close h

abbrev compiler := translation.checkedCompiler checkerExact

theorem domain : Capability.Reduction.CompilerExactDomain
    (fun x : calculus.Proof × calculus.Judgment => calculus.accepts x.1 x.2)
    compiler.compile := compiler.exact

theorem output : Capability.Reduction.CompilerOutputSound
    (fun (x : calculus.Proof × calculus.Judgment) d => calculus.accepts d (discharge x.2))
    compiler.compile := compiler.sound

theorem preserves : Capability.Derivation.SyntacticPreservation calculus calculus discharge :=
  translation.preservation

theorem closed : Capability.Derivation.ClosedTranslation calculus calculus id discharge :=
  fun _ => rfl

theorem judgmentIff (m : termSemantics.Model) (j : calculus.Judgment) :
    termSemantics.judgment m (discharge j) ↔ termSemantics.judgment m j := by
  refine Iff.trans ?_ (chain_iff m.2 j.context j.conclusion)
  exact ⟨fun h => h (fun _ e => False.elim (List.not_mem_nil e)),fun h _ => h⟩

theorem forward : Capability.Derivation.JudgmentSemanticPreservation
    termSemantics termSemantics id discharge := fun m j => (judgmentIff m j).mpr

theorem backward : Capability.Derivation.JudgmentSemanticReflection
    termSemantics termSemantics id discharge := fun m j => (judgmentIff m j).mp

theorem reflects : Capability.Derivation.SyntacticReflection calculus calculus discharge := by
  rintro j ⟨p,h⟩
  exact TermModels.complete j (fun m _ => backward m j (TermModels.sound p _ h m trivial))

theorem conserves (fragment : calculus.Judgment → Prop) :
    Capability.Derivation.FragmentConservation calculus calculus discharge fragment :=
  reflects.conservation fragment

def transform (j : calculus.Judgment) :
    Capability.Derivation.ProofTransformation calculus.Proof calculus.Proof
      (fun p => calculus.accepts p j) (fun d => calculus.accepts d (discharge j)) :=
  translation.transformation j

theorem existence :
    Capability.Derivation.ProofExistence calculus.Judgment calculus.Proof
      (fun j => calculus.Derivable (discharge j)) (fun j p => calculus.accepts p j) :=
  ⟨reflects⟩

abbrev Slot := (Γ : List Fm) × Fin Γ.length

def selector (i : Slot) : calculus.Judgment := discharge ⟨i.1,i.1.get i.2⟩

def producer : Capability.Derivation.UniformProofFamily calculus.accepts selector :=
  ⟨fun i => (projection i.1 i.2).proof,fun i => (projection i.1 i.2).accepted⟩

theorem family : Capability.Derivation.ProofFamily calculus.accepts selector :=
  producer.existsProof

example : calculus.checks (producer.produce ⟨[.bot,.eq .zero .zero],1⟩)
    ⟨[],.imp (.eq .zero .zero) (.imp .bot (.eq .zero .zero))⟩ = true :=
  checkerRecognizes _ _ (producer.accepted ⟨[.bot,.eq .zero .zero],1⟩)

end OrdinalAnalysisAdaptersPRA436.Discharge

namespace OrdinalAnalysisAdaptersPRA436.TermModels
open OrdinalAnalysis Aperture.PRA.Object

/-- A free-variable renaming with a specified retraction. The receiving
valuation can be extended arbitrarily away from the image. -/
def pull (back : Nat → Nat) (m : termSemantics.Model) : termSemantics.Model :=
  ⟨m.1, m.2 ∘ back⟩

theorem renameIff (f back : Nat → Nat) (h : Function.LeftInverse back f)
    (m : termSemantics.Model) (p : Fm) :
    termSemantics.formula (pull back m) (p.sub (Tm.var ∘ f)) ↔
      termSemantics.formula m p := by
  refine (Fm.holdsSub (m.2 ∘ back) (Tm.var ∘ f) p).trans ?_
  have agree : (fun i => ((Tm.var ∘ f) i).val (m.2 ∘ back)) = m.2 := by
    funext i
    exact congrArg m.2 (h i)
  rw [agree]
  exact Iff.rfl

theorem renamePreserves (f back : Nat → Nat) (h : Function.LeftInverse back f) :
    Capability.Derivation.FormulaSemanticPreservation termSemantics termSemantics
      (pull back) (Fm.sub (Tm.var ∘ f)) :=
  fun m p => (renameIff f back h m p).mpr

theorem renameReflects (f back : Nat → Nat) (h : Function.LeftInverse back f) :
    Capability.Derivation.FormulaSemanticReflection termSemantics termSemantics
      (pull back) (Fm.sub (Tm.var ∘ f)) :=
  fun m p => (renameIff f back h m p).mp

end OrdinalAnalysisAdaptersPRA436.TermModels
