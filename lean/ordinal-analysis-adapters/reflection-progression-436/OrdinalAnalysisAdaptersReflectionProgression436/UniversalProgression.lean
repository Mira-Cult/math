import OrdinalAnalysisAdaptersReflectionProgression436.TotalityReflection
import L2Logic.ACA0FullSound
import OrdinalAnalysisAdaptersReflectionProgression436.ReflectionScope
import OrdinalAnalysis.Adapters

/-! The reflected fragment is the totality of every partial recursive
program in the existing evaluator, not a singleton consistency flag.
The iteration is sound in the standard full model at each finite stage.
No strict provability inclusion is asserted by the generic capability. -/
set_option autoImplicit false
namespace OrdinalProperties.Goodstein.Coded.ReflectionIteration
open OrdinalAnalysis PALogic.Spec.PA PALogic.PATrace L2Logic
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable

theorem stageSound (d : Aperture.Bridge.PR 3) (n : Nat) :
    L2.SentenceTrue (obj (stage d n)) := by
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    have refl : L2.SentenceTrue (reflection d n) :=
      (reflectionMeaning (stage d n) d).mpr (fun f _ pf =>
        L2Logic.ACA0.fullSound (T := axioms (stage d n)) (fun q eq=>by change q = obj (stage d n) at eq; rw [eq]; exact ih) pf)
    apply (ofPA_sentenceTrue_iff _).mpr
    intro env
    change (Form.and (stage d n) (reflectionPA (stage d n) d)).holds env
    rw [and_holds]
    exact ⟨(ofPA_sentenceTrue_iff _).mp ih env, (ofPA_sentenceTrue_iff _).mp refl env⟩

theorem stageDerivationSound (d : Aperture.Bridge.PR 3) (n : Nat) {f : L2.Form}
    (h : provable d n f) : L2.SentenceTrue f :=
  L2Logic.ACA0.fullSound (T := axioms (stage d n)) (fun q eq=>by change q = obj (stage d n) at eq; rw [eq]; exact stageSound d n) h

/-- Exact universal-program input, selected from the already verified
literal PR representation. Selection is not claimed to be a computable
compiler of PR source text. -/
noncomputable def universalFlag : Aperture.Bridge.PR 3 := Classical.choose literalFlag

theorem universalFlagExact : ∀ e x k, universalFlag.eval (v3 e x k) = flag e x k :=
  Classical.choose_spec literalFlag

theorem actualProgramMeaning (e : Nat) :
    L2.SentenceTrue (obj (programTotality universalFlag e)) ↔
      ∀ x, (eval (ofNat Code e) x).Dom := by
  rw [ofPA_sentenceTrue_iff]
  constructor
  · intro h
    exact (progFormulaExact universalFlag universalFlagExact e (fun _=>0)).mp (h _)
  · intro h a
    exact (progFormulaExact universalFlag universalFlagExact e a).mpr h

theorem actualReflectionProgression :
    Capability.Strength.ReflectionProgression Nat.lt (provable universalFlag)
      (fragment universalFlag) L2.SentenceTrue (reflection universalFlag) :=
  progression universalFlag

theorem actualStagesSound (n : Nat) (f : L2.Form) :
    provable universalFlag n f → L2.SentenceTrue f := stageDerivationSound universalFlag n

/-- Concrete zero program is in the actual reflected family and true. -/
theorem actualTotalExample :
    fragment universalFlag (obj (programTotality universalFlag (Encodable.encode Code.zero))) ∧
      L2.SentenceTrue (obj (programTotality universalFlag (Encodable.encode Code.zero))) := by
  refine ⟨⟨_,rfl⟩,(actualProgramMeaning _).mpr ?_⟩
  intro x
  rw [ofNat_encode]
  trivial

/-- The genuine universal machine family also contains a diverging
program, minimization of a constantly nonzero function. -/
theorem actualNonTotalExample :
    fragment universalFlag (obj (programTotality universalFlag (Encodable.encode (Code.rfind' (Code.const 1))))) ∧
      ¬ L2.SentenceTrue (obj (programTotality universalFlag (Encodable.encode (Code.rfind' (Code.const 1))))) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  intro h
  have q := (actualProgramMeaning _).mp h 0
  rw [ofNat_encode] at q
  simp [eval, Nat.unpaired, eval_const] at q
  obtain ⟨n,hn,_⟩ := Nat.rfind_dom.mp q
  simp at hn

/-- The progression has an actual successor and promotes its literal
predecessor reflection by an original object proof. -/
theorem initialPromotion : provable universalFlag 1 (reflection universalFlag 0) :=
  actualReflectionProgression.promotes 0 1 (Nat.zero_lt_succ _)

structure ReflectionData where
  d : Aperture.Bridge.PR 3

def profileKey : OrdinalAnalysis.Adapters.AdapterKey :=
  ⟨"ACA₀ + iterated uniform program-totality reflection", "canonical finite reflection progression", none⟩

noncomputable def profile : OrdinalAnalysis.Adapters.Profile profileKey ReflectionData :=
  ⟨⟨universalFlag⟩⟩

@[instance_reducible] noncomputable def progressionWitness :
    OrdinalAnalysis.Adapters.Provides profile (fun a =>
      Capability.Strength.ReflectionProgression Nat.lt (provable a.d)
        (fragment a.d) L2.SentenceTrue (reflection a.d)) :=
  OrdinalAnalysis.Adapters.provide profile _ actualReflectionProgression

#print axioms stageSound
#print axioms stageDerivationSound
#print axioms universalFlagExact
#print axioms actualProgramMeaning
#print axioms actualReflectionProgression
#print axioms actualTotalExample
#print axioms actualNonTotalExample
#print axioms progressionWitness
end OrdinalProperties.Goodstein.Coded.ReflectionIteration
