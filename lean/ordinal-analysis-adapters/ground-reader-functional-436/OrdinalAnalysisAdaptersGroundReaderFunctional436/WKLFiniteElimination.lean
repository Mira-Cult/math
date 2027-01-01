import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLMajorantCode
import OrdinalAnalysisAdaptersGroundReaderFunctional436.OracleEnvelope
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary
open Ground.Elementary.Functional

theorem strongValuesAppend {xs ys : List Ty} {a b : Values xs} {c d : Values ys}
    (h : StrongValues a b) (k : StrongValues c d) :
    StrongValues (a.append c) (b.append d) := by
  induction a with
  | nil=>cases b; exact k
  | cons t ts ih=>cases b; exact ⟨h.1,ih h.2⟩

namespace WKLFinite
open Ground.Negative.WKLSimple L2Logic.L2

noncomputable def contextWitnessValue : Values (contextWitness [simpleSentence]) :=
  semanticWitness.append Values.nil

def contextMajorant (Γ : List Ty) : Pack Γ (contextWitness [simpleSentence]) :=
  (majorantPack Γ).append Pack.nil

theorem contextMajorantStrong {Γ : List Ty} (f : F) (ρ : DEnv Γ) :
    StrongValues contextWitnessValue ((contextMajorant Γ).den f ρ) := by
  unfold contextWitnessValue contextMajorant
  rw [Pack.den_append]
  exact strongValuesAppend (semanticWitnessMajor f ρ) trivial

/-- The actual sequent request for the single WKL premise satisfies its
literal Dialectica matrix. Its concrete higher-type challenge is
majorizable by the syntax-directed majorant of that very request. -/
theorem contextValid {Γ : List Ty} {p : Form}
    (d : SequentCode Γ [simpleSentence] p) (e : Env Γ)
    (f g : F) (hf : Strong FTy f g) (ρ δ : DEnv Γ) (hρ : StrongEnv ρ δ)
    (c cs : Values (shape p).counter) (hc : StrongValues c cs) :
    contextHolds (e.den f ρ) [simpleSentence] contextWitnessValue
      (d.requestValue f ρ contextWitnessValue c) := by
  let q := d.requestValue f ρ contextWitnessValue c
  let qs := Values.call (contextWitness [simpleSentence]++(shape p).counter)
    (contextCounter [simpleSentence]) (d.request.major.den g δ)
    (((contextMajorant Γ).den g δ).append cs)
  have hq : StrongValues q qs :=
    strongCall _ _ (d.request.strongMajor f g hf ρ δ hρ)
      (strongValuesAppend (contextMajorantStrong g δ) hc)
  change Values CTypes at q qs
  have hv := selectedWitnessValid (e.den f ρ) q qs hq
  change contextHolds _ [simpleSentence] (semanticWitness.append Values.nil) q
  have eq : q=q.append (Values.nil : Values []) := by
    cases q with
    | cons T rest=>
      cases rest with
      | cons a rest=>
        cases rest with
        | cons h tail=>cases tail; rfl
  rw [eq]
  exact (contextHolds_cons _ _ [] semanticWitness Values.nil q Values.nil).mpr ⟨hv,trivial⟩

theorem selectedOutputValid {Γ : List Ty} {p : Form}
    (d : SequentCode Γ [simpleSentence] p) (e : Env Γ) (valid : d.Valid e)
    (f g : F) (hf : Strong FTy f g) (ρ δ : DEnv Γ) (hρ : StrongEnv ρ δ)
    (c cs : Values (shape p).counter) (hc : StrongValues c cs) :
    holds (e.den f ρ) p (d.outValue f ρ contextWitnessValue) c :=
  valid f ρ contextWitnessValue c (contextValid d e f g hf ρ δ hρ c cs hc)

/-- Compile an elementary bound for the actual conclusion witnesses,
not the uncomputable premise witness itself. -/
def outputMajor {Γ : List Ty} {p : Form} (d : SequentCode Γ [simpleSentence] p) :
    Pack Γ (shape p).witness :=
  Pack.call (contextWitness [simpleSentence]) (shape p).witness d.out.major (contextMajorant Γ)

theorem outputMajorSound {Γ : List Ty} {p : Form}
    (d : SequentCode Γ [simpleSentence] p) (f g : F) (hf : Strong FTy f g)
    (ρ δ : DEnv Γ) (hρ : StrongEnv ρ δ) :
    StrongValues (d.outValue f ρ contextWitnessValue) ((outputMajor d).den g δ) := by
  unfold outputMajor SequentCode.outValue
  rw [Pack.den_call]
  exact strongCall _ _ (d.out.strongMajor f g hf ρ δ hρ) (contextMajorantStrong g δ)

theorem envelopeStrong (f : F) : Strong FTy f (Ground.Small.Op.val Ground.RelativeFrontend.envelope f) := by
  intro x y h
  have a:=Ground.RelativeFrontend.envelopeIncreasing f x y h
  have b:=(Ground.RelativeFrontend.envelopeDominates f x).1
  exact ⟨Nat.le_trans b a,a⟩

#print axioms contextValid
#print axioms outputMajor
#print axioms outputMajorSound
end WKLFinite
end Ground.Elementary
