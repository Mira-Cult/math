import OrdinalAnalysis.CertificateCompilation
import L2Logic.SubsystemCertificates
import OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
import OrdinalAnalysisAdaptersACA0436.Certificates
import OrdinalAnalysisAdaptersAnalytical436.Systems

/-! Search terms · subsystem inclusion | certificate translation | coded model reduct
Proof trees travel up the inclusion and model valuations travel down.
All five systems use the same two-sorted formula language. -/
set_option autoImplicit false
namespace OrdinalAnalysis.Subsystems
open L2Logic L2Logic.L2
open OrdinalAnalysisAdaptersAnalytical436
open OrdinalAnalysisAdaptersACA0436.Certificates (noExtra)
open Capability.Derivation

abbrev restricted := OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.calculus
abbrev aca := OrdinalAnalysisAdaptersACA0436.Certificates.calculus

def enableWKL : SyntacticProofTranslation (restricted false) (restricted true) id :=
  ⟨fun c _ => c, fun _ _ => RCA0.toWKL⟩

def rcaToACA : SyntacticProofTranslation (restricted false) aca id :=
  ⟨fun c _ => ACA0.Certificate.expand RCA0.expandDelta c, fun _ _ => RCA0.toACA noExtra⟩

def extendACA (T : Spec) : SyntacticProofTranslation aca (calculus T) id :=
  ⟨fun c _ => c, fun _ _ => ACA0.Certificate.weakenExtra
    (S := noExtra) (T := T.extra) (fun _ h => False.elim h)⟩

/-- Syntax is covariant in these inclusions. The valuation maps below
go in the opposite direction. Neither assertion requires conservation. -/
inductive Route
  | rcaWkl | rcaAca | acaAtr | acaPi

namespace Route

def small : Route → Calculus
  | .rcaWkl | .rcaAca => restricted false
  | .acaAtr | .acaPi => aca

def large : Route → Calculus
  | .rcaWkl => restricted true
  | .rcaAca => aca
  | .acaAtr => calculus atr
  | .acaPi => calculus pi11

variable (r : Route)

def includeFormula : r.small.Formula → r.large.Formula := by cases r <;> exact id
def includeGoal : r.small.Judgment → r.large.Judgment := by cases r <;> exact id

theorem closed : ClosedTranslation r.small r.large r.includeFormula r.includeGoal := by
  cases r <;> exact fun _ => rfl

def translation : SyntacticProofTranslation r.small r.large r.includeGoal :=
  match r with
  | .rcaWkl => enableWKL
  | .rcaAca => rcaToACA
  | .acaAtr => extendACA atr
  | .acaPi => extendACA pi11

theorem preserved : SyntacticPreservation r.small r.large r.includeGoal :=
  r.translation.preservation

def transformation (j : r.small.Judgment) :
    Capability.Derivation.ProofTransformation r.small.Proof r.large.Proof
      (fun p => r.small.accepts p j) (fun q => r.large.accepts q (r.includeGoal j)) :=
  r.translation.transformation j

theorem proofExists :
    Capability.Derivation.ProofExistence (r.small.Proof × r.small.Judgment) r.large.Proof
      (fun x => r.small.accepts x.1 x.2) (fun x q => r.large.accepts q (r.includeGoal x.2)) :=
  r.translation.proofExists

theorem sourceExact : CheckerExact r.small := by
  cases r
  · exact OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.checkerExact false
  · exact OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.checkerExact false
  · exact OrdinalAnalysisAdaptersACA0436.Certificates.checkerExact
  · exact OrdinalAnalysisAdaptersACA0436.Certificates.checkerExact

abbrev compiler := r.translation.checkedCompiler r.sourceExact

theorem domain : Capability.Reduction.CompilerExactDomain
    (fun x : r.small.Proof × r.small.Judgment => r.small.accepts x.1 x.2)
    r.compiler.compile := r.compiler.exact

theorem output : Capability.Reduction.CompilerOutputSound
    (fun (x : r.small.Proof × r.small.Judgment) d => r.large.accepts d (r.includeGoal x.2))
    r.compiler.compile := r.compiler.sound

def smallSem : CalculusSemantics r.small :=
  match r with
  | .rcaWkl | .rcaAca => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.semantics false
  | .acaAtr | .acaPi => OrdinalAnalysisAdaptersACA0436.Certificates.semantics

def largeSem : CalculusSemantics r.large :=
  match r with
  | .rcaWkl => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.semantics true
  | .rcaAca => OrdinalAnalysisAdaptersACA0436.Certificates.semantics
  | .acaAtr => semantics atr
  | .acaPi => semantics pi11

def forgetExtension (T : Spec) (m : CodedModelValuation T) :
    OrdinalAnalysisAdaptersACA0436.Certificates.CodedModelValuation :=
  ⟨m.roster, m.truth, m.compositional, T.arithmetic _ _ m.model, m.nums, m.sets⟩

/-- Keep the same roster, truth predicate and both variable assignments. -/
def reduct : r.largeSem.Model → r.smallSem.Model :=
  match r with
  | .rcaWkl => fun m =>
      ⟨m.roster, m.truth, m.compositional, ⟨m.model.1, by simp⟩, m.nums, m.sets⟩
  | .rcaAca => fun m =>
      ⟨m.roster, m.truth, m.compositional, RCA0.arithmeticModel m.compositional m.comprehension,
        m.nums, m.sets⟩
  | .acaAtr => forgetExtension atr
  | .acaPi => forgetExtension pi11

def readFormula : r.large.Formula → r.small.Formula := by cases r <;> exact id
def readGoal : r.large.Judgment → r.small.Judgment := by cases r <;> exact id

theorem formulaPreserved :
    FormulaSemanticPreservation r.largeSem r.smallSem r.reduct r.readFormula := by
  cases r <;> exact fun _ _ h => h

theorem formulaReflected :
    FormulaSemanticReflection r.largeSem r.smallSem r.reduct r.readFormula := by
  cases r <;> exact fun _ _ h => h

theorem judgmentPreserved :
    JudgmentSemanticPreservation r.largeSem r.smallSem r.reduct r.readGoal := by
  cases r <;> exact fun _ _ h => h

theorem judgmentReflected :
    JudgmentSemanticReflection r.largeSem r.smallSem r.reduct r.readGoal := by
  cases r <;> exact fun _ _ h => h

end Route

/-- Both predicates and the equivalence premise are part of the formula.
The index checks only syntax and freshness, never truth or provability. -/
abbrev DeltaIndex := {d : RCA0.DeltaData // d.Valid}

def deltaSentence (i : DeltaIndex) := i.val.formula

def restrictedProducer (wkl : Bool) :
    UniformProofFamily (restricted wkl).accepts deltaSentence :=
  ⟨fun i => ACA0.Certificate.extra (deltaSentence i),
    fun i => ⟨trivial, Or.inl ⟨i.val,i.property,rfl⟩, rfl⟩⟩

theorem restrictedFamily (wkl : Bool) :
    Capability.Derivation.ProofFamily (restricted wkl).accepts deltaSentence :=
  (restrictedProducer wkl).existsProof

def acaProducer : UniformProofFamily aca.accepts deltaSentence :=
  ⟨fun i => RCA0.deltaProof i.val, fun i => RCA0.deltaProof_accepts noExtra i.property⟩

theorem acaFamily : Capability.Derivation.ProofFamily aca.accepts deltaSentence :=
  acaProducer.existsProof

def extensionProducer (T : Spec) : UniformProofFamily (calculus T).accepts deltaSentence :=
  ⟨fun i => RCA0.deltaProof i.val, fun i => RCA0.deltaProof_accepts T.extra i.property⟩

theorem extensionFamily (T : Spec) :
    Capability.Derivation.ProofFamily (calculus T).accepts deltaSentence :=
  (extensionProducer T).existsProof

/-- The source leaf itself always fails the ACA₀ checker. Expansion
produces the same accepted tree as the direct ACA₀ family. -/
theorem expansionRequired (i : DeltaIndex) :
    let p := (restrictedProducer false).produce i
    let j := deltaSentence i
    (restricted false).checks p j = true ∧ aca.checks p j = false ∧
      rcaToACA.transform p j = acaProducer.produce i ∧
      aca.checks (rcaToACA.transform p j) j = true := by
  have source := OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.checkerRecognizes false
    _ _ ((restrictedProducer false).accepted i)
  refine ⟨source, rfl, ?_, OrdinalAnalysisAdaptersACA0436.Certificates.checkerRecognizes
    _ _ (rcaToACA.sound _ _ ((restrictedProducer false).accepted i))⟩
  change RCA0.expandDelta i.val.formula = RCA0.deltaProof i.val
  simp only [RCA0.expandDelta, RCA0.readDeltaFormula]

/-- A free set parameter different from the comprehension output. -/
example : Nonempty DeltaIndex :=
  ⟨⟨⟨0,1,.mem (.var 0) 0,.mem (.var 0) 0⟩, by
    apply (RCA0.DeltaData.validbExact _).mp
    decide⟩⟩
end OrdinalAnalysis.Subsystems
