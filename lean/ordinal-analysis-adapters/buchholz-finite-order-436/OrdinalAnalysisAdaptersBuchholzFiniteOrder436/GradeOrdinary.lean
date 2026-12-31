import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatGradeHostSurj
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatGradeHostFlatten
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.OrdinaryCutInclusions
import OrdinalAnalysisAdaptersBuchholzMathlib436.ExtendedSyntax
import OrdinalAnalysis.OrdinaryBHDirected
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail OrdinalAnalysis.CountableCollapse
open FiniteTrace.ClockNative ClassicalBuchholz.URemainder
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)
open Ordinal
open scoped Ordinal Cardinal
noncomputable section

def gradeTailCodec (K : Codes) (G : Grammar K) (g : Nat) :
    TailCodec K G (Codes.flatGrade g) (clockOperator g) (clockOperatorDilator g).support where
  encode:=gradeEncode K G g
  validEncoded:=gradeEncodeValid K G g
  supportExact:=gradeEncodeSupport K G g
  beforeExact:=gradeEncodeBefore K G g
  onto:=gradeEncodeSurj K G g

abbrev GradeNumerical (g : Nat) := A1 (Codes.combinedGrade g) (combinedGradeGrammar g)

def gradeRawArguments (g : Nat) :
    RawArguments (Codes.combinedGrade g) (combinedGradeGrammar g)
      (extendedFunctor (clockOperator g)) (extendedSupport _ (clockOperatorDilator g).support) :=
  prefixedRawArguments _ _ _ (combinedGradeGrammar g) (gradeTailCodec _ _ g)

def gradeSyntax (g : Nat) :
    OrdinaryBH.Syntax (extendedSupport _ (clockOperatorDilator g).support) (GradeNumerical g) :=
  (gradeRawArguments g).asSyntax

theorem gradeSyntaxSurj (g : Nat) : Function.Surjective (gradeSyntax g).label :=
  (gradeRawArguments g).decodeSurj

theorem gradeCountableActual (g : Nat) : CountablePreservation (clockOperator g) := by
  apply countedSum
  · intro A h
    change Countable (ULift Nat)
    infer_instance
  · apply countedIndex
    · change Countable (ULift Nat)
      infer_instance
    · intro d
      apply countedSum
      · exact countedHistory _
      · intro A h
        change Countable (ULift Unit)
        infer_instance

def gradeAmbient (g : Nat) := extendedAmbientLeast (clockOperator g) (clockOperatorDilator g) (gradeCountableActual g)

def gradeOwnCollapse (g : Nat) := (gradeSyntax g).asCollapse (gradeSyntaxSurj g)

def gradeOrdinaryEmbedding (g : Nat) : RelationalEmbedding (GradeNumerical g) ambientOrd :=
  (gradeSyntax g).embed (gradeAmbient g)

def gradeOrdinaryIso (g : Nat) :=
  extendedSyntaxIso (clockOperatorDilator g) (gradeCountableActual g) (gradeSyntax g) (gradeSyntaxSurj g)

def gradeSeparator (g : Nat) : (GradeNumerical g).Carrier :=
  (gradeRawArguments g).code Extended.separator

theorem gradeSeparatorCode (g : Nat) :
    (gradeSeparator g).val=Aperture.Batch.encode 1 0 := rfl

theorem gradeSeparatorValue (g : Nat) :
    (Ordinal.ToType.mk.symm ((gradeOrdinaryEmbedding g).embed (gradeSeparator g))).val=
      ClassicalBuchholz.unionBenchmark :=
  extendedSyntaxMarker (clockOperatorDilator g) (gradeCountableActual g) (gradeSyntax g)
    (gradeSeparator g) ((gradeRawArguments g).decodeCode Extended.separator)

theorem gradeBelowSeparatorExact (g : Nat) (x : ambientOrd.Carrier) :
    (∃ a : (GradeNumerical g).Carrier,(GradeNumerical g).lt a (gradeSeparator g) ∧
      (gradeOrdinaryEmbedding g).embed a=x) ↔
      (Ordinal.ToType.mk.symm x).val<ClassicalBuchholz.unionBenchmark :=
  extendedSyntaxBelowMarker (clockOperatorDilator g) (gradeCountableActual g) (gradeSyntax g)
    (gradeSyntaxSurj g) (gradeSeparator g) ((gradeRawArguments g).decodeCode Extended.separator) x

theorem fixedGradeSupport (g n : Nat) :
    OrdinaryBH.PreservesSupport (fixedToGrade g n) (fixedCutoffDilator g n).support
      (clockOperatorDilator g).support := by
  intro A x
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

def fixedGradeInclusion (g n : Nat) : RelationalEmbedding (FixedNumerical g n) (GradeNumerical g) :=
  (fixedSyntax g n (combinedGrammar g n)).induced (gradeSyntax g)
    (extendFunctorEmbedding (fixedToGrade g n))
    (extendedPreservesSupport _ (fixedGradeSupport g n)) (gradeSyntaxSurj g)

theorem fixedGradeInitial (g n : Nat) : (fixedGradeInclusion g n).InitialImage :=
  (fixedSyntax g n (combinedGrammar g n)).inducedInitial (gradeSyntax g)
    (extendFunctorEmbedding (fixedToGrade g n)) (extendedPreservesSupport _ (fixedGradeSupport g n))
    (gradeSyntaxSurj g) (fixedSyntaxSurj g n (combinedGrammar g n))
    (extendedInitial _ _ (fixedToGradeInitial g n _))

theorem fixedGradeCoherent (g n m : Nat) (h : n≤m) :
    (fixedInclusion g n m h).comp (fixedGradeInclusion g m)=fixedGradeInclusion g n := by
  have e : (fixedToFixed.{0} g n m h).comp (fixedToGrade g m)=fixedToGrade g n := by
    apply OrdinaryBH.embeddingExt
    intro A x
    exact fixedCoherent g n m h A x
  have e' : (extendFunctorEmbedding (fixedToFixed g n m h)).comp
      (extendFunctorEmbedding (fixedToGrade g m))=extendFunctorEmbedding (fixedToGrade g n) := by
    rw [←extendCompose,e]
  unfold fixedInclusion fixedGradeInclusion
  rw [OrdinaryBH.Syntax.inducedCompose]
  congr 1

/-- Every original admitted all-width code belongs to an actual fixed-width
cut image. The embeddings are the same coherent maps used above. -/
theorem gradeNumericalExhaust (g : Nat) (b : (GradeNumerical g).Carrier) :
    ∃ n, ∃ a : (FixedNumerical g n).Carrier,(fixedGradeInclusion g n).embed a=b := by
  apply OrdinaryBH.Syntax.inducedDirectedExhaust (gradeSyntax g) (gradeSyntaxSurj g)
    (fun n => CutSupport g n) (fun n => fixedSyntax g n (combinedGrammar g n))
    (fun n => extendFunctorEmbedding (fixedToGrade g n))
    (fun n => extendedPreservesSupport _ (fixedGradeSupport g n))
    (fun n => fixedSyntaxSurj g n (combinedGrammar g n))
  · intro x
    cases x with
    | «prefix» u => exact ⟨0,fun _ _ => ⟨.prefix u,rfl⟩⟩
    | separator => exact ⟨0,fun _ _ => ⟨.separator,rfl⟩⟩
    | tail j =>
      obtain ⟨n,w,hw⟩ := gradeExhaust g (GradeNumerical g) j
      refine ⟨n,?_⟩
      intro m h
      refine ⟨.tail (((fixedToFixed g n m h).component _).embed w),?_⟩
      change Extended.tail (((fixedToGrade g m).component _).embed
        (((fixedToFixed g n m h).component _).embed w)) = Extended.tail j
      rw [fixedCoherent,hw]
  · intro n m h a
    refine ⟨(fixedInclusion g n m h).embed a,?_⟩
    change (fixedGradeInclusion g m).embed ((fixedInclusion g n m h).embed a) =
      (fixedGradeInclusion g n).embed a
    change ((fixedInclusion g n m h).comp (fixedGradeInclusion g m)).embed a =
      (fixedGradeInclusion g n).embed a
    rw [fixedGradeCoherent]

#print axioms gradeNumericalExhaust
#print axioms gradeOwnCollapse
#print axioms gradeOrdinaryIso
#print axioms gradeSeparatorValue
#print axioms gradeBelowSeparatorExact
#print axioms fixedGradeInitial
#print axioms fixedGradeCoherent
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
