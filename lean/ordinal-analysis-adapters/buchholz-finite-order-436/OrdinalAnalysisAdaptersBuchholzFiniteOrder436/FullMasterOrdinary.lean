import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.MasterArgLinear
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostGrammarOfRaw
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullMasterCongruence
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GradeOrdinary
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail OrdinalAnalysis.CountableCollapse
open FiniteTrace.ClockNative ClassicalBuchholz.URemainder
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1 rbase)
open Aperture.PRA Aperture.Bridge
open Ordinal
open scoped Ordinal Cardinal

/-- The full literal master grammar uses structural insertion laws only.
No finite-order object theory is asked to prove the whole master WO. -/
theorem fullMasterArgumentLinear : RawArgumentLinear combinedFullMaster := by
  let K:=combinedFullMaster
  have tot (a b : Nat) : a=b ∨ at3 (rbase K) 0 a b=1 ∨ at3 (rbase K) 0 b a=1 := by
    rcases baseGlobalTotal K 0 a b with lt|eq|lt
    · exact .inr (.inl lt)
    · exact .inl eq
    · exact .inr (.inr lt)
  have H := fullMasterRawLinear (rbase K) 0 (baseGlobalLinear K 0) tot
  exact ⟨H.trans,H.irrefl,H.total⟩

theorem fullMasterGrammar : Grammar combinedFullMaster :=
  grammarOfRaw fullMasterCongruence fullMasterArgumentLinear fullMasterSupportBound

noncomputable section

def fullMasterTailCodec (K : Codes) (G : Grammar K) :
    TailCodec K G Codes.flatMaster clockMaster clockMasterDilator.support where
  encode:=fullMasterEncode K G
  validEncoded:=fullMasterEncodeValid K G
  supportExact:=fullMasterEncodeSupport K G
  beforeExact:=fullMasterEncodeBefore K G
  onto:=fullMasterEncodeSurj K G

abbrev FullMasterNumerical := A1 combinedFullMaster fullMasterGrammar

def fullMasterRawArguments :
    RawArguments combinedFullMaster fullMasterGrammar
      (extendedFunctor clockMaster) (extendedSupport clockMaster clockMasterDilator.support) :=
  prefixedRawArguments _ _ _ fullMasterGrammar (fullMasterTailCodec _ _)

def fullMasterSyntax :
    OrdinaryBH.Syntax (extendedSupport clockMaster clockMasterDilator.support) FullMasterNumerical :=
  fullMasterRawArguments.asSyntax

theorem fullMasterSyntaxSurj : Function.Surjective fullMasterSyntax.label :=
  fullMasterRawArguments.decodeSurj

theorem fullMasterCountableActual : CountablePreservation clockMaster := by
  apply countedSum
  · intro A h
    change Countable (ULift Nat)
    infer_instance
  · apply countedIndex
    · change Countable (PSigma (fun i : ULift Nat=>ULift (Fin (i.down+1))))
      infer_instance
    · intro d
      apply countedSum
      · exact countedHistory _
      · intro A h
        change Countable (ULift Unit)
        infer_instance

def fullMasterAmbient := extendedAmbientLeast clockMaster clockMasterDilator fullMasterCountableActual

def fullMasterOwnCollapse := fullMasterSyntax.asCollapse fullMasterSyntaxSurj

def fullMasterOrdinaryEmbedding : RelationalEmbedding FullMasterNumerical ambientOrd :=
  fullMasterSyntax.embed fullMasterAmbient

def fullMasterOrdinaryIso :=
  extendedSyntaxIso clockMasterDilator fullMasterCountableActual fullMasterSyntax fullMasterSyntaxSurj

def fullMasterSeparator : FullMasterNumerical.Carrier :=
  fullMasterRawArguments.code Extended.separator

theorem fullMasterSeparatorCode : fullMasterSeparator.val=Aperture.Batch.encode 1 0 := rfl

theorem fullMasterSeparatorValue :
    (Ordinal.ToType.mk.symm (fullMasterOrdinaryEmbedding.embed fullMasterSeparator)).val=
      ClassicalBuchholz.unionBenchmark :=
  extendedSyntaxMarker clockMasterDilator fullMasterCountableActual fullMasterSyntax
    fullMasterSeparator (fullMasterRawArguments.decodeCode Extended.separator)

theorem fullMasterBelowSeparatorExact (x : ambientOrd.Carrier) :
    (∃ a : FullMasterNumerical.Carrier,FullMasterNumerical.lt a fullMasterSeparator ∧
      fullMasterOrdinaryEmbedding.embed a=x) ↔
      (Ordinal.ToType.mk.symm x).val<ClassicalBuchholz.unionBenchmark :=
  extendedSyntaxBelowMarker clockMasterDilator fullMasterCountableActual fullMasterSyntax
    fullMasterSyntaxSurj fullMasterSeparator (fullMasterRawArguments.decodeCode Extended.separator) x

theorem fullMasterAdmittedWF : WellFounded FullMasterNumerical.lt :=
  Subrelation.wf (fun {a b} h=>(fullMasterOrdinaryEmbedding.exact a b).mpr h)
    (InvImage.wf fullMasterOrdinaryEmbedding.embed (ordinalOrderWF _))

/-- Padding by the original numerical order of invalid codes preserves
well-foundedness, using the exact admitted/padding laws of the grammar. -/
theorem paddedWFOfAdmitted {K : Codes} (G : Grammar K)
    (H : WellFounded (A1 K G).lt) : WellFounded (before K) := by
  have invalidAcc : ∀ a,¬admitted K a→Acc (before K) a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      constructor
      intro a h
      have ha : ¬admitted K a := by
        intro ha
        exact G.irrefl _ (G.trans _ _ _ h (G.invalidFirst _ _ hn ha))
      exact ih a ((G.invalidNumeric _ _ ha hn).mp h) ha
  have validAcc : ∀ a : (A1 K G).Carrier,Acc (before K) a.val := by
    intro a
    induction a using H.induction with
    | h a ih =>
      constructor
      intro b hb
      by_cases h:admitted K b
      · exact ih ⟨b,h⟩ hb
      · exact invalidAcc b h
  constructor
  intro a
  by_cases h:admitted K a
  · exact validAcc ⟨a,h⟩
  · exact invalidAcc a h

theorem fullMasterPaddedWF : WellFounded (before combinedFullMaster) :=
  paddedWFOfAdmitted fullMasterGrammar fullMasterAdmittedWF

theorem masterFullSupport (n : Nat) :
    OrdinaryBH.PreservesSupport (masterToFull n) (masterCutoffDilator n).support
      clockMasterDilator.support := by
  intro A x
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

def masterFullInclusion (n : Nat) : RelationalEmbedding (MasterNumerical n) FullMasterNumerical :=
  (masterSyntax n).induced fullMasterSyntax
    (extendFunctorEmbedding (masterToFull n))
    (extendedPreservesSupport _ (masterFullSupport n)) fullMasterSyntaxSurj

theorem masterFullInitial (n : Nat) : (masterFullInclusion n).InitialImage :=
  (masterSyntax n).inducedInitial fullMasterSyntax
    (extendFunctorEmbedding (masterToFull n)) (extendedPreservesSupport _ (masterFullSupport n))
    fullMasterSyntaxSurj (masterSyntaxSurj n) (extendedInitial _ _ (masterToFullInitial n _))

theorem masterFullCoherent (n m : Nat) (h : n≤m) :
    (masterInclusion n m h).comp (masterFullInclusion m)=masterFullInclusion n := by
  have e : (masterToMaster.{0} n m h).comp (masterToFull m)=masterToFull n := by
    apply OrdinaryBH.embeddingExt
    intro A x
    exact masterCoherent n m h A x
  have e' : (extendFunctorEmbedding (masterToMaster n m h)).comp
      (extendFunctorEmbedding (masterToFull m))=extendFunctorEmbedding (masterToFull n) := by
    rw [←extendCompose,e]
  unfold masterInclusion masterFullInclusion
  rw [OrdinaryBH.Syntax.inducedCompose]
  congr 1

theorem fullMasterNumericalExhaust (b : FullMasterNumerical.Carrier) :
    ∃ n, ∃ a : (MasterNumerical n).Carrier,(masterFullInclusion n).embed a=b := by
  apply OrdinaryBH.Syntax.inducedDirectedExhaust fullMasterSyntax fullMasterSyntaxSurj
    (fun n=>MasterSupport n) masterSyntax
    (fun n=>extendFunctorEmbedding (masterToFull n))
    (fun n=>extendedPreservesSupport _ (masterFullSupport n)) masterSyntaxSurj
  · intro x
    cases x with
    | «prefix» u => exact ⟨0,fun _ _=>⟨.prefix u,rfl⟩⟩
    | separator => exact ⟨0,fun _ _=>⟨.separator,rfl⟩⟩
    | tail j =>
      obtain ⟨n,w,hw⟩ := masterExhaust FullMasterNumerical j
      refine ⟨n,?_⟩
      intro m h
      refine ⟨.tail (((masterToMaster n m h).component _).embed w),?_⟩
      change Extended.tail (((masterToFull m).component _).embed
        (((masterToMaster n m h).component _).embed w)) = Extended.tail j
      rw [masterCoherent,hw]
  · intro n m h a
    refine ⟨(masterInclusion n m h).embed a,?_⟩
    change ((masterInclusion n m h).comp (masterFullInclusion m)).embed a =
      (masterFullInclusion n).embed a
    rw [masterFullCoherent]

#print axioms fullMasterArgumentLinear
#print axioms fullMasterGrammar
#print axioms fullMasterOwnCollapse
#print axioms fullMasterOrdinaryIso
#print axioms fullMasterSeparatorValue
#print axioms fullMasterBelowSeparatorExact
#print axioms fullMasterPaddedWF
#print axioms masterFullInitial
#print axioms masterFullCoherent
#print axioms fullMasterNumericalExhaust
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
