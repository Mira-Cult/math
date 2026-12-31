import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinMasterCutCapability
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.MasterCutHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.PrefixedLabelRealization
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CombinedOrdinary
import OrdinalAnalysisAdaptersBuchholzMathlib436.ExtendedBHGenerated
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail OrdinalAnalysis.CountableCollapse
open FiniteTrace.ClockNative
open ClassicalBuchholz.URemainder
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)
open Ordinal Set
open scoped Ordinal Cardinal
noncomputable section

def masterTailCodec (K : Codes) (G : Grammar K) (N : Nat) :
    TailCodec K G (Codes.masterCut N) (masterCutoff N) (masterCutoffDilator N).support where
  encode:=masterEncode K G N
  validEncoded:=masterEncodeValid K G N
  supportExact:=masterEncodeSupport K G N
  beforeExact:=masterEncodeBefore K G N
  onto:=masterEncodeSurj K G N

abbrev MasterNumerical (N : Nat) := A1 (Codes.combinedMaster N) (combinedMasterGrammar N)
abbrev MasterFunctor (N : Nat) := extendedFunctor (masterCutoff N)
abbrev MasterSupport (N : Nat) := extendedSupport (masterCutoff N) (masterCutoffDilator N).support

def masterRawArguments (N : Nat) :
    RawArguments (Codes.combinedMaster N) (combinedMasterGrammar N) (MasterFunctor N) (MasterSupport N) :=
  prefixedRawArguments _ _ _ (combinedMasterGrammar N) (masterTailCodec _ _ N)

def masterSyntax (N : Nat) : OrdinaryBH.Syntax (MasterSupport N) (MasterNumerical N) :=
  (masterRawArguments N).asSyntax

theorem masterSyntaxSurj (N : Nat) : Function.Surjective (masterSyntax N).label :=
  (masterRawArguments N).decodeSurj

theorem masterCutoffCountableActual (N : Nat) : CountablePreservation (masterCutoff N) := by
  apply countedSum
  · intro A h
    change Countable (ULift Nat)
    infer_instance
  · apply countedIndex
    · change Countable (PSigma fun i : ULift (Fin (N+1)) => ULift (Fin (i.down.val+1)))
      infer_instance
    · intro d
      apply countedSum
      · exact countedHistory _
      · intro A h
        change Countable (ULift Unit)
        infer_instance

def masterAmbient (N : Nat) : OrdinaryBH.Collapse (MasterSupport N) ambientOrd :=
  extendedAmbientLeast _ (masterCutoffDilator N) (masterCutoffCountableActual N)

def masterOrdinaryEmbedding (N : Nat) : RelationalEmbedding (MasterNumerical N) ambientOrd :=
  (masterSyntax N).embed (masterAmbient N)

def masterOwnCollapse (N : Nat) : OrdinaryBH.Collapse (MasterSupport N) (MasterNumerical N) :=
  (masterSyntax N).asCollapse (masterSyntaxSurj N)

def masterOrdinaryIso (N : Nat) :
    Capability.Notation.OrderIsomorphism (OrdinaryBH.Syntax.totalOrder (MasterNumerical N))
      (OrdinaryBH.Syntax.totalOrder (OrdinaryBH.Syntax.leastClosedOrder (masterAmbient N))) :=
  (masterSyntax N).leastClosedIso (masterAmbient N) (masterSyntaxSurj N)

theorem masterOrdinaryImage (N : Nat) (x : ambientOrd.Carrier) :
    (∃ a,(masterOrdinaryEmbedding N).embed a=x)↔
      ∀ P : ambientOrd.Carrier→Prop,OrdinaryBH.Syntax.Closed (masterAmbient N) P→P x :=
  (masterSyntax N).imageExact (masterAmbient N) (masterSyntaxSurj N) x

def masterSeparator (N : Nat) : (MasterNumerical N).Carrier :=
  (masterRawArguments N).code Extended.separator
theorem masterSeparatorCode (N : Nat) :
    (masterSeparator N).val=Aperture.Batch.encode 1 0 := rfl

theorem masterSeparatorValue (N : Nat) :
    (Ordinal.ToType.mk.symm ((masterOrdinaryEmbedding N).embed (masterSeparator N))).val=
      ClassicalBuchholz.unionBenchmark := by
  rw [show (masterOrdinaryEmbedding N).embed (masterSeparator N)=
    (masterAmbient N).theta (((MasterFunctor N).map (masterOrdinaryEmbedding N)).embed
      ((masterSyntax N).label (masterSeparator N))) from (masterSyntax N).embedEval _ _]
  have e : (masterSyntax N).label (masterSeparator N)=Extended.separator :=
    (masterRawArguments N).decodeCode _
  rw [e]
  exact extendedAmbientMarker _ (masterCutoffDilator N) (masterCutoffCountableActual N)

theorem masterBelowSeparatorExact (N : Nat) (x : ambientOrd.Carrier) :
    (∃ a : (MasterNumerical N).Carrier,(MasterNumerical N).lt a (masterSeparator N)∧
       (masterOrdinaryEmbedding N).embed a=x)↔(Ordinal.ToType.mk.symm x).val<ClassicalBuchholz.unionBenchmark := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    have h := (Ordinal.ToType.mk (o:=ω₁)).symm.lt_iff_lt.mpr
      (((masterOrdinaryEmbedding N).exact a (masterSeparator N)).mpr ha)
    change _ < (Ordinal.ToType.mk.symm ((masterOrdinaryEmbedding N).embed (masterSeparator N))).val at h
    rwa [masterSeparatorValue] at h
  · intro hx
    obtain ⟨a,ha⟩ := (masterOrdinaryImage N x).mpr
      (extendedPrefixGenerated _ (masterCutoffDilator N) (masterCutoffCountableActual N) x hx)
    refine ⟨a,?_,ha⟩
    apply ((masterOrdinaryEmbedding N).exact a (masterSeparator N)).mp
    rw [ha]
    apply (Ordinal.ToType.mk (o:=ω₁)).symm.lt_iff_lt.mp
    change (Ordinal.ToType.mk.symm x).val < (Ordinal.ToType.mk.symm ((masterOrdinaryEmbedding N).embed (masterSeparator N))).val
    rwa [masterSeparatorValue]

#print axioms masterOrdinaryIso
#print axioms masterSeparatorValue
#print axioms masterBelowSeparatorExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
