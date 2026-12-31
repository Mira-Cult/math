import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.MasterOrdinary
import OrdinalAnalysisAdaptersBuchholzMathlib436.ExtendedEmbedding
import FiniteOrderCollapsing.ClockNativeCuts
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail Capability.Operator
open FiniteTrace.ClockNative
noncomputable section

theorem fixedSupportInclusion (g n m : Nat) (h : n≤m) :
    OrdinaryBH.PreservesSupport (fixedToFixed g n m h) (fixedCutoffDilator g n).support
      (fixedCutoffDilator g m).support := by
  intro A x
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

theorem masterSupportInclusion (n m : Nat) (h : n≤m) :
    OrdinaryBH.PreservesSupport (masterToMaster n m h) (masterCutoffDilator n).support
      (masterCutoffDilator m).support := by
  intro A x
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

def fixedInclusion (g n m : Nat) (h : n≤m) :
    RelationalEmbedding (FixedNumerical g n) (FixedNumerical g m) :=
  (fixedSyntax g n (combinedGrammar g n)).induced (fixedSyntax g m (combinedGrammar g m))
    (extendFunctorEmbedding (fixedToFixed g n m h))
    (extendedPreservesSupport _ (fixedSupportInclusion g n m h))
    (fixedSyntaxSurj g m (combinedGrammar g m))

theorem fixedInclusionInitial (g n m : Nat) (h : n≤m) :
    (fixedInclusion g n m h).InitialImage :=
  (fixedSyntax g n (combinedGrammar g n)).inducedInitial
    (fixedSyntax g m (combinedGrammar g m)) (extendFunctorEmbedding (fixedToFixed g n m h))
    (extendedPreservesSupport _ (fixedSupportInclusion g n m h)) (fixedSyntaxSurj g m (combinedGrammar g m))
    (fixedSyntaxSurj g n (combinedGrammar g n)) (extendedInitial _ _ (fixedToFixedInitial g n m h _))

def masterInclusion (n m : Nat) (h : n≤m) : RelationalEmbedding (MasterNumerical n) (MasterNumerical m) :=
  (masterSyntax n).induced (masterSyntax m) (extendFunctorEmbedding (masterToMaster n m h))
    (extendedPreservesSupport _ (masterSupportInclusion n m h)) (masterSyntaxSurj m)

theorem masterInclusionInitial (n m : Nat) (h : n≤m) : (masterInclusion n m h).InitialImage :=
  (masterSyntax n).inducedInitial (masterSyntax m) (extendFunctorEmbedding (masterToMaster n m h))
    (extendedPreservesSupport _ (masterSupportInclusion n m h)) (masterSyntaxSurj m) (masterSyntaxSurj n)
    (extendedInitial _ _ (masterToMasterInitial n m h _))

theorem fixedTailCompose (g n m p : Nat) (h : n≤m) (k : m≤p) :
  (fixedToFixed.{0} g n m h).comp (fixedToFixed g m p k)=fixedToFixed g n p (h.trans k) := by
  apply OrdinaryBH.embeddingExt
  intro A x
  apply ((fixedToGrade g p).component A).injective
  change ((fixedToGrade g p).component A).embed
    (((fixedToFixed g m p k).component A).embed (((fixedToFixed g n m h).component A).embed x))=
    ((fixedToGrade g p).component A).embed (((fixedToFixed g n p (h.trans k)).component A).embed x)
  exact (fixedCoherent g m p k A (((fixedToFixed g n m h).component A).embed x)).trans
    ((fixedCoherent g n m h A x).trans (fixedCoherent g n p (h.trans k) A x).symm)

theorem masterTailCompose (n m p : Nat) (h : n≤m) (k : m≤p) :
  (masterToMaster.{0} n m h).comp (masterToMaster m p k)=masterToMaster n p (h.trans k) := by
  apply OrdinaryBH.embeddingExt
  intro A x
  apply ((masterToFull p).component A).injective
  change ((masterToFull p).component A).embed
    (((masterToMaster m p k).component A).embed (((masterToMaster n m h).component A).embed x))=
    ((masterToFull p).component A).embed (((masterToMaster n p (h.trans k)).component A).embed x)
  exact (masterCoherent m p k A (((masterToMaster n m h).component A).embed x)).trans
    ((masterCoherent n m h A x).trans (masterCoherent n p (h.trans k) A x).symm)

theorem fixedInclusionCoherent (g n m p : Nat) (h : n≤m) (k : m≤p) :
    (fixedInclusion g n m h).comp (fixedInclusion g m p k)=fixedInclusion g n p (h.trans k) := by
  have e : (extendFunctorEmbedding (fixedToFixed g n m h)).comp (extendFunctorEmbedding (fixedToFixed g m p k))=
      extendFunctorEmbedding (fixedToFixed g n p (h.trans k)) := by
    rw [←extendCompose,fixedTailCompose]
  unfold fixedInclusion
  rw [OrdinaryBH.Syntax.inducedCompose]
  congr 1

theorem masterInclusionCoherent (n m p : Nat) (h : n≤m) (k : m≤p) :
    (masterInclusion n m h).comp (masterInclusion m p k)=masterInclusion n p (h.trans k) := by
  have e : (extendFunctorEmbedding (masterToMaster n m h)).comp (extendFunctorEmbedding (masterToMaster m p k))=
      extendFunctorEmbedding (masterToMaster n p (h.trans k)) := by
    rw [←extendCompose,masterTailCompose]
  unfold masterInclusion
  rw [OrdinaryBH.Syntax.inducedCompose]
  congr 1

#print axioms fixedInclusionInitial
#print axioms masterInclusionInitial
#print axioms fixedInclusionCoherent
#print axioms masterInclusionCoherent
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
