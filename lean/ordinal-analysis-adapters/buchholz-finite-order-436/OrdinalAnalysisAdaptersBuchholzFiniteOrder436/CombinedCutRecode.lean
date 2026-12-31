import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HereditaryRawRecode
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRelabel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelRelabel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.OrdinaryCutInclusions
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail Capability.Operator
open FiniteTrace.ClockNative ClassicalBuchholz.RelativeWordHost
open Aperture.Batch
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)
noncomputable section

def relabelCombined (tail : (Nat→Nat)→Nat→Nat) (f : Nat→Nat) (t : Nat) : Nat :=
  let i := (decode t).1
  let w := (decode t).2
  if i=0 then encode 0 (mapUCode f w) else
  if i=1 then encode 1 0 else
  if i=2 then encode 2 (tail f w) else 0

def fixedRawRecoding (g n m : Nat) (h : n≤m) :
    RawRecoding (fixedRawArguments g n (combinedGrammar g n)) (fixedRawArguments g m (combinedGrammar g m))
      (extendFunctorEmbedding (fixedToFixed g n m h)) where
  mapCode:=relabelCombined (mapFixedCut n m h)
  exactLabel:=by
    intro E f w hf
    cases w with
    | «prefix» u =>
      change relabelCombined _ f (encode 0 (encodeU _ _ u))=encode 0 (encodeU _ _ (mapU E u))
      unfold relabelCombined
      rw [decoded]
      simp only [ite_true]
      rw [mapUCodeExact E f u hf]
    | separator =>
      change relabelCombined _ f (encode 1 0)=encode 1 0
      unfold relabelCombined
      rw [decoded];rfl
    | tail j =>
      change relabelCombined _ f (encode 2 (clockEncode _ _ g n j))=
        encode 2 (clockEncode _ _ g m (((fixedToFixed g n m h).component _).embed (((fixedCutoff g n).map E).embed j)))
      unfold relabelCombined
      rw [decoded]
      simp only [Nat.reduceEqDiff,ite_false,ite_true]
      rw [mapFixedCutExact E f g n m h j hf]

def masterRawRecoding (n m : Nat) (h : n≤m) :
    RawRecoding (masterRawArguments n) (masterRawArguments m) (extendFunctorEmbedding (masterToMaster n m h)) where
  mapCode:=relabelCombined (mapMasterCut n m h)
  exactLabel:=by
    intro E f w hf
    cases w with
    | «prefix» u =>
      change relabelCombined _ f (encode 0 (encodeU _ _ u))=encode 0 (encodeU _ _ (mapU E u))
      unfold relabelCombined
      rw [decoded]
      simp only [ite_true]
      rw [mapUCodeExact E f u hf]
    | separator =>
      change relabelCombined _ f (encode 1 0)=encode 1 0
      unfold relabelCombined
      rw [decoded];rfl
    | tail j =>
      change relabelCombined _ f (encode 2 (masterEncode _ _ n j))=
        encode 2 (masterEncode _ _ m (((masterToMaster n m h).component _).embed (((masterCutoff n).map E).embed j)))
      unfold relabelCombined
      rw [decoded]
      simp only [Nat.reduceEqDiff,ite_false,ite_true]
      rw [mapMasterCutExact E f n m h j hf]

def fixedHereditaryCode (n m : Nat) (h : n≤m) := rawRecoder (relabelCombined (mapFixedCut n m h))
def masterHereditaryCode (n m : Nat) (h : n≤m) := rawRecoder (relabelCombined (mapMasterCut n m h))

theorem fixedHereditaryExact (g n m : Nat) (h : n≤m) (t : (FixedNumerical g n).Carrier) :
    fixedHereditaryCode n m h t.val=((fixedInclusion g n m h).embed t).val :=
  rawRecoderExact _ _ _ (fixedRawRecoding g n m h) (extendedPreservesSupport _ (fixedSupportInclusion g n m h)) t

theorem masterHereditaryExact (n m : Nat) (h : n≤m) (t : (MasterNumerical n).Carrier) :
    masterHereditaryCode n m h t.val=((masterInclusion n m h).embed t).val :=
  rawRecoderExact _ _ _ (masterRawRecoding n m h) (extendedPreservesSupport _ (masterSupportInclusion n m h)) t

#print axioms fixedHereditaryExact
#print axioms masterHereditaryExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

