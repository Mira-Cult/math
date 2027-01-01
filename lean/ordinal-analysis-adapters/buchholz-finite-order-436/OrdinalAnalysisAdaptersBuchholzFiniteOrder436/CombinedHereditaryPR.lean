import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CombinedLabelPRBasics
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ParametricClockLabelPR
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CombinedCutRecode
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HereditaryAdmittedPR
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
open ClassicalBuchholz.RelativeWordHost
noncomputable section
theorem paramFixedCombinedLabel (g n m : Nat) (h:n≤m) (q : Nat)
    (x : ((CutFunctor g n).obj (A1 (Codes.combined g n) (combinedGrammar g n))).Carrier) :
    test (paramCombinedPR previousParamPR (paramFixedTailPR n m previousParamPR))
      (combinedEncode g n _ _ x) q =
    relabelCombined (mapFixedCut n m h) (test previousParamPR q) (combinedEncode g n _ _ x) := by
  cases x with
  | «prefix» u =>
    change test (paramCombinedPR previousParamPR (paramFixedTailPR n m previousParamPR)) (encode 0 (encodeU _ _ u)) q=
      relabelCombined _ (test previousParamPR q) (encode 0 (encodeU _ _ u))
    rw [paramCombinedZero]
    unfold relabelCombined
    rw [decoded]
    rfl
  | separator =>
    change test (paramCombinedPR previousParamPR (paramFixedTailPR n m previousParamPR)) (encode 1 0) q=
      relabelCombined _ (test previousParamPR q) (encode 1 0)
    rw [paramCombinedOne]
    unfold relabelCombined
    rw [decoded];rfl
  | tail w =>
    change test (paramCombinedPR previousParamPR (paramFixedTailPR n m previousParamPR)) (encode 2 (clockEncode _ _ g n w)) q=
      relabelCombined _ (test previousParamPR q) (encode 2 (clockEncode _ _ g n w))
    rw [paramCombinedTwo,paramFixedTailExact _ _ g n m h previousParamPR q w]
    unfold relabelCombined
    rw [decoded];rfl

theorem paramMasterCombinedLabel (n m : Nat) (h:n≤m) (q : Nat)
    (x : (MasterFunctor n |>.obj (MasterNumerical n)).Carrier) :
    test (paramCombinedPR previousParamPR (paramMasterTailPR n m previousParamPR))
      ((masterRawArguments n).encode x) q =
    relabelCombined (mapMasterCut n m h) (test previousParamPR q) ((masterRawArguments n).encode x) := by
  cases x with
  | «prefix» u =>
    change test (paramCombinedPR previousParamPR (paramMasterTailPR n m previousParamPR)) (encode 0 (encodeU _ _ u)) q=
      relabelCombined _ (test previousParamPR q) (encode 0 (encodeU _ _ u))
    rw [paramCombinedZero]
    unfold relabelCombined
    rw [decoded];rfl
  | separator =>
    change test (paramCombinedPR previousParamPR (paramMasterTailPR n m previousParamPR)) (encode 1 0) q=
      relabelCombined _ (test previousParamPR q) (encode 1 0)
    rw [paramCombinedOne]
    unfold relabelCombined
    rw [decoded];rfl
  | tail w =>
    change test (paramCombinedPR previousParamPR (paramMasterTailPR n m previousParamPR)) (encode 2 (masterEncode _ _ n w)) q=
      relabelCombined _ (test previousParamPR q) (encode 2 (masterEncode _ _ n w))
    rw [paramCombinedTwo,paramMasterTailExact _ _ n m h previousParamPR q w]
    unfold relabelCombined
    rw [decoded];rfl

theorem fixedCourseStepExact (g n m : Nat) (h:n≤m) (t table : Nat) (ht:admitted (Codes.combined g n) t) :
    test (fixedCourseStep n m) t table=(fixedRawRecoding g n m h).mapCode (previous t table) t := by
  unfold test fixedCourseStep
  rw [runTwo,runPair]
  change test (paramCombinedPR previousParamPR (paramFixedTailPR n m previousParamPR)) t (encode t table)=
    relabelCombined (mapFixedCut n m h) (previous t table) t
  let D:=fixedRawArguments g n (combinedGrammar g n)
  let x:=D.decode ⟨t,ht⟩
  have e:combinedEncode g n _ _ x=t:=D.decodeSpec ⟨t,ht⟩
  let q:=encode t table
  have hh:=paramFixedCombinedLabel g n m h q x
  rw [e] at hh
  exact hh.trans (congrArg (fun f=>relabelCombined (mapFixedCut n m h) f t) (previousParamFun t table))

theorem masterCourseStepExact (n m : Nat) (h:n≤m) (t table : Nat) (ht:admitted (Codes.combinedMaster n) t) :
    test (masterCourseStep n m) t table=(masterRawRecoding n m h).mapCode (previous t table) t := by
  unfold test masterCourseStep
  rw [runTwo,runPair]
  change test (paramCombinedPR previousParamPR (paramMasterTailPR n m previousParamPR)) t (encode t table)=
    relabelCombined (mapMasterCut n m h) (previous t table) t
  let D:=masterRawArguments n
  let x:=D.decode ⟨t,ht⟩
  have e:D.encode x=t:=D.decodeSpec ⟨t,ht⟩
  let q:=encode t table
  have hh:=paramMasterCombinedLabel n m h q x
  change test (paramCombinedPR previousParamPR (paramMasterTailPR n m previousParamPR)) (D.encode x) q=
    relabelCombined (mapMasterCut n m h) (test previousParamPR q) (D.encode x) at hh
  rw [e] at hh
  exact hh.trans (congrArg (fun f=>relabelCombined (mapMasterCut n m h) f t) (previousParamFun t table))

def fixedHereditaryPR (n m : Nat) : PR 1 := coursePR (fixedCourseStep n m)
def masterHereditaryPR (n m : Nat) : PR 1 := coursePR (masterCourseStep n m)

theorem fixedHereditaryPRExact (g n m : Nat) (h:n≤m) (t : (FixedNumerical g n).Carrier) :
    unary (fixedHereditaryPR n m) t.val=((fixedInclusion g n m h).embed t).val :=
  admittedCourseExact _ _ _ (fixedRawRecoding g n m h) (fixedCourseStep n m) (fixedCourseStepExact g n m h)
    (extendedPreservesSupport _ (fixedSupportInclusion g n m h)) t

theorem masterHereditaryPRExact (n m : Nat) (h:n≤m) (t : (MasterNumerical n).Carrier) :
    unary (masterHereditaryPR n m) t.val=((masterInclusion n m h).embed t).val :=
  admittedCourseExact _ _ _ (masterRawRecoding n m h) (masterCourseStep n m) (masterCourseStepExact n m h)
    (extendedPreservesSupport _ (masterSupportInclusion n m h)) t

#print axioms fixedHereditaryPRExact
#print axioms masterHereditaryPRExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

