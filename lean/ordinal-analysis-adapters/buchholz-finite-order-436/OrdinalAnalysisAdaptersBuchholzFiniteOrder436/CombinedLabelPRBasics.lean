import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ParametricULabelPR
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
private theorem cons0 {n:Nat} (a:Nat) (f:Fin n → Nat) : cons a f 0=a := rfl
private theorem consS {n:Nat} (a:Nat) (f:Fin n → Nat) (i:Fin n) : cons a f i.succ=f i := rfl

def taggedTailPR (P : PR 2) : PR 2 :=
  let i := one first (.proj 0 : PR 2)
  let w := one second (.proj 0 : PR 2)
  eqIf i .zero (.proj 0)
    (eqIf i (constant 2) (pair (constant 2) (two P w (.proj 1))) .zero)

theorem taggedTailZero (P : PR 2) (t p : Nat) : test (taggedTailPR P) (encode 0 t) p=encode 0 t := by
  unfold test taggedTailPR
  simp only [runEq,runOne,runFirst,PR.eval,cons0,consS,decoded,ite_true]

theorem taggedTailTwo (P : PR 2) (t p : Nat) : test (taggedTailPR P) (encode 2 t) p=encode 2 (test P t p) := by
  unfold test taggedTailPR
  simp only [runEq,runOne,runFirst,runSecond,runConstant,runPair,runTwo,PR.eval,cons0,consS,decoded,
    Nat.reduceEqDiff,ite_true,ite_false]
  rfl

def paramFixedTailPR (n m : Nat) (f : PR 2) : PR 2 := taggedTailPR (paramRosterMapPR n m (paramPayloadPR f))
def paramMasterTailPR (n m : Nat) (f : PR 2) : PR 2 := taggedTailPR (paramMasterBlocksPR n m f)

theorem paramFixedTailExact (K : Codes) (G : Grammar K) (g n m : Nat) (h:n≤m) (f : PR 2) (p : Nat) (w:JLabel K G g n) :
    test (paramFixedTailPR n m f) (clockEncode K G g n w) p=
      mapFixedCut n m h (test f p) (clockEncode K G g n w) := by
  rcases w with ⟨⟨b⟩,w⟩
  cases b with
  | false =>
    change test (paramFixedTailPR n m f) (encode 0 w.down) p=mapFixedCut n m h _ (encode 0 w.down)
    rw [paramFixedTailPR,taggedTailZero]
    unfold mapFixedCut
    rw [decoded];rfl
  | true =>
    rcases w with ⟨d,x⟩
    change test (paramFixedTailPR n m f) (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x))) p=_
    rw [paramFixedTailPR,taggedTailTwo,paramRosterMapExact n m h,paramPayloadExact]
    change _=mapFixedCut n m h _ (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x)))
    unfold mapFixedCut
    rw [decoded]
    simp only [Nat.reduceEqDiff,ite_false,ite_true,blockDecodeEncode]

theorem paramMasterTailExact (K : Codes) (G : Grammar K) (n m : Nat) (h:n≤m) (f : PR 2) (p : Nat) (w:MasterLabel K G n) :
    test (paramMasterTailPR n m f) (masterEncode K G n w) p=
      mapMasterCut n m h (test f p) (masterEncode K G n w) := by
  rcases w with ⟨⟨b⟩,w⟩
  cases b with
  | false =>
    change test (paramMasterTailPR n m f) (encode 0 w.down) p=mapMasterCut n m h _ (encode 0 w.down)
    rw [paramMasterTailPR,taggedTailZero]
    unfold mapMasterCut
    rw [decoded];rfl
  | true =>
    rcases w with ⟨⟨d,i⟩,x⟩
    change test (paramMasterTailPR n m f) (encode 2 (blockCode n d.down (blockCode d.down.val i.down
      (payloadEncode K G i.down.val (d.down.val-i.down.val) x)))) p=_
    rw [paramMasterTailPR,taggedTailTwo,paramMasterBlocksExact f n m h]
    change _=mapMasterCut n m h _ (encode 2 (blockCode n d.down (blockCode d.down.val i.down
      (payloadEncode K G i.down.val (d.down.val-i.down.val) x))))
    unfold mapMasterCut
    rw [decoded]
    simp only [Nat.reduceEqDiff,ite_false,ite_true,blockDecodeEncode]

def paramCombinedPR (f P : PR 2) : PR 2 :=
  let i := one first (.proj 0 : PR 2)
  let w := one second (.proj 0 : PR 2)
  eqIf i .zero (pair .zero (two (paramULabelPR f) w (.proj 1)))
    (eqIf i (constant 1) (pair (constant 1) .zero)
      (eqIf i (constant 2) (pair (constant 2) (two P w (.proj 1))) .zero))

theorem paramCombinedZero (f P : PR 2) (t p : Nat) : test (paramCombinedPR f P) (encode 0 t) p=encode 0 (mapUCode (test f p) t) := by
  unfold test paramCombinedPR
  simp only [runEq,runOne,runFirst,runSecond,runPair,runTwo,PR.eval,cons0,consS,decoded,ite_true]
  change encode 0 (test (paramULabelPR f) t p)=_
  rw [paramULabelExact]
  rfl

theorem paramCombinedOne (f P : PR 2) (p : Nat) : test (paramCombinedPR f P) (encode 1 0) p=encode 1 0 := by
  unfold test paramCombinedPR
  simp only [runEq,runOne,runFirst,runConstant,runPair,PR.eval,cons0,consS,decoded,Nat.reduceEqDiff,ite_false,ite_true]

theorem paramCombinedTwo (f P : PR 2) (t p : Nat) : test (paramCombinedPR f P) (encode 2 t) p=encode 2 (test P t p) := by
  unfold test paramCombinedPR
  simp only [runEq,runOne,runFirst,runSecond,runConstant,runPair,runTwo,PR.eval,cons0,consS,decoded,Nat.reduceEqDiff,ite_false,ite_true]
  rfl

def previousParamPR : PR 2 :=
  let n := one first (.proj 0 : PR 2)
  let table := one second (.proj 0 : PR 2)
  ltIf (.proj 1) n (lookupPrev table n (.proj 1)) .zero

theorem previousParamExact (n table a : Nat) : test previousParamPR (encode n table) a=previous n table a := by
  unfold test previousParamPR previous
  rw [runLt,lookupPrevExact]
  simp only [runOne,runFirst,runSecond,PR.eval,cons0,consS,decoded]
  rfl

def fixedCourseStep (n m : Nat) : PR 2 :=
  two (paramCombinedPR previousParamPR (paramFixedTailPR n m previousParamPR)) (.proj 0) (pair (.proj 0) (.proj 1))
def masterCourseStep (n m : Nat) : PR 2 :=
  two (paramCombinedPR previousParamPR (paramMasterTailPR n m previousParamPR)) (.proj 0) (pair (.proj 0) (.proj 1))

theorem previousParamFun (n table : Nat) : test previousParamPR (encode n table)=previous n table := funext (previousParamExact n table)


#print axioms previousParamExact
#print axioms paramFixedTailExact
#print axioms paramMasterTailExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

