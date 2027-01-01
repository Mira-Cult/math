import OpenTraversalFlatSound
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def openValidPosition (q k : Nat) : PR 1 :=
  let r : PR 1 := .proj 0
  two openLeastPosition r (pair (constant q) (pair (constant k) (ra (receiptRow r))))

def openPaddedPositionBefore (q k : Nat) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let va := one (openValidPosition q k) a
  let vb := one (openValidPosition q k) b
  eqIf va (constant 1)
    (eqIf vb (constant 1) (less (ra (receiptRow a)) (ra (receiptRow b))) .zero)
    (eqIf vb (constant 1) (constant 1) (ltBit a b))

attribute [local irreducible] openValidReceipt openLeastPosition openValidPosition openPaddedPositionBefore

theorem openValidPositionEval (q k r : Nat) :
    unary (openValidPosition q k) r=test openLeastPosition r (encode q (encode k (receiptAddr r))) := by
  unfold openValidPosition unary receiptAddr
  simp only [runTwo,runPair,runConstant,receiptRow,receiptIndex,receiptWord,runOne,runFirst,runSecond,ra,fieldEval,TraversalPositionHost.rowEval,PR.eval,cons,Fin.cases_zero,aH]

theorem openLeastAddr {q k r a : Nat} (hr : test openLeastPosition r (encode q (encode k a))=1) : receiptAddr r=a := by
  unfold openLeastPosition at hr
  exact ((openReceiptExact _ _ _ _).mp ((leastAcceptExact _ _ _).mp hr).1).2.2.2

theorem openValidCanon {q k r a : Nat} (hr : test openLeastPosition r (encode q (encode k a))=1) :
    unary (openValidPosition q k) r=1 := by rw [openValidPositionEval,openLeastAddr hr];exact hr

theorem openValidCompare {q k r s : Nat} (hr : unary (openValidPosition q k) r=1)
    (hs : unary (openValidPosition q k) s=1) :
    test (openPaddedPositionBefore q k) r s=test addressComparePR (receiptAddr r) (receiptAddr s) := by
  unfold test openPaddedPositionBefore
  simp only [runEq,runConstant,runOne,runTwo,proj0Host,proj1Host,hr,hs,ite_true,less,
    ra,receiptRow,receiptWord,receiptIndex,runFirst,runSecond,fieldEval,TraversalPositionHost.rowEval,receiptAddr,aH]
  rfl

theorem actualStageFlatExact {g b k : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) (a : Address) :
    (∃ r,test openValidReceipt r (encode (code t) (encode k a.code))=1) ↔ StageAdmits g b k a := by
  obtain ⟨m,hs,hm⟩:=openStageTraversalRealizes ht
  have ht' := ht
  unfold openStageTraversal at ht'
  cases he : openStageTerm g b with
  | none=>simp [he] at ht'
  | some term=>
    obtain ⟨v,hv,hshape⟩:=stageShapeExact he
    rw [openFlatReceiptIff hshape hs hm,←traceAdmitsExact hm hs,actualStageTraceExact ht]

theorem actualStageOpenCanon {g b k : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) {a : Address} (ha : StageAdmits g b k a) :
    ∃ r,test openLeastPosition r (encode (code t) (encode k a.code))=1 := by
  unfold openLeastPosition
  exact leastAcceptExists _ _ ((actualStageFlatExact ht a).mpr ha)

noncomputable def openCanonName {g b k : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) (a : {a : Address // StageAdmits g b k a}) : Nat :=
  Classical.choose (actualStageOpenCanon ht a.property)

theorem openCanonNameSpec {g b k : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) (a : {a : Address // StageAdmits g b k a}) :
    test openLeastPosition (openCanonName ht a) (encode (code t) (encode k a.val.code))=1 :=
  Classical.choose_spec (actualStageOpenCanon ht a.property)

theorem openCanonNameExact {g b k : Nat} {t : Term} (ht : openStageTraversal g b=some t)
    (a b' : {a : Address // StageAdmits g b k a}) :
    test (openPaddedPositionBefore (code t) k) (openCanonName ht a) (openCanonName ht b')=1 ↔
      Address.before a.val b'.val=true := by
  have ha:=openCanonNameSpec ht a
  have hb:=openCanonNameSpec ht b'
  rw [openValidCompare (openValidCanon ha) (openValidCanon hb),openLeastAddr ha,openLeastAddr hb,addressComparePRExact]
  cases Address.before a.val b'.val <;> decide

theorem openCanonNameInjective {g b k : Nat} {t : Term} (ht : openStageTraversal g b=some t)
    (a b' : {a : Address // StageAdmits g b k a}) (he : openCanonName ht a=openCanonName ht b') : a=b' := by
  have eq:=congrArg receiptAddr he
  rw [openLeastAddr (openCanonNameSpec ht a),openLeastAddr (openCanonNameSpec ht b')] at eq
  exact Subtype.ext (Address.codeInjective eq)

theorem openCanonNameSurjective {g b k r : Nat} {t : Term} (ht : openStageTraversal g b=some t)
    (hr : unary (openValidPosition (code t) k) r=1) :
    ∃ a : {a : Address // StageAdmits g b k a},openCanonName ht a=r := by
  rw [openValidPositionEval] at hr
  have hr' := hr
  unfold openLeastPosition at hr'
  obtain ⟨hi,hg,hq,ha⟩ := (openReceiptExact _ _ _ _).mp ((leastAcceptExact _ _ _).mp hr').1
  obtain ⟨m,hs,hm⟩:=openStageTraversalRealizes ht
  have ht' := ht
  unfold openStageTraversal at ht'
  cases he : openStageTerm g b with
  | none=>simp [he] at ht'
  | some term=>
    obtain ⟨v,hv,hshape⟩:=stageShapeExact he
    obtain ⟨a,hA,ea⟩:=openRowSound _ _ hg _ hi v _ hshape t m hs hm hq
    have e : a.code=receiptAddr r := ea.trans ha
    have had := (actualStageTraceExact ht a).mp ((traceAdmitsExact hm hs _ _).mpr hA)
    let z : {a : Address // StageAdmits g b k a} := ⟨a,had⟩
    refine ⟨z,?_⟩
    have hz := openCanonNameSpec ht z
    change test openLeastPosition (openCanonName ht z) (encode (code t) (encode k a.code))=1 at hz
    rw [e] at hz
    unfold openLeastPosition at hz hr
    exact leastAcceptUnique hz hr

#print axioms actualStageFlatExact
#print axioms openCanonNameExact
#print axioms openCanonNameSurjective
end NativeLongAsk.OrderSemantic.OpenAggregate
