import OrdinalAnalysisAdaptersPAClockReflection436.PreproofSeed
import PASigmaReceiptModel436.ReceiptTemplate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open Aperture.PRA.LiteralDiagonal.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] checkedPR
def pairWord {k:Nat}(a b:PR k):PR k:=inc (pair a (inc (pair b .zero)))
def resourceAxPR : PR 3 :=
  let n:=PR.proj (0:Fin 3)
  let o:=PR.proj (1:Fin 3)
  let mode:=PR.proj (2:Fin 3)
  node (constant 1) (chooseZero mode (pairWord (memberPR n) (absentPR n)) (pairWord (absentPR n) (memberPR (inc n))))
    o .zero .zero n mode .zero .zero
def invertedBody {k:Nat}(B n:PR k):PR k:=
  let raw:=one second B
  let x:=one first (one second raw)
  let body:=one second (one second raw)
  let tn:=one PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model.numRawPR n
  positivePR (two formSubPR body (pair x tn))
def invertNodePR : PR 3:=
  let n:=PR.proj (0:Fin 3)
  let B:=PR.proj (1:Fin 3)
  let p:=PR.proj (2:Fin 3)
  node (constant 4) (inc (pair (absentPR n) (inc (pair (invertedBody B n) (two deletePR (one endP p) B)))))
    (one ordP p) (one cutP p) (constant 1) B n p .zero
def power3PR : PR 1:=.recN (constant 1) (two mulPR (constant 3) (.proj 0))
def guardParam {k:Nat}(e a:PR k):PR k:=
  let m:=one resourceBoundPR e
  chooseZero a m (one power3PR (inc m))
def eqSelf (p:PR 1):BoundedReceiptGuard:=.equal p (.proj 0)
def oneBit (p:PR 1):BoundedReceiptGuard:=.equal p (constant 1)
def leGuard (a b:PR 1):BoundedReceiptGuard:=.either (.equal a b) (.less a b)
def seedG :BoundedReceiptGuard:=
  .both (.equal tag .zero) (.both (oneBit seedSourceCheck)
    (eqSelf (.comp seedPR (Fin.cases (one first dataP) (Fin.cases (one second dataP) (Fin.cases auxP (Fin.cases cutP Fin.elim0)))))))
def resourceAxG :BoundedReceiptGuard:=
  .both (.equal tag (constant 1)) (.both (oneBit (one validCode ordP))
    (.both (.less (inc (pair .zero .zero)) ordP) (.both (.either (.equal auxP .zero) (.equal auxP (constant 1)))
      (eqSelf (three resourceAxPR dataP ordP auxP)))))
def accG :BoundedReceiptGuard:=
  .both (.equal tag (constant 2)) (.both (.prior leftP)
    (.both (oneBit (one Aperture.PRA.LiteralDiagonal.StepDown.stepAcceptPR auxP))
      (.both (.equal (one Aperture.PRA.LiteralDiagonal.StepDown.bottomP auxP) (incOrdinal (one ordP leftP)))
        (.both (leGuard (one Aperture.PRA.LiteralDiagonal.StepDown.baseP auxP) (guardParam endP accP))
          (eqSelf (three accNodePR dataP auxP leftP))))))
def cutG :BoundedReceiptGuard:=
  .both (.equal tag (constant 3)) (.both (.prior leftP) (.both (.prior rightP)
    (.both (oneBit (one signedValidPR dataP))
      (.both (.equal (one ordP leftP) (one ordP rightP)) (eqSelf (three cutNodePR dataP leftP rightP))))))
def invertG :BoundedReceiptGuard:=
  .both (.equal tag (constant 4)) (.both (.prior leftP)
    (.both (oneBit (one signedValidPR dataP))
      (.both (.equal (one first dataP) .zero)
        (.both (.equal (one first (one second dataP)) (constant 5)) (eqSelf (three invertNodePR auxP dataP leftP))))))
def reduceG :BoundedReceiptGuard:=
  .both (.equal tag (constant 5)) (.both (.prior leftP) (.both (.prior rightP)
    (.both (oneBit (one signedValidPR dataP)) (.both (.less .zero (signedRankPR dataP))
      (eqSelf (three reduceNodePR dataP leftP rightP))))))
def elimG :BoundedReceiptGuard:=
  .both (.equal tag (constant 6)) (.both (.prior leftP)
    (.both (.less .zero (one cutP leftP)) (eqSelf (one eliminatePR leftP))))
def metadataGuard :BoundedReceiptGuard:=
  .both (oneBit (one validCode ordP)) (.both (.either (.equal accP .zero) (.equal accP (constant 1)))
    (.either seedG (.either resourceAxG (.either accG (.either cutG (.either invertG (.either reduceG elimG)))))))
def metadataCheckPR : PR 1:=metadataGuard.accepts
def metadataAccept (p:M):Prop:=at1 metadataCheckPR p=O
theorem metadataLocal (p:M):metadataAccept p↔holdsM metadataAccept (.proj 0) p metadataGuard :=
  acceptsLocalModel metadataGuard p
#print axioms metadataLocal
end PALogic.Spec.PA.Signed.Preproof
