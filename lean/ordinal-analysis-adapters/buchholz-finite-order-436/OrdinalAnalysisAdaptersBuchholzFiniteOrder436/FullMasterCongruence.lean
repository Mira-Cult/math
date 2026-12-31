import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RawCodeCongruence
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullMasterSupportBound
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.Batch
open scoped Classical
attribute [local irreducible] masterValid masterRowValid dynamicPayloadValid dynamicHistoryValid dynamicAccept at2

theorem masterBlocksRawSupport (a d g w : Nat) :
    RawSupport Codes.flatMasterBlocks a (encode d (encode g w)) ↔ RawSupport Codes.flatPayload a w := by
  change at2 (indexSupport (indexSupport Codes.flatPayload.support)) a (encode d (encode g w))=1 ↔ _
  rw [indexSupportNat,indexSupportNat]

theorem masterBlocksRawValid (r : PR 3) (p d g w : Nat) :
    at2 (Codes.flatMasterBlocks.valid r) p (encode d (encode g w)) =
      if d < g then 0 else at2 ((block g (d-g)).valid r) p w :=
  masterValidNat r p d g w

theorem masterBlocksRawBefore (r : PR 3) (p d e g h w v : Nat) :
    at3 (Codes.flatMasterBlocks.before r) p (encode d (encode g w)) (encode e (encode h v))=1 ↔ 
      d < e∨d=e∧(g < h∨g=h∧at3 (Codes.flatPayload.before r) p w v=1) := by
  change at3 (indexBefore (indexBefore (Codes.flatPayload.before r))) p (encode d (encode g w)) (encode e (encode h v))=1 ↔ _
  rw [indexBeforeIff,indexBeforeIff]

theorem masterBlocksValidCongrEnc (r s : PR 3) (p q d g w : Nat) (hr : BaseLT r p) (hs : BaseLT s q)
    (ag : RawAgrees Codes.flatMasterBlocks r s p q id (encode d (encode g w)) (encode d (encode g w))) :
    at2 (Codes.flatMasterBlocks.valid s) q (encode d (encode g w))=1 ↔ at2 (Codes.flatMasterBlocks.valid r) p (encode d (encode g w))=1 := by
  rw [masterBlocksRawValid,masterBlocksRawValid]
  by_cases h:d < g
  · simp only [h,ite_true]
  · simp only [h,ite_false]
    apply (prefCongruence (historyTransport g (d-g)).congruence emptyTransport.congruence).valid r s p q w hr hs
    intro a b ha hb
    change at2 (block g (d-g)).support a w=1 at ha
    change at2 (block g (d-g)).support b w=1 at hb
    rw [blockSupportCodeEq] at ha hb
    exact ag a b ((masterBlocksRawSupport a d g w).mpr ha) ((masterBlocksRawSupport b d g w).mpr hb)

theorem masterBlocksBeforeCongrEnc (r s : PR 3) (p q d e g h w v : Nat) (hr : BaseLT r p) (hs : BaseLT s q)
    (ag : RawAgrees Codes.flatMasterBlocks r s p q id (encode d (encode g w)) (encode e (encode h v))) :
    at3 (Codes.flatMasterBlocks.before s) q (encode d (encode g w)) (encode e (encode h v))=1 ↔ 
    at3 (Codes.flatMasterBlocks.before r) p (encode d (encode g w)) (encode e (encode h v))=1 := by
  rw [masterBlocksRawBefore,masterBlocksRawBefore]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  exact (prefCongruence (historyTransport 0 0).congruence emptyTransport.congruence).before r s p q w v hr hs
    (fun a b ha hb=>ag a b ((masterBlocksRawSupport a d g w).mpr ha) ((masterBlocksRawSupport b e h v).mpr hb))

theorem masterBlocksCongruence : CodeCongruence Codes.flatMasterBlocks where
  valid:=by
    intro r s p q t hr hs ag
    let d:=(decode t).1
    let z:=(decode t).2
    let g:=(decode z).1
    let w:=(decode z).2
    have e:encode d (encode g w)=t:=(congrArg (encode d) (encoded z)).trans (encoded t)
    rw [←e] at ag ⊢
    exact masterBlocksValidCongrEnc r s p q d g w hr hs ag
  before:=by
    intro r s p q t u hr hs ag
    let d:=(decode t).1
    let z:=(decode t).2
    let g:=(decode z).1
    let w:=(decode z).2
    let e:=(decode u).1
    let y:=(decode u).2
    let h:=(decode y).1
    let v:=(decode y).2
    have et:encode d (encode g w)=t:=(congrArg (encode d) (encoded z)).trans (encoded t)
    have eu:encode e (encode h v)=u:=(congrArg (encode e) (encoded y)).trans (encoded u)
    rw [←et,←eu] at ag ⊢
    exact masterBlocksBeforeCongrEnc r s p q d e g h w v hr hs ag

theorem fullMasterCongruence : CodeCongruence combinedFullMaster :=
  prefCongruence uTransport.congruence (sumCongruence omegaTransport.congruence masterBlocksCongruence)

#print axioms fullMasterCongruence
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

