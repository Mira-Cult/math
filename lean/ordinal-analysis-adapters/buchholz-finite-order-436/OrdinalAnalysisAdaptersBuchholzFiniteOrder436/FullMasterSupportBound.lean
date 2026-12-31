import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatMasterHostSurj
import ArithmeticCoding.PairingOrder
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Z3Source Z3Source.Diagram
open FiniteOrderAnalysis.HenkinStandardNumerals FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare
open Aperture.Bridge Aperture.PRA Aperture.Batch Aperture.Code Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open OrdinalAnalysis
open scoped Classical
noncomputable section

theorem uSupportBoundNat (a t : Nat) (h : at2 Codes.U.support a t=1) : a<t := by
  let M:=Classical.choice (someDiagram 2)
  let B : Base:=⟨2,by decide,M⟩
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let C:=Literal.uNumeric T K E
  apply supportBoundNat C
  change support (codes (Literal.uNumeric T K E)) a t
  rw [uCodes T K E]
  exact h

theorem payloadSupportBoundNat (a t : Nat) (h : at2 Codes.flatPayload.support a t=1) : a<t := by
  let M:=Classical.choice (someDiagram 2)
  let B : Base:=⟨2,by decide,M⟩
  have hn:0+2≤B.level:=by rfl
  let C:=prefixSum (HenkinDecoratedWords.fixedNumeric 0 0 hn) (empty B)
  apply supportBoundNat C
  change support (codes (prefixSum (HenkinDecoratedWords.fixedNumeric 0 0 hn) (empty B))) a t
  rw [prefixCodes,historyCodes,emptyCodes]
  exact h

theorem flatMasterSupportBoundNat (a t : Nat) (h : at2 Codes.flatMaster.support a t=1) : a<t := by
  let i:=(decode t).1
  let w:=(decode t).2
  have e:encode i w=t:=encoded t
  have h':at2 Codes.flatMaster.support a (encode i w)=1:=(congrArg (at2 Codes.flatMaster.support a) e).trans h
  have hi:i=2:=by
    by_contra ne
    have ze := (flatMasterSupportEval a i w).trans (ite_eq_right ne)
    exact Nat.zero_ne_one (ze.symm.trans h')
  let d:=(decode w).1
  let z:=(decode w).2
  let g:=(decode z).1
  let p:=(decode z).2
  have ce:encode 2 (encode d (encode g p))=t:=
    (congrArg (fun q=>encode 2 (encode d q)) (encoded z)).trans
      ((congrArg (encode 2) (encoded w)).trans ((congrArg (fun x=>encode x w) hi.symm).trans e))
  have he : at2 Codes.flatMaster.support a (encode 2 (encode d (encode g p)))=1:=
    (congrArg (at2 Codes.flatMaster.support a) ce).trans h
  have hp := payloadSupportBoundNat a p ((masterPayloadSupportEq d g p a).symm.trans he)
  have pl:=Aperture.Batch.encode_leRight g p
  have zl:=Aperture.Batch.encode_leRight d (encode g p)
  have wl:=Aperture.Batch.encode_leRight 2 (encode d (encode g p))
  omega

def combinedFullMaster : Codes := Codes.prefixed Codes.U Codes.flatMaster

theorem fullMasterSupportBound (a t : Nat) (h : support combinedFullMaster a t) : a<t := by
  let i:=(decode t).1
  let w:=(decode t).2
  have e:encode i w=t:=encoded t
  change at2 (supportSum Codes.U.support Codes.flatMaster.support) a t=1 at h
  rw [←e,supportSumNat] at h
  by_cases h0:i=0
  · rw [ite_eq_left h0] at h
    exact Nat.lt_of_lt_of_le (uSupportBoundNat _ _ h) (e ▸ Aperture.Batch.encode_leRight i w)
  · by_cases h2:i=2
    · rw [ite_eq_right h0,ite_eq_left h2] at h
      exact Nat.lt_of_lt_of_le (flatMasterSupportBoundNat _ _ h) (e ▸ Aperture.Batch.encode_leRight i w)
    · rw [ite_eq_right h0,ite_eq_right h2] at h
      contradiction

#print axioms fullMasterSupportBound
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

