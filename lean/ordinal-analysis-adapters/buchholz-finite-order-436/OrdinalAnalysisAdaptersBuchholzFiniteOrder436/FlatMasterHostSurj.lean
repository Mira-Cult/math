import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatMasterHostBounds
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatMasterSupportTransfer
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before masterValid masterRowValid dynamicPayloadValid dynamicHistoryValid dynamicAccept at2
variable (K : Codes) (G : Grammar K)

theorem masterPayloadSurj (d g p : Nat)
    (hv : at2 (Codes.flatMaster.valid (rbase K)) 0 (encode 2 (encode d (encode g p)))=1)
    (hs : ∀ a,at2 Codes.flatMaster.support a (encode 2 (encode d (encode g p)))=1→admitted K a) :
    g < d+1 ∧ ∃ x : Payload K G g (d-g),payloadEncode K G g (d-g) x=p :=
  ⟨Nat.lt_succ_of_le (Nat.le_of_not_gt (masterPayloadBounds K d g p hv).1),
    payloadSurj K G g (d-g) p (masterPayloadBounds K d g p hv).2
      (masterPayloadSupports K d g p hs)⟩

theorem fullMasterEncodeSurj (c : Nat) (hv : at2 (Codes.flatMaster.valid (rbase K)) 0 c=1)
    (hs : ∀ a,at2 Codes.flatMaster.support a c=1→admitted K a) :
    ∃ p : FullMasterLabel K G,fullMasterEncode K G p=c := by
  let i:Nat:=(decode c).1
  let w:Nat:=(decode c).2
  have e:encode i w=c:=encoded c
  by_cases h0:i=0
  · refine ⟨⟨⟨false⟩,⟨w⟩⟩,?_⟩
    change encode 0 w=c
    exact (congrArg (fun j=>encode j w) h0.symm).trans e
  · by_cases h2:i=2
    · let d:=(decode w).1
      let z:=(decode w).2
      let g:=(decode z).1
      let p:=(decode z).2
      have we:encode d z=w:=encoded w
      have ze:encode g p=z:=encoded z
      have ce:encode 2 (encode d (encode g p))=c :=
        (congrArg (fun q=>encode 2 (encode d q)) ze).trans ((congrArg (encode 2) we).trans ((congrArg (fun j=>encode j w) h2.symm).trans e))
      have hvc : at2 (Codes.flatMaster.valid (rbase K)) 0 (encode 2 (encode d (encode g p)))=1 :=
        (congrArg (at2 (Codes.flatMaster.valid (rbase K)) 0) ce).trans hv
      have hsc (a:Nat) : at2 Codes.flatMaster.support a (encode 2 (encode d (encode g p)))=1→admitted K a :=
        fun h=>hs a ((congrArg (at2 Codes.flatMaster.support a) ce).symm.trans h)
      obtain ⟨hg,x,hx⟩:=masterPayloadSurj K G d g p hvc hsc
      refine ⟨⟨⟨true⟩,⟨⟨⟨d⟩,⟨⟨g,hg⟩⟩⟩,x⟩⟩,?_⟩
      change encode 2 (encode d (encode g (payloadEncode K G g (d-g) x)))=c
      exact (congrArg (fun z=>encode 2 (encode d (encode g z))) hx).trans ce
    · have he:at2 (Codes.flatMaster.valid (rbase K)) 0 (encode i w)=1 :=
        (congrArg (at2 (Codes.flatMaster.valid (rbase K)) 0) e).trans hv
      have h:0=1 := (ite_eq_right h2).symm.trans ((ite_eq_right h0).symm.trans ((flatMasterValidEval (rbase K) 0 i w).symm.trans he))
      exact False.elim (Nat.zero_ne_one h)

#print axioms fullMasterEncodeSurj
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

