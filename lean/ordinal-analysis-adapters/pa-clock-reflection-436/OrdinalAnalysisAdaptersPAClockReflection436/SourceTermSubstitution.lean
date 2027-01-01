import OrdinalAnalysisAdaptersPAClockReflection436.DynamicEnvironmentPRA
import OrdinalAnalysisAdaptersPAModel436.SourceTermValueModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR termSubPR termEvalPR dynamicSetPR wordGetDPR

theorem termEvalSub (x t e:M): ∀ n:M, at1 termHeightPR n≠Z→
    at2 termEvalPR (at2 termSubPR n (pairN x t)) e=
      at2 termEvalPR n (setDyn x (at2 termEvalPR t e) e):=by
  refine strongQF (fun n:M=>at1 termHeightPR n≠Z→
    at2 termEvalPR (at2 termSubPR n (pairN x t)) e=
      at2 termEvalPR n (setDyn x (at2 termEvalPR t e) e)) (by pra_matrix) ?_
  intro n ih hv
  let k := Aperture.PRA.Packed.F n
  let a := Aperture.PRA.Packed.G n
  have hp : pairN k a=n := decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,subVar,evalVar,setDynExactPRA]
    by_cases h:x=a
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),evalVar]
  by_cases h1:k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha:a=Z
    · rw [ha,subZero,evalZero,evalZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2:k=lit 2
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,subSucc,evalSucc,evalSucc,ih a ha ((uPos _).mp hv)]
  by_cases h3:k=lit 3
  · let d:=Aperture.PRA.Packed.F a
    let c:=Aperture.PRA.Packed.G a
    have hd:pairN d c=a:=decodePair _
    have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),evalAdd,evalAdd,ih d hb hvb,ih c hc hvc]
  by_cases h4:k=lit 4
  · let d:=Aperture.PRA.Packed.F a
    let c:=Aperture.PRA.Packed.G a
    have hd:pairN d c=a:=decodePair _
    have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),evalMul,evalMul,ih d hb hvb,ih c hc hvc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem evalNumeralRaw (e:M): ∀ n:M, at2 termEvalPR (at1 numeralRaw n) e=n:=by
  apply Aperture.PRA.Model.induction (fun n:M=>at2 termEvalPR (at1 numeralRaw n) e=n) (by pra_matrix)
  · rw [numeralRawZero,evalZero]
  · intro n ih;rw [numeralRawSucc,evalSucc,ih]

theorem termEvalUpdateAbsent (x v e t:M)(ht:at1 termHeightPR t≠Z)(h:at2 varPR t x=Z):
    at2 termEvalPR t (setDyn x v e)=at2 termEvalPR t e:=by
  have q:=termEvalSub x (at1 numeralRaw v) e t ht
  rw [termSubAbsent _ _ _ ht h,evalNumeralRaw] at q
  exact q.symm

#print axioms evalNumeralRaw
#print axioms termEvalUpdateAbsent
#print axioms termEvalSub
end PALogic.Spec.PA.NumericSyntax.Model
