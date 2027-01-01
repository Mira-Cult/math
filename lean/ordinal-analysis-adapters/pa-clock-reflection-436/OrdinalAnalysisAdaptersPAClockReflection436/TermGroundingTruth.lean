import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermSubstitution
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

theorem termEvalEnvCongr (e e':M)(h:∀ x:M,at2 wordGetDPR x e=at2 wordGetDPR x e'): ∀ n:M, at1 termHeightPR n≠Z→
    at2 termEvalPR n e=at2 termEvalPR n e':=by
  refine strongQF (fun n:M=>at1 termHeightPR n≠Z→at2 termEvalPR n e=at2 termEvalPR n e') (by pra_matrix) ?_
  intro n ih hv
  let k := Aperture.PRA.Packed.F n
  let a := Aperture.PRA.Packed.G n
  have hp : pairN k a=n := decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,evalVar,evalVar];exact h a
  by_cases h1:k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha:a=Z
    · rw [ha,evalZero,evalZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2:k=lit 2
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,evalSucc,evalSucc,ih a ha ((uPos _).mp hv)]
  by_cases h3:k=lit 3
  · let d:=Aperture.PRA.Packed.F a
    let c:=Aperture.PRA.Packed.G a
    have hd:pairN d c=a:=decodePair _
    have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h3,←hd,evalAdd,evalAdd,ih d hb hvb,ih c hc hvc]
  by_cases h4:k=lit 4
  · let d:=Aperture.PRA.Packed.F a
    let c:=Aperture.PRA.Packed.G a
    have hd:pairN d c=a:=decodePair _
    have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h4,←hd,evalMul,evalMul,ih d hb hvb,ih c hc hvc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem termEvalGroundStep (x e t:M)(ht:at1 termHeightPR t≠Z):
    at2 termEvalPR (at2 termSubPR t (pairN x (at1 numeralRaw (at2 wordGetDPR x e)))) e=at2 termEvalPR t e:=by
  rw [termEvalSub _ _ _ _ ht,evalNumeralRaw]
  apply termEvalEnvCongr _ _ _ _ ht
  intro y;rw [setDynExactPRA]
  by_cases hy:y=x
  · rw [hy,ite_eq_left rfl]
  · rw [ite_eq_right hy]
#print axioms termEvalEnvCongr
#print axioms termEvalGroundStep
end PALogic.Spec.PA.NumericSyntax.Model
