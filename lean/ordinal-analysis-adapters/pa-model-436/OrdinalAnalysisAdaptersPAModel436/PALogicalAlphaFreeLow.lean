import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaSubstitution

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR logicalAlphaRawPR logicalSizePR

theorem logicalAlphaFreeLow (o z : M) (hz : z≤ₚo) :
    ∀ n : M, at1 formHeightPR n≠Z → at2 freePR n z=Z →
      at2 freePR (at2 logicalAlphaRawPR n o) z=Z := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z → at2 freePR n z=Z →
    at2 freePR (at2 logicalAlphaRawPR n o) z=Z) (by pra_matrix) ?_
  intro n ih hv hf
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at2 freePR (at2 logicalAlphaRawPR (pairN (lit 0) (pairN b c)) o) z=Z
    rw [logicalAlphaAtom 0 _ _ _ (Or.inl rfl)]
    rwa [←hp,h0,←hd] at hf
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,logicalAlphaAtom 1 _ _ _ (Or.inr rfl)]
    rwa [←hp,h1,←hd] at hf
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    rw [←hp,h3,←hd,freeImp] at hf
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    rw [←hp,h3,←hd,logicalAlphaImp,freeImp,ih b hb hvb hfb,ih c hc hvc hfc,condZ]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,freeNeg] at hf
    rw [←hp,h4,logicalAlphaNeg,freeNeg,ih a ha ((uPos _).mp hv) hf]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    let y := o⊕ₚat1 logicalSizePR n
    have hy := nameAbove o _ (logicalSizePositive n hv)
    have hzy : z≠y := ltNe (ltOfLELT hz hy)
    rw [←hp,h5,←hd,formAll] at hv
    have hvc := (uPos _).mp hv
    rw [←hp,h5,←hd,freeAll] at hf
    rw [←hp,h5,←hd,logicalAlphaAll,show o⊕ₚat1 logicalSizePR (pairN (lit 5) (pairN b c))=y from by unfold y; rw [←hp,h5,←hd],freeAll,ite_eq_right hzy]
    by_cases e : z=b
    · rw [e]
      exact formFreeRemoved b _ (by rw [varVar,ite_eq_right (e ▸ hzy)]) _ (logicalAlphaValidRaw o c hvc)
    · rw [ite_eq_right e] at hf
      exact formFreePreserved b _ z (by rw [varVar,ite_eq_right hzy]) _
        (logicalAlphaValidRaw o c hvc) (ih c hc hvc hf)
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms logicalAlphaFreeLow
end PALogic.Spec.PA.NumericSyntax.Model
