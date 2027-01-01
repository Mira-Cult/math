import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaSubstitution

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR logicalAlphaRawPR logicalSizePR

theorem logicalAlphaSize (o : M) : ∀ n : M, at1 formHeightPR n≠Z →
    at1 logicalSizePR (at2 logicalAlphaRawPR n o)=at1 logicalSizePR n := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z →
    at1 logicalSizePR (at2 logicalAlphaRawPR n o)=at1 logicalSizePR n) (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at1 logicalSizePR (at2 logicalAlphaRawPR (pairN (lit 0) (pairN b c)) o)=at1 logicalSizePR (pairN (lit 0) (pairN b c))
    rw [logicalAlphaAtom 0 _ _ _ (Or.inl rfl)]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,logicalAlphaAtom 1 _ _ _ (Or.inr rfl)]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,logicalAlphaImp,logicalSizeImp,logicalSizeImp,ih b hb hvb,ih c hc hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,logicalAlphaNeg,logicalSizeNeg,logicalSizeNeg,ih a ha ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    have hvc := (uPos _).mp hv
    rw [←hp,h5,←hd,logicalAlphaAll,logicalSizeAll,logicalSizeAll,
      logicalSizeSub _ _ _ (logicalAlphaValidRaw o c hvc),ih c hc hvc]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms logicalAlphaSize
end PALogic.Spec.PA.NumericSyntax.Model
