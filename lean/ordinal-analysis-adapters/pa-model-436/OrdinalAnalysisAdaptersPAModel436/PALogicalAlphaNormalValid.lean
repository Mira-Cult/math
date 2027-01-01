import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model (mmax)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR logicalAlphaRawPR

theorem logicalAlphaValidRaw (o : M) : ∀ n : M, at1 formHeightPR n≠Z →
    at1 formHeightPR (at2 logicalAlphaRawPR n o)≠Z := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z → at1 formHeightPR (at2 logicalAlphaRawPR n o)≠Z) (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (at2 logicalAlphaRawPR (pairN (lit 0) (pairN b c)) o)≠Z
    rw [logicalAlphaAtom 0 _ _ _ (Or.inl rfl)]
    exact hv
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,logicalAlphaAtom 1 _ _ _ (Or.inr rfl)]
    rwa [←hp,h1,←hd] at hv
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,logicalAlphaImp,formImp]
    exact (bPos _ _).mpr ⟨ih b hb hvb,ih c hc hvc⟩
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,logicalAlphaNeg,formNeg]
    exact (uPos _).mpr (ih a ha ((uPos _).mp hv))
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,logicalAlphaAll,formAll]
    apply (uPos _).mpr
    apply formSubHeight
    · rw [termVar];exact Equations.nz _
    · exact ih c hc ((uPos _).mp hv)
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

theorem logicalAlphaSafeOutside (o u z : M) : ∀ n : M, at1 formHeightPR n≠Z →
    (z≤ₚo ∨ o⊕ₚat1 logicalSizePR n<ₚz) →
    at2 safePR (at2 logicalAlphaRawPR n o) (pairN u (pairN Z z))=O := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z →
    (z≤ₚo ∨ o⊕ₚat1 logicalSizePR n<ₚz) →
    at2 safePR (at2 logicalAlphaRawPR n o) (pairN u (pairN Z z))=O)
    (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hv hn
  have lower (t : M) (h : at1 logicalSizePR t<ₚat1 logicalSizePR n) :
      z≤ₚo ∨ o⊕ₚat1 logicalSizePR t<ₚz := by
    rcases hn with le|lt
    · exact Or.inl le
    · exact Or.inr (leTrans (ltAddLeft o _ _ h) (leTrans (leStep _) lt))
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at2 safePR (at2 logicalAlphaRawPR (pairN (lit 0) (pairN b c)) o) (pairN u (pairN Z z))=O
    rw [logicalAlphaAtom 0 _ _ _ (Or.inl rfl),safeAtom 0 _ _ _ (Or.inl rfl)]
    rfl
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,logicalAlphaAtom 1 _ _ _ (Or.inr rfl),safeAtom 1 _ _ _ (Or.inr rfl)]
    rfl
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have he : at1 formHeightPR n = bHM (at1 formHeightPR b) (at1 formHeightPR c) := by rw [←hp,h3,←hd,formImp]
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp (he ▸ hv)
    have lb := lower b (by rw [←hp,h3,←hd,logicalSizeImp]; exact leSucc (leParts _ _))
    have lc := lower c (by rw [←hp,h3,←hd,logicalSizeImp]; exact leSucc (leParts' _ _))
    rw [←hp,h3,←hd,logicalAlphaImp,safeImp,ih b hb hvb lb,ih c hc hvc lc,condNZ (show O≠(Z:M) from Equations.nz _)]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    have he : at1 formHeightPR n = uHM (at1 formHeightPR a) := by rw [←hp,h4,formNeg]
    have hva := (uPos _).mp (he ▸ hv)
    have la := lower a (by rw [←hp,h4,logicalSizeNeg]; exact leR _)
    rw [←hp,h4,logicalAlphaNeg,safeNeg,ih a ha hva la]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have he : at1 formHeightPR n = uHM (at1 formHeightPR c) := by rw [←hp,h5,←hd,formAll]
    have hvc := (uPos _).mp (he ▸ hv)
    have lc := lower c (by rw [←hp,h5,←hd,logicalSizeAll]; exact leR _)
    let y := o⊕ₚat1 logicalSizePR n
    have hy : z≠y := by
      intro e
      rcases hn with le|lt
      · rw [e] at le
        exact notLT o (leTrans (nameAbove _ _ (logicalSizePositive n hv)) le)
      · rw [e] at lt
        exact notLT y lt
    rw [←hp,h5,←hd,logicalAlphaAll]
    rw [show o⊕ₚat1 logicalSizePR (pairN (lit 5) (pairN b c))=y from by unfold y; rw [←hp,h5,←hd]]
    rw [safeAll]
    by_cases e : u=y
    · rw [ite_eq_left e];rfl
    · rw [ite_eq_right e,varVar,ite_eq_right hy.symm,condZ,condS,
        safeSubInvariant _ _ _ _ _ (logicalAlphaValidRaw o c hvc),ih c hc hvc lc]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms logicalAlphaValidRaw
#print axioms logicalAlphaSafeOutside
end PALogic.Spec.PA.NumericSyntax.Model
