import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaTransport
import OrdinalAnalysisAdaptersPAModel436.PAModelRenameCommute

/-! Exact low-namespace substitution commutation for the actual
logical-size alpha normalizer. Reserved binders depend only on logical
skeleton size, not on the inserted term. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR logicalAlphaRawPR logicalSizePR

theorem logicalAlphaSubstitute (o x t : M) (hx : x<ₚo) (ht : at1 termHeightPR t≠Z) :
    ∀ n : M, n<ₚo → at1 formHeightPR n≠Z → at2 safePR n (pairN x t)≠Z →
      at2 logicalAlphaRawPR (at2 formSubPR n (pairN x t)) o =
        at2 formSubPR (at2 logicalAlphaRawPR n o) (pairN x t) := by
  refine strongQF (fun n : M=>n<ₚo → at1 formHeightPR n≠Z → at2 safePR n (pairN x t)≠Z →
    at2 logicalAlphaRawPR (at2 formSubPR n (pairN x t)) o =
      at2 formSubPR (at2 logicalAlphaRawPR n o) (pairN x t)) (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv hs
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at2 logicalAlphaRawPR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN x t)) o =
      at2 formSubPR (at2 logicalAlphaRawPR (pairN (lit 0) (pairN b c)) o) (pairN x t)
    rw [subAtom 0 _ _ _ (Or.inl rfl),logicalAlphaAtom 0 _ _ _ (Or.inl rfl),logicalAlphaAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl)]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),logicalAlphaAtom 1 _ _ _ (Or.inr rfl),
      logicalAlphaAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl)]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    rw [←hp,h3,←hd,safeImp] at hs
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hsb,hsc⟩ := andNZ _ _ hs
    rw [←hp,h3,←hd,subImp,logicalAlphaImp,logicalAlphaImp,subImp,
      ih b hb (leTrans hb (leTrans (leStep _) hn)) hvb hsb,
      ih c hc (leTrans hc (leTrans (leStep _) hn)) hvc hsc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,safeNeg] at hs
    rw [←hp,h4,subNeg,logicalAlphaNeg,logicalAlphaNeg,subNeg,ih a ha (leTrans ha (leTrans (leStep _) hn)) ((uPos _).mp hv) hs]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have hco := leTrans hc (leTrans (leStep _) hn)
    let y := o⊕ₚat1 logicalSizePR n
    have hy : o<ₚy := nameAbove _ _ (logicalSizePositive n hv)
    have hxy : x≠y := ltNe (leTrans hx (leTrans (leStep _) hy))
    rw [←hp,h5,←hd,formAll] at hv
    have hvc := (uPos _).mp hv
    rw [←hp,h5,←hd,safeAll] at hs
    have ey : o⊕ₚat1 logicalSizePR (pairN (lit 5) (pairN b c))=y := by unfold y; rw [←hp,h5,←hd]
    rw [←hp,h5,←hd,subAll]
    by_cases e : x=b
    · rw [ite_eq_left e,logicalAlphaAll,ey,subAll,ite_eq_right hxy]
      have abs : at2 freePR (at2 formSubPR (at2 logicalAlphaRawPR c o) (pairN b (pairN Z y))) x=Z := by
        rw [e]
        exact formFreeRemoved b _ (by rw [varVar,ite_eq_right (e ▸ hxy)]) _ (logicalAlphaValidRaw o c hvc)
      rw [formSubAbsent x t _ (formSubHeight b _ (by rw [termVar];exact Equations.nz _) _ (logicalAlphaValidRaw o c hvc)) abs]
    · rw [ite_eq_right e] at hs
      have htb : at2 varPR t b=Z := by
        by_cases h : at2 varPR t b=Z
        · exact h
        · rw [condNZ h,condZ] at hs
          exact False.elim (hs rfl)
      rw [htb,condZ,condS] at hs
      rw [ite_eq_right e,logicalAlphaAll,logicalAlphaAll,ey]
      have ey' : o⊕ₚat1 logicalSizePR (pairN (lit 5) (pairN b (at2 formSubPR c (pairN x t))))=y := by
        rw [logicalSizeAll,logicalSizeSub x t c hvc,←logicalSizeAll b c,ey]
      rw [ey',subAll,ite_eq_right hxy,ih c hc hco hvc hs]
      change pairN (lit 5) (pairN y (at2 formSubPR (at2 formSubPR (at2 logicalAlphaRawPR c o) (pairN x t)) (pairN b (pairN Z y)))) =
        pairN (lit 5) (pairN y (at2 formSubPR (at2 formSubPR (at2 logicalAlphaRawPR c o) (pairN b (pairN Z y))) (pairN x t)))
      rw [formRenameCommute x t b y e hxy ht htb _ (logicalAlphaValidRaw o c hvc)]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms logicalAlphaSubstitute
end PALogic.Spec.PA.NumericSyntax.Model
