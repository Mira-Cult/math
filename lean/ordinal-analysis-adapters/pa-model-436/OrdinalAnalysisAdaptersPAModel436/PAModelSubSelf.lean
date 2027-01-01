import OrdinalAnalysisAdaptersPAModel436.PAModelSubCompose

/-! Literal self-substitution on arbitrary admitted numeric PA syntax. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR

theorem termSelf (x : M) :
    ∀ n : M, at1 termHeightPR n≠Z →
      at2 termSubPR n (pairN x (pairN Z x))=n := by
  refine strongQF (fun n : M=>at1 termHeightPR n≠Z → at2 termSubPR n (pairN x (pairN Z x))=n) (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,subVar]
    split
    · rename_i h; rw [h]
    · rfl
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,subSucc,ih a ha ((uPos _).mp hv)]
  by_cases h3 : k=lit 3
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),ih b hb hvb,ih c hc hvc]
  by_cases h4 : k=lit 4
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),ih b hb hvb,ih c hc hvc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formSelf (x : M) :
    ∀ n : M, at1 formHeightPR n≠Z →
      at2 formSubPR n (pairN x (pairN Z x))=n := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z → at2 formSubPR n (pairN x (pairN Z x))=n) (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hv
    change at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN x (pairN Z x))=_
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [subAtom 0 _ _ _ (Or.inl rfl),termSelf x b hvb,termSelf x c hvc]
    rfl
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),termSelf x b hvb,termSelf x c hvc]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,ih b hb hvb,ih c hc hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,ih a ha ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,subAll]
    split
    · rfl
    · rw [ih c hc ((uPos _).mp hv)]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termSelf
#print axioms formSelf
end PALogic.Spec.PA.NumericSyntax.Model
