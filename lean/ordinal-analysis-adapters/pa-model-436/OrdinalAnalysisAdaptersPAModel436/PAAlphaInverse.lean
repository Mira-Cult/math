import OrdinalAnalysisAdaptersPAModel436.PAModelSubSelf
import OrdinalAnalysisAdaptersPAModel436.PAModelSafeInvariant

/-! Exact inverse of a capture-guarded variable renaming, at arbitrary
(nonstandard) admitted raw syntax codes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR

theorem orZero (a b : M) (h : cond a b O=Z) : a=Z ∧ b=Z := by
  by_cases e : a=Z
  · rw [e,condZ] at h
    exact ⟨e,h⟩
  · rw [condNZ e] at h
    exact False.elim (Equations.nz _ h)

theorem andNZ (a b : M) (h : cond a Z b≠Z) : a≠Z ∧ b≠Z := by
  by_cases e : a=Z
  · rw [e,condZ] at h
    exact False.elim (h rfl)
  · rw [condNZ e] at h
    exact ⟨e,h⟩

theorem termRenameInverse (x y : M) :
    ∀ n : M, at1 termHeightPR n≠Z → at2 varPR n y=Z →
      at2 termSubPR (at2 termSubPR n (pairN x (pairN Z y))) (pairN y (pairN Z x))=n := by
  refine strongQF (fun n : M=>at1 termHeightPR n≠Z → at2 varPR n y=Z →
    at2 termSubPR (at2 termSubPR n (pairN x (pairN Z y))) (pairN y (pairN Z x))=n)
    (by pra_matrix) ?_
  intro n ih hv hf
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0] at hf ⊢
    rw [varVar] at hf
    have hya : y≠a := by intro e; rw [ite_eq_left e] at hf; exact Equations.nz _ hf
    rw [subVar]
    by_cases e : x=a
    · rw [ite_eq_left e,subVar,ite_eq_left rfl,e]
    · rw [ite_eq_right e,subVar,ite_eq_right hya]
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,varSucc] at hf
    rw [←hp,h2,subSucc,subSucc,ih a ha ((uPos _).mp hv) hf]
  by_cases h3 : k=lit 3
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    rw [←hp,h3,←hd,varBinary 3 _ _ _ (Or.inl rfl)] at hf
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),subBinary 3 _ _ _ (Or.inl rfl),ih b hb hvb hfb,ih c hc hvc hfc]
  by_cases h4 : k=lit 4
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    rw [←hp,h4,←hd,varBinary 4 _ _ _ (Or.inr rfl)] at hf
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),subBinary 4 _ _ _ (Or.inr rfl),ih b hb hvb hfb,ih c hc hvc hfc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formRenameInverse (x y : M) (hxy : x≠y) :
    ∀ n : M, at1 formHeightPR n≠Z → at2 freePR n y=Z →
      at2 safePR n (pairN x (pairN Z y))≠Z →
      at2 safePR n (pairN y (pairN Z x))≠Z →
      at2 formSubPR (at2 formSubPR n (pairN x (pairN Z y))) (pairN y (pairN Z x))=n := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z → at2 freePR n y=Z →
    at2 safePR n (pairN x (pairN Z y))≠Z → at2 safePR n (pairN y (pairN Z x))≠Z →
    at2 formSubPR (at2 formSubPR n (pairN x (pairN Z y))) (pairN y (pairN Z x))=n)
    (by pra_matrix) ?_
  intro n ih hv hf hs ht
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv hf ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hv
    change at2 freePR (pairN (lit 0) (pairN b c)) y=Z at hf
    change at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN x (pairN Z y))) (pairN y (pairN Z x))=_
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    rw [freeAtom 0 _ _ _ (Or.inl rfl)] at hf
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    rw [subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),
      termRenameInverse x y b hvb hfb,termRenameInverse x y c hvc hfc]
    rfl
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    rw [←hp,h1,←hd,freeAtom 1 _ _ _ (Or.inr rfl)] at hf
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl),
      termRenameInverse x y b hvb hfb,termRenameInverse x y c hvc hfc]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    rw [←hp,h3,←hd,freeImp] at hf
    rw [←hp,h3,←hd,safeImp] at hs ht
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    obtain ⟨hsb,hsc⟩ := andNZ _ _ hs
    obtain ⟨htb,htc⟩ := andNZ _ _ ht
    rw [←hp,h3,←hd,subImp,subImp,ih b hb hvb hfb hsb htb,ih c hc hvc hfc hsc htc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,freeNeg] at hf
    rw [←hp,h4,safeNeg] at hs ht
    rw [←hp,h4,subNeg,subNeg,ih a ha ((uPos _).mp hv) hf hs ht]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,safeAll] at hs ht
    have hxb : x≠b := by
      intro e
      rw [e,ite_eq_right (Ne.symm (e ▸ hxy)),varVar,ite_eq_left rfl,condS,condZ] at ht
      exact ht rfl
    have hyb : y≠b := by
      intro e
      rw [e,ite_eq_right (e ▸ hxy),varVar,ite_eq_left rfl,condS,condZ] at hs
      exact hs rfl
    rw [ite_eq_right hxb,varVar,ite_eq_right hyb.symm,condZ,condS] at hs
    rw [ite_eq_right hyb,varVar,ite_eq_right hxb.symm,condZ,condS] at ht
    rw [←hp,h5,←hd,freeAll,ite_eq_right hyb] at hf
    rw [←hp,h5,←hd,subAll,ite_eq_right hxb,subAll,ite_eq_right hyb,
      ih c hc ((uPos _).mp hv) hf hs ht]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termRenameInverse
#print axioms formRenameInverse
end PALogic.Spec.PA.NumericSyntax.Model
