import OrdinalAnalysisAdaptersPAModel436.PAModelRenameCommute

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

theorem termRenameChain (x z y : M) :
    ∀ n : M, at1 termHeightPR n≠Z → at2 varPR n z=Z →
      at2 termSubPR (at2 termSubPR n (pairN x (pairN Z z))) (pairN z (pairN Z y)) =
      at2 termSubPR n (pairN x (pairN Z y)) := by
  refine strongQF (fun n : M=>at1 termHeightPR n≠Z → at2 varPR n z=Z →
    at2 termSubPR (at2 termSubPR n (pairN x (pairN Z z))) (pairN z (pairN Z y)) =
    at2 termSubPR n (pairN x (pairN Z y))) (by pra_matrix) ?_
  intro n ih hv hf
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0] at hf ⊢
    rw [varVar] at hf
    have hza : z≠a := by intro e; rw [ite_eq_left e] at hf; exact Equations.nz _ hf
    rw [subVar,subVar]
    by_cases e : x=a
    · rw [ite_eq_left e,subVar,ite_eq_left rfl,ite_eq_left e]
    · rw [ite_eq_right e,subVar,ite_eq_right hza,ite_eq_right e]
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero,subZero,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,varSucc] at hf
    rw [←hp,h2,subSucc,subSucc,subSucc,ih a ha ((uPos _).mp hv) hf]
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
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),subBinary 3 _ _ _ (Or.inl rfl),subBinary 3 _ _ _ (Or.inl rfl),
      ih b hb hvb hfb,ih c hc hvc hfc]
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
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),subBinary 4 _ _ _ (Or.inr rfl),subBinary 4 _ _ _ (Or.inr rfl),
      ih b hb hvb hfb,ih c hc hvc hfc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formRenameChain (x z y : M) (_hxz : x≠z) :
    ∀ n : M, at1 formHeightPR n≠Z → at2 freePR n z=Z →
      at2 safePR n (pairN x (pairN Z z))≠Z →
      at2 formSubPR (at2 formSubPR n (pairN x (pairN Z z))) (pairN z (pairN Z y)) =
      at2 formSubPR n (pairN x (pairN Z y)) := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z → at2 freePR n z=Z →
    at2 safePR n (pairN x (pairN Z z))≠Z →
    at2 formSubPR (at2 formSubPR n (pairN x (pairN Z z))) (pairN z (pairN Z y)) =
    at2 formSubPR n (pairN x (pairN Z y))) (by pra_matrix) ?_
  intro n ih hv hf hs
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv hf ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hv
    change at2 freePR (pairN (lit 0) (pairN b c)) z=Z at hf
    change at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN x (pairN Z z))) (pairN z (pairN Z y)) =
      at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN x (pairN Z y))
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    rw [freeAtom 0 _ _ _ (Or.inl rfl)] at hf
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    rw [subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),
      termRenameChain x z y b hvb hfb,termRenameChain x z y c hvc hfc]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    rw [←hp,h1,←hd,freeAtom 1 _ _ _ (Or.inr rfl)] at hf
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl),
      subAtom 1 _ _ _ (Or.inr rfl),termRenameChain x z y b hvb hfb,termRenameChain x z y c hvc hfc]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    rw [←hp,h3,←hd,freeImp] at hf
    rw [←hp,h3,←hd,safeImp] at hs
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hfb,hfc⟩ := orZero _ _ hf
    obtain ⟨hsb,hsc⟩ := andNZ _ _ hs
    rw [←hp,h3,←hd,subImp,subImp,subImp,ih b hb hvb hfb hsb,ih c hc hvc hfc hsc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,freeNeg] at hf
    rw [←hp,h4,safeNeg] at hs
    rw [←hp,h4,subNeg,subNeg,subNeg,ih a ha ((uPos _).mp hv) hf hs]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd] at hv hf ⊢
    rw [subAll,subAll]
    by_cases e : x=b
    · rw [ite_eq_left e,ite_eq_left e]
      exact formSubAbsent z _ _ hv hf
    · rw [ite_eq_right e,ite_eq_right e,subAll]
      rw [←hp,h5,←hd,safeAll,ite_eq_right e,varVar] at hs
      have hzb : z≠b := by intro f; rw [ite_eq_left f.symm,condS,condZ] at hs; exact hs rfl
      rw [ite_eq_right hzb.symm,condZ,condS] at hs
      rw [freeAll,ite_eq_right hzb] at hf
      rw [ite_eq_right hzb,ih c hc (by rw [formAll] at hv; exact (uPos _).mp hv) hf hs]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termRenameChain
#print axioms formRenameChain
end PALogic.Spec.PA.NumericSyntax.Model
