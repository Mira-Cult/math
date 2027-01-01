import OrdinalAnalysisAdaptersPAModel436.PAModelFresh

/-! Exact free-variable and capture-safety guards after inserting a
shifted schematic argument in a small arbitrary-model PA predicate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR

theorem termFreeAfterSub (z t x : M) (ht : at2 varPR t x = Z) :
    ∀ n : M, n<ₚ x → at1 termHeightPR n≠Z →
      at2 varPR (at2 termSubPR n (pairN z t)) x=Z := by
  refine strongQF (fun n : M=>n<ₚ x → at1 termHeightPR n≠Z →
    at2 varPR (at2 termSubPR n (pairN z t)) x=Z) (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  have hax : a<ₚ x := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
  by_cases h0 : k=Z
  · rw [←hp,h0,subVar]
    by_cases e : z=a
    · rw [ite_eq_left e,ht]
    · rw [ite_eq_right e,varVar,ite_eq_right (ltNe hax).symm]
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero,varZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,subSucc,varSucc,ih a ha hax ((uPos _).mp hv)]
  by_cases h3 : k=lit 3
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have hbx : b<ₚ x := ltOfLELT (by rw [←hp,←hd];exact leftNestedLE _ _ _) hn
    have hcx : c<ₚ x := ltOfLELT (by rw [←hp,←hd];exact rightNestedLE _ _ _) hn
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),varBinary 3 _ _ _ (Or.inl rfl),
      ih b hb hbx hvb,ih c hc hcx hvc,condZ]
  by_cases h4 : k=lit 4
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have hbx : b<ₚ x := ltOfLELT (by rw [←hp,←hd];exact leftNestedLE _ _ _) hn
    have hcx : c<ₚ x := ltOfLELT (by rw [←hp,←hd];exact rightNestedLE _ _ _) hn
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),varBinary 4 _ _ _ (Or.inr rfl),
      ih b hb hbx hvb,ih c hc hcx hvc,condZ]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem termFreeAbove (x n : M) (hn : n<ₚ x) (hv : at1 termHeightPR n≠Z) :
    at2 varPR n x=Z := by
  have h := termFreeAfterSub x (pairN (lit 1) Z) x (varZero _) n hn hv
  rwa [termFresh _ _ _ hn hv] at h

theorem formFreeAbove (x : M) :
    ∀ n : M, n<ₚ x → at1 formHeightPR n≠Z → at2 freePR n x=Z := by
  refine strongQF (fun n : M=>n<ₚ x → at1 formHeightPR n≠Z → at2 freePR n x=Z)
    (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  have hbx : b<ₚ x := ltOfLELT (by rw [←hp,←hd];exact leftNestedLE _ _ _) hn
  have hcx : c<ₚ x := ltOfLELT (by rw [←hp,←hd];exact rightNestedLE _ _ _) hn
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hv
    change at2 freePR (pairN (lit 0) (pairN b c)) x=Z
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [freeAtom 0 _ _ _ (Or.inl rfl),termFreeAbove x b hbx hvb,termFreeAbove x c hcx hvc,condZ]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h1,←hd,freeAtom 1 _ _ _ (Or.inr rfl),termFreeAbove x b hbx hvb,termFreeAbove x c hcx hvc,condZ]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,freeImp,ih b hb hbx hvb,ih c hc hcx hvc,condZ]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    have hax : a<ₚ x := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,freeNeg,ih a ha hax ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,freeAll,ite_eq_right (ltNe hbx).symm,ih c hc hcx ((uPos _).mp hv)]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

theorem formFreeAfterSub (z t x : M) (ht : at2 varPR t x = Z) :
    ∀ n : M, n<ₚ x → at1 formHeightPR n≠Z →
      at2 freePR (at2 formSubPR n (pairN z t)) x=Z := by
  refine strongQF (fun n : M=>n<ₚ x → at1 formHeightPR n≠Z →
    at2 freePR (at2 formSubPR n (pairN z t)) x=Z)
    (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  have hbx : b<ₚ x := ltOfLELT (by rw [←hp,←hd];exact leftNestedLE _ _ _) hn
  have hcx : c<ₚ x := ltOfLELT (by rw [←hp,←hd];exact rightNestedLE _ _ _) hn
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hv
    change at2 freePR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN z t)) x=Z
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [subAtom 0 _ _ _ (Or.inl rfl),freeAtom 0 _ _ _ (Or.inl rfl),
      termFreeAfterSub z t x ht b hbx hvb,termFreeAfterSub z t x ht c hcx hvc,condZ]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),freeAtom 1 _ _ _ (Or.inr rfl),
      termFreeAfterSub z t x ht b hbx hvb,termFreeAfterSub z t x ht c hcx hvc,condZ]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,freeImp,ih b hb hbx hvb,ih c hc hcx hvc,condZ]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    have hax : a<ₚ x := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,freeNeg,ih a ha hax ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd] at hv hn ⊢
    rw [subAll]
    by_cases e : z=b
    · rw [ite_eq_left e]
      exact formFreeAbove x _ hn hv
    · have hvc : at1 formHeightPR c≠Z := by rw [formAll] at hv; exact (uPos _).mp hv
      rw [ite_eq_right e,freeAll,ite_eq_right (ltNe hbx).symm,ih c hc hcx hvc]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

theorem safeAfterSub (bound z t x u : M)
    (hu : ∀ y : M, y<ₚ bound → at2 varPR u y=Z) :
    ∀ n : M, n<ₚ bound → at1 formHeightPR n≠Z →
      at2 safePR (at2 formSubPR n (pairN z t)) (pairN x u)=O := by
  refine strongQF (fun n : M=>n<ₚ bound → at1 formHeightPR n≠Z →
    at2 safePR (at2 formSubPR n (pairN z t)) (pairN x u)=O)
    (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  have hbx : b<ₚ bound := ltOfLELT (by rw [←hp,←hd];exact leftNestedLE _ _ _) hn
  have hcx : c<ₚ bound := ltOfLELT (by rw [←hp,←hd];exact rightNestedLE _ _ _) hn
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at2 safePR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN z t)) (pairN x u)=O
    rw [subAtom 0 _ _ _ (Or.inl rfl),safeAtom 0 _ _ _ (Or.inl rfl)]
    rfl
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),safeAtom 1 _ _ _ (Or.inr rfl)]
    rfl
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,safeImp,ih b hb hbx hvb,condNZ (show O≠(Z:M) from Equations.nz _),ih c hc hcx hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    have hax : a<ₚ bound := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,safeNeg,ih a ha hax ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd] at hv hn ⊢
    rw [subAll]
    by_cases e : z=b
    · rw [ite_eq_left e]
      exact safeBounded bound x u hu _ hn hv
    · rw [ite_eq_right e,safeAll]
      by_cases ex : x=b
      · rw [ite_eq_left ex];rfl
      · have hvc : at1 formHeightPR c≠Z := by rw [formAll] at hv; exact (uPos _).mp hv
        rw [ite_eq_right ex,hu b hbx,condZ,condS,ih c hc hcx hvc]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termFreeAfterSub
#print axioms formFreeAbove
#print axioms formFreeAfterSub
#print axioms safeAfterSub
end PALogic.Spec.PA.NumericSyntax.Model
