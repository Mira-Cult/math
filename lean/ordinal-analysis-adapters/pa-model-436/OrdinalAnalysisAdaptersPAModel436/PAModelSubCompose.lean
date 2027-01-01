import OrdinalAnalysisAdaptersPAModel436.PAModelFresh

/-! Substitution into a small raw predicate, followed by a substitution
at a fresh higher variable, commutes with composition in the inserted
term. All syntax codes may be nonstandard. -/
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

theorem termComposeAbove (z t x u : M) :
    ∀ n : M, n<ₚ x → at1 termHeightPR n≠Z →
      at2 termSubPR (at2 termSubPR n (pairN z t)) (pairN x u) =
      at2 termSubPR n (pairN z (at2 termSubPR t (pairN x u))) := by
  refine strongQF (fun n : M=>n<ₚ x → at1 termHeightPR n≠Z →
    at2 termSubPR (at2 termSubPR n (pairN z t)) (pairN x u) =
    at2 termSubPR n (pairN z (at2 termSubPR t (pairN x u)))) (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  have hax : a<ₚ x := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
  by_cases h0 : k=Z
  · rw [←hp,h0,subVar,subVar]
    by_cases e : z=a
    · rw [ite_eq_left e,ite_eq_left e]
    · rw [ite_eq_right e,ite_eq_right e,subVar,ite_eq_right (ltNe hax).symm]
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero,subZero,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,subSucc,subSucc,subSucc,ih a ha hax ((uPos _).mp hv)]
  by_cases h3 : k=lit 3
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have hbx : b<ₚ x := ltOfLELT (by rw [←hp,←hd]; exact leftNestedLE _ _ _) hn
    have hcx : c<ₚ x := ltOfLELT (by rw [←hp,←hd]; exact rightNestedLE _ _ _) hn
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),subBinary 3 _ _ _ (Or.inl rfl),
      subBinary 3 _ _ _ (Or.inl rfl),ih b hb hbx hvb,ih c hc hcx hvc]
  by_cases h4 : k=lit 4
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have hbx : b<ₚ x := ltOfLELT (by rw [←hp,←hd]; exact leftNestedLE _ _ _) hn
    have hcx : c<ₚ x := ltOfLELT (by rw [←hp,←hd]; exact rightNestedLE _ _ _) hn
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),subBinary 4 _ _ _ (Or.inr rfl),
      subBinary 4 _ _ _ (Or.inr rfl),ih b hb hbx hvb,ih c hc hcx hvc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formComposeAbove (z t x u : M) :
    ∀ n : M, n<ₚ x → at1 formHeightPR n≠Z →
      at2 formSubPR (at2 formSubPR n (pairN z t)) (pairN x u) =
      at2 formSubPR n (pairN z (at2 termSubPR t (pairN x u))) := by
  refine strongQF (fun n : M=>n<ₚ x → at1 formHeightPR n≠Z →
    at2 formSubPR (at2 formSubPR n (pairN z t)) (pairN x u) =
    at2 formSubPR n (pairN z (at2 termSubPR t (pairN x u)))) (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  have hbx : b<ₚ x := ltOfLELT (by rw [←hp,←hd]; exact leftNestedLE _ _ _) hn
  have hcx : c<ₚ x := ltOfLELT (by rw [←hp,←hd]; exact rightNestedLE _ _ _) hn
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hv
    change at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN z t)) (pairN x u)=
      at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN z (at2 termSubPR t (pairN x u)))
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),
      termComposeAbove z t x u b hbx hvb,termComposeAbove z t x u c hcx hvc]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl),
      subAtom 1 _ _ _ (Or.inr rfl),termComposeAbove z t x u b hbx hvb,termComposeAbove z t x u c hcx hvc]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,subImp,subImp,ih b hb hbx hvb,ih c hc hcx hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    have hax : a<ₚ x := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,subNeg,subNeg,ih a ha hax ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd] at hv hn ⊢
    rw [subAll]
    by_cases e : z=b
    · rw [ite_eq_left e,formFresh x u _ hn hv,subAll,ite_eq_left e]
    · have hvc : at1 formHeightPR c≠Z := by
        rw [formAll] at hv
        exact (uPos _).mp hv
      rw [ite_eq_right e,subAll,ite_eq_right (ltNe hbx).symm,subAll,ite_eq_right e,
        ih c hc hcx hvc]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termComposeAbove
#print axioms formComposeAbove
end PALogic.Spec.PA.NumericSyntax.Model
