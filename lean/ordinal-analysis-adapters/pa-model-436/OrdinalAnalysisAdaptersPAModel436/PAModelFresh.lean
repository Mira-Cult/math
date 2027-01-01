import OrdinalAnalysisAdaptersPAModel436.StrongQFModel
import OrdinalAnalysisAdaptersPAModel436.PASafeNumeralsModel

/-! Raw model syntax whose numeric code is smaller than a variable
index cannot contain that variable. This follows from the original
pair tree and checked syntax height. It supplies a numeric fresh
namespace for predicate instantiation. -/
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

theorem uPos (a : M) : uHM a≠Z ↔ a≠Z := by unfold uHM;split <;> simp_all [Equations.nz]
theorem bPos (a b : M) : bHM a b≠Z ↔ a≠Z ∧ b≠Z := by
  by_cases ha : a=Z <;> by_cases hb : b=Z <;> simp [bHM,ha,hb,Equations.nz]

theorem ltOfLELT {a b c : M} (h : a≤ₚ b) (e : b<ₚ c) : a<ₚ c := leTrans (leSucc h) e

theorem childLE (a b : M) : b≤ₚ pairN a b := sndSmall _ _

theorem leftNestedLE (k a b : M) : a≤ₚ pairN k (pairN a b) :=
  leTrans (fstSmall _ _) (sndSmall _ _)
theorem rightNestedLE (k a b : M) : b≤ₚ pairN k (pairN a b) :=
  leTrans (sndSmall _ _) (sndSmall _ _)

theorem termFresh (x t : M) :
    ∀ n : M, n<ₚ x → at1 termHeightPR n≠Z →
      at2 termSubPR n (pairN x t)=n := by
  refine strongQF (fun n : M=>n<ₚ x → at1 termHeightPR n≠Z → at2 termSubPR n (pairN x t)=n) (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,subVar]
    rw [←hp,h0] at hn
    exact ite_eq_right (ltNe (ltOfLELT (sndSmall Z a) hn)).symm
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    have hax : a<ₚ x := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
    rw [←hp,h2,subSucc,ih a ha hax ((uPos _).mp hv)]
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
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),ih b hb hbx hvb,ih c hc hcx hvc]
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
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),ih b hb hbx hvb,ih c hc hcx hvc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formFresh (x t : M) :
    ∀ n : M, n<ₚ x → at1 formHeightPR n≠Z →
      at2 formSubPR n (pairN x t)=n := by
  refine strongQF (fun n : M=>n<ₚ x → at1 formHeightPR n≠Z → at2 formSubPR n (pairN x t)=n) (by unfold LTh LEq; pra_matrix) ?_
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
    change at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN x t)=_
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [subAtom 0 _ _ _ (Or.inl rfl),termFresh x t b hbx hvb,termFresh x t c hcx hvc]
    rfl
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),termFresh x t b hbx hvb,termFresh x t c hcx hvc]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,ih b hb hbx hvb,ih c hc hcx hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    have hax : a<ₚ x := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,ih a ha hax ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,subAll,ite_eq_right (ltNe hbx).symm,ih c hc hcx ((uPos _).mp hv)]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

theorem safeBounded (bound x t : M)
    (ht : ∀ y : M, y<ₚ bound → at2 varPR t y=Z) :
    ∀ n : M, n<ₚ bound → at1 formHeightPR n≠Z → at2 safePR n (pairN x t)=O := by
  refine strongQF (fun n : M=>n<ₚ bound → at1 formHeightPR n≠Z → at2 safePR n (pairN x t)=O) (by unfold LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  have hbx : b<ₚ bound := ltOfLELT (by rw [←hp,←hd]; exact leftNestedLE _ _ _) hn
  have hcx : c<ₚ bound := ltOfLELT (by rw [←hp,←hd]; exact rightNestedLE _ _ _) hn
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    exact safeAtom 0 _ _ _ (Or.inl rfl)
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd]
    exact safeAtom 1 _ _ _ (Or.inr rfl)
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,safeImp,ih b hb hbx hvb,condNZ (show O≠(Z:M) from Equations.nz _),ih c hc hcx hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    have hax : a<ₚ bound := ltOfLELT (by rw [←hp];exact sndSmall _ _) hn
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,safeNeg,ih a ha hax ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,safeAll]
    by_cases e : x=b
    · rw [ite_eq_left e];rfl
    · rw [ite_eq_right e,ht b hbx,condZ,condS,ih c hc hcx ((uPos _).mp hv)]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termFresh
#print axioms formFresh
#print axioms safeBounded
end PALogic.Spec.PA.NumericSyntax.Model
