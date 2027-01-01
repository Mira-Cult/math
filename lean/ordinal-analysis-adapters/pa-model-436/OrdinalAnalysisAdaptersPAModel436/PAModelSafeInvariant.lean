import OrdinalAnalysisAdaptersPAModel436.PAModelGuards

/-! The conservative PA capture guard depends on binders, not inserted term syntax. -/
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

theorem safeSubInvariant (z t x u : M) :
    ∀ n : M, at1 formHeightPR n≠Z →
      at2 safePR (at2 formSubPR n (pairN z t)) (pairN x u)=at2 safePR n (pairN x u) := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z →
    at2 safePR (at2 formSubPR n (pairN z t)) (pairN x u)=at2 safePR n (pairN x u))
    (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd]
    change at2 safePR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN z t)) (pairN x u)=at2 safePR (pairN (lit 0) (pairN b c)) (pairN x u)
    rw [subAtom 0 _ _ _ (Or.inl rfl),safeAtom 0 _ _ _ (Or.inl rfl),safeAtom 0 _ _ _ (Or.inl rfl)]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),safeAtom 1 _ _ _ (Or.inr rfl),safeAtom 1 _ _ _ (Or.inr rfl)]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,safeImp,ih b hb hvb,ih c hc hvc,safeImp]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,safeNeg,ih a ha ((uPos _).mp hv),safeNeg]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd] at hv ⊢
    rw [subAll]
    by_cases e : z=b
    · rw [ite_eq_left e]
    · have hvc : at1 formHeightPR c≠Z := by rw [formAll] at hv; exact (uPos _).mp hv
      rw [ite_eq_right e,safeAll,ih c hc hvc,safeAll]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms safeSubInvariant
end PALogic.Spec.PA.NumericSyntax.Model
