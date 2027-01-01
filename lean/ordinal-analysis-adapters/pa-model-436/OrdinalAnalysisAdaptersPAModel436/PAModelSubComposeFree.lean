import OrdinalAnalysisAdaptersPAModel436.PAModelRenameChain

/-! Exact substitution composition at an arbitrary model variable which
is either the replaced slot itself or absent from the original free
variables, with the original checker ensuring no interfering binder. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR

theorem termComposeFree (z t x u : M) :
    ∀ n : M, at1 termHeightPR n≠Z → (x=z ∨ at2 varPR n x=Z) →
      at2 termSubPR (at2 termSubPR n (pairN z t)) (pairN x u) =
      at2 termSubPR n (pairN z (at2 termSubPR t (pairN x u))) := by
  refine strongQF (fun n : M=>at1 termHeightPR n≠Z → (x=z ∨ at2 varPR n x=Z) →
    at2 termSubPR (at2 termSubPR n (pairN z t)) (pairN x u)=
    at2 termSubPR n (pairN z (at2 termSubPR t (pairN x u)))) (by pra_matrix) ?_
  intro n ih hv hf
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,subVar,subVar]
    by_cases e : z=a
    · rw [ite_eq_left e,ite_eq_left e]
    · have hxa : x≠a := by
        rcases hf with f|h
        · exact fun g=>e (f.symm.trans g)
        · rw [←hp,h0,varVar] at h
          intro g;rw [ite_eq_left g] at h; exact Equations.nz _ h
      rw [ite_eq_right e,ite_eq_right e,subVar,ite_eq_right hxa]
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero,subZero,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    have fa : x=z ∨ at2 varPR a x=Z := by
      rcases hf with e|e
      · exact Or.inl e
      · rw [←hp,h2,varSucc] at e;exact Or.inr e
    rw [←hp,h2,subSucc,subSucc,subSucc,ih a ha ((uPos _).mp hv) fa]
  by_cases h3 : k=lit 3
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    have fs : (x=z ∨ at2 varPR b x=Z) ∧ (x=z ∨ at2 varPR c x=Z) := by
      rcases hf with e|e
      · exact ⟨Or.inl e,Or.inl e⟩
      · rw [←hp,h3,←hd,varBinary 3 _ _ _ (Or.inl rfl)] at e
        exact ⟨Or.inr (orZero _ _ e).1,Or.inr (orZero _ _ e).2⟩
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),subBinary 3 _ _ _ (Or.inl rfl),
      subBinary 3 _ _ _ (Or.inl rfl),ih b hb hvb fs.1,ih c hc hvc fs.2]
  by_cases h4 : k=lit 4
  · let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    have fs : (x=z ∨ at2 varPR b x=Z) ∧ (x=z ∨ at2 varPR c x=Z) := by
      rcases hf with e|e
      · exact ⟨Or.inl e,Or.inl e⟩
      · rw [←hp,h4,←hd,varBinary 4 _ _ _ (Or.inr rfl)] at e
        exact ⟨Or.inr (orZero _ _ e).1,Or.inr (orZero _ _ e).2⟩
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),subBinary 4 _ _ _ (Or.inr rfl),
      subBinary 4 _ _ _ (Or.inr rfl),ih b hb hvb fs.1,ih c hc hvc fs.2]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formComposeFree (z t x u : M) :
    ∀ n : M, at1 formHeightPR n≠Z → (x=z ∨ at2 freePR n x=Z) →
      at2 safePR n (pairN z (pairN Z x))≠Z →
      at2 formSubPR (at2 formSubPR n (pairN z t)) (pairN x u) =
      at2 formSubPR n (pairN z (at2 termSubPR t (pairN x u))) := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z → (x=z ∨ at2 freePR n x=Z) →
    at2 safePR n (pairN z (pairN Z x))≠Z →
    at2 formSubPR (at2 formSubPR n (pairN z t)) (pairN x u)=
    at2 formSubPR n (pairN z (at2 termSubPR t (pairN x u)))) (by pra_matrix) ?_
  intro n ih hv hf hs
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hv
    change at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN z t)) (pairN x u)=
      at2 formSubPR (pairN (lit 0) (pairN b c)) (pairN z (at2 termSubPR t (pairN x u)))
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    have fs : (x=z ∨ at2 varPR b x=Z) ∧ (x=z ∨ at2 varPR c x=Z) := by
      rcases hf with e|e
      · exact ⟨Or.inl e,Or.inl e⟩
      · rw [←hp,h0,←hd] at e
        change at2 freePR (pairN (lit 0) (pairN b c)) x=Z at e
        rw [freeAtom 0 _ _ _ (Or.inl rfl)] at e
        exact ⟨Or.inr (orZero _ _ e).1,Or.inr (orZero _ _ e).2⟩
    rw [subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),
      termComposeFree z t x u b hvb fs.1,termComposeFree z t x u c hvc fs.2]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    have fs : (x=z ∨ at2 varPR b x=Z) ∧ (x=z ∨ at2 varPR c x=Z) := by
      rcases hf with e|e
      · exact ⟨Or.inl e,Or.inl e⟩
      · rw [←hp,h1,←hd,freeAtom 1 _ _ _ (Or.inr rfl)] at e
        exact ⟨Or.inr (orZero _ _ e).1,Or.inr (orZero _ _ e).2⟩
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl),
      termComposeFree z t x u b hvb fs.1,termComposeFree z t x u c hvc fs.2]
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    rw [←hp,h3,←hd,safeImp] at hs
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    obtain ⟨hsb,hsc⟩ := andNZ _ _ hs
    have fs : (x=z ∨ at2 freePR b x=Z) ∧ (x=z ∨ at2 freePR c x=Z) := by
      rcases hf with e|e
      · exact ⟨Or.inl e,Or.inl e⟩
      · rw [←hp,h3,←hd,freeImp] at e
        exact ⟨Or.inr (orZero _ _ e).1,Or.inr (orZero _ _ e).2⟩
    rw [←hp,h3,←hd,subImp,subImp,subImp,ih b hb hvb fs.1 hsb,ih c hc hvc fs.2 hsc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,safeNeg] at hs
    have fs : x=z ∨ at2 freePR a x=Z := by
      rcases hf with e|e
      · exact Or.inl e
      · rw [←hp,h4,freeNeg] at e;exact Or.inr e
    rw [←hp,h4,subNeg,subNeg,subNeg,ih a ha ((uPos _).mp hv) fs hs]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd] at hv ⊢
    rw [subAll,subAll]
    by_cases e : z=b
    · rw [ite_eq_left e,ite_eq_left e]
      rcases hf with f|f
      · rw [subAll,ite_eq_left (f.trans e)]
      · rw [←hp,h5,←hd] at f
        exact formSubAbsent x u _ hv f
    · rw [ite_eq_right e,ite_eq_right e,subAll]
      rw [←hp,h5,←hd,safeAll,ite_eq_right e,varVar] at hs
      have hxb : x≠b := by intro f; rw [ite_eq_left f.symm,condS,condZ] at hs;exact hs rfl
      rw [ite_eq_right hxb.symm,condZ,condS] at hs
      have fs : x=z ∨ at2 freePR c x=Z := by
        rcases hf with f|f
        · exact Or.inl f
        · rw [←hp,h5,←hd,freeAll,ite_eq_right hxb] at f;exact Or.inr f
      rw [ite_eq_right hxb,ih c hc (by rw [formAll] at hv;exact (uPos _).mp hv) fs hs]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termComposeFree
#print axioms formComposeFree
end PALogic.Spec.PA.NumericSyntax.Model
