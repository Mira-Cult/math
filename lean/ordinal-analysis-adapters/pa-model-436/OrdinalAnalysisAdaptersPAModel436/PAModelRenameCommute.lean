import OrdinalAnalysisAdaptersPAModel436.PAModelSubAbsent

/-! Commutation of a variable renaming with arbitrary low-variable
term substitution when the inserted term lacks the renamed binder. -/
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

theorem termRenameCommute (x t b y : M) (hxb : x≠b) (hxy : x≠y)
    (ht : at1 termHeightPR t≠Z) (hf : at2 varPR t b=Z) :
    ∀ n : M, at1 termHeightPR n≠Z →
      at2 termSubPR (at2 termSubPR n (pairN x t)) (pairN b (pairN Z y)) =
      at2 termSubPR (at2 termSubPR n (pairN b (pairN Z y))) (pairN x t) := by
  refine strongQF (fun n : M=>at1 termHeightPR n≠Z →
    at2 termSubPR (at2 termSubPR n (pairN x t)) (pairN b (pairN Z y)) =
    at2 termSubPR (at2 termSubPR n (pairN b (pairN Z y))) (pairN x t)) (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  have hp : pairN k a=n := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,subVar,subVar]
    by_cases e : x=a
    · rw [ite_eq_left e,ite_eq_right (by intro f;exact hxb (e.trans f.symm)),subVar,ite_eq_left e,
        termSubAbsent b (pairN Z y) t ht hf]
    · rw [ite_eq_right e,subVar]
      by_cases f : b=a
      · rw [ite_eq_left f,subVar,ite_eq_right hxy]
      · rw [ite_eq_right f,subVar,ite_eq_right e]
  by_cases h1 : k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha : a=Z
    · rw [ha,subZero,subZero,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2 : k=lit 2
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,subSucc,subSucc,subSucc,subSucc,ih a ha ((uPos _).mp hv)]
  by_cases h3 : k=lit 3
  · let d := F a
    let c := G a
    have hd : pairN d c=a := decodePair _
    have hb : d<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),subBinary 3 _ _ _ (Or.inl rfl),
      subBinary 3 _ _ _ (Or.inl rfl),subBinary 3 _ _ _ (Or.inl rfl),ih d hb hvb,ih c hc hvc]
  by_cases h4 : k=lit 4
  · let d := F a
    let c := G a
    have hd : pairN d c=a := decodePair _
    have hb : d<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),subBinary 4 _ _ _ (Or.inr rfl),
      subBinary 4 _ _ _ (Or.inr rfl),subBinary 4 _ _ _ (Or.inr rfl),ih d hb hvb,ih c hc hvc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formRenameCommute (x t b y : M) (hxb : x≠b) (hxy : x≠y)
    (ht : at1 termHeightPR t≠Z) (hf : at2 varPR t b=Z) :
    ∀ n : M, at1 formHeightPR n≠Z →
      at2 formSubPR (at2 formSubPR n (pairN x t)) (pairN b (pairN Z y)) =
      at2 formSubPR (at2 formSubPR n (pairN b (pairN Z y))) (pairN x t) := by
  refine strongQF (fun n : M=>at1 formHeightPR n≠Z →
    at2 formSubPR (at2 formSubPR n (pairN x t)) (pairN b (pairN Z y)) =
    at2 formSubPR (at2 formSubPR n (pairN b (pairN Z y))) (pairN x t)) (by pra_matrix) ?_
  intro n ih hv
  let k := F n
  let a := G n
  let d := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN d c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN d c))≠Z at hv
    change at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN d c)) (pairN x t)) (pairN b (pairN Z y)) =
      at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN d c)) (pairN b (pairN Z y))) (pairN x t)
    rw [formAtom _ _ 0 (Or.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),subAtom 0 _ _ _ (Or.inl rfl),
      subAtom 0 _ _ _ (Or.inl rfl),termRenameCommute x t b y hxb hxy ht hf d hvb,
      termRenameCommute x t b y hxb hxy ht hf c hvc]
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl),
      subAtom 1 _ _ _ (Or.inr rfl),subAtom 1 _ _ _ (Or.inr rfl),
      termRenameCommute x t b y hxb hxy ht hf d hvb,termRenameCommute x t b y hxb hxy ht hf c hvc]
  by_cases h3 : k=lit 3
  · have hb : d<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd,subImp,subImp,subImp,subImp,ih d hb hvb,ih c hc hvc]
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,subNeg,subNeg,subNeg,subNeg,ih a ha ((uPos _).mp hv)]
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,subAll,subAll]
    by_cases e : x=d
    · rw [ite_eq_left e,subAll]
      by_cases f : b=d
      · rw [ite_eq_left f,subAll,ite_eq_left e]
      · rw [ite_eq_right f,subAll,ite_eq_left e]
    · rw [ite_eq_right e,subAll]
      by_cases f : b=d
      · rw [ite_eq_left f,ite_eq_left f,subAll,ite_eq_right e]
      · rw [ite_eq_right f,ite_eq_right f,subAll,ite_eq_right e,ih c hc ((uPos _).mp hv)]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termRenameCommute
#print axioms formRenameCommute
end PALogic.Spec.PA.NumericSyntax.Model
