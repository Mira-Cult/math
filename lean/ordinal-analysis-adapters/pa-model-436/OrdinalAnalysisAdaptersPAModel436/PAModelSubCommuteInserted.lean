import OrdinalAnalysisAdaptersPAModel436.PAModelSubCommuteAbsent
import OrdinalAnalysisAdaptersPAModel436.PAModelSafeInvariant

/-! Exact substitution interchange allowing variables of the old insertion
term to be changed by the new substitution. Original capture guard retained. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR

theorem termSubCommuteInserted (x t y u:M)(hxy:x≠y)
    (hu:at1 termHeightPR u≠Z)(hf:at2 varPR u x=Z): ∀ n:M,at1 termHeightPR n≠Z→
    at2 termSubPR (at2 termSubPR n (pairN x t)) (pairN y u)=
    at2 termSubPR (at2 termSubPR n (pairN y u)) (pairN x (at2 termSubPR t (pairN y u))) :=by
  refine strongQF (fun n:M=>at1 termHeightPR n≠Z→
    at2 termSubPR (at2 termSubPR n (pairN x t)) (pairN y u)=
    at2 termSubPR (at2 termSubPR n (pairN y u)) (pairN x (at2 termSubPR t (pairN y u)))) (by pra_matrix) ?_
  intro n ih hv
  let k:=F n;let a:=G n
  have hp:pairN k a=n:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,subVar,subVar]
    by_cases e:x=a
    · rw [ite_eq_left e,ite_eq_right (by intro f;exact hxy (e.trans f.symm)),subVar,ite_eq_left e]
    · rw [ite_eq_right e,subVar]
      by_cases f:y=a
      · rw [ite_eq_left f,termSubAbsent _ _ _ hu hf]
      · rw [ite_eq_right f,subVar,ite_eq_right e]
  by_cases h1:k=lit 1
  · rw [←hp,h1] at hv ⊢
    by_cases ha:a=Z
    · rw [ha,subZero,subZero,subZero]
    · exact False.elim (hv (termZeroOther a ha))
  by_cases h2:k=lit 2
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h2,termSucc] at hv
    rw [←hp,h2,subSucc,subSucc,subSucc,subSucc,ih a ha ((uPos _).mp hv)]
  by_cases h3:k=lit 3
  · let d:=F a;let c:=G a
    have hd:pairN d c=a:=decodePair _
    have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,termBinary _ _ 3 (.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h3,←hd,subBinary 3 _ _ _ (.inl rfl),subBinary 3 _ _ _ (.inl rfl),subBinary 3 _ _ _ (.inl rfl),subBinary 3 _ _ _ (.inl rfl),ih d hb hvb,ih c hc hvc]
  by_cases h4:k=lit 4
  · let d:=F a;let c:=G a
    have hd:pairN d c=a:=decodePair _
    have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h4,←hd,termBinary _ _ 4 (.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h4,←hd,subBinary 4 _ _ _ (.inr rfl),subBinary 4 _ _ _ (.inr rfl),subBinary 4 _ _ _ (.inr rfl),subBinary 4 _ _ _ (.inr rfl),ih d hb hvb,ih c hc hvc]
  exact False.elim (hv (hp ▸ termOther k a h0 h1 h2 h3 h4))

theorem formSubCommuteInserted (x t y u:M)(hxy:x≠y)
    (ht:at1 termHeightPR t≠Z)(hu:at1 termHeightPR u≠Z)(hf:at2 varPR u x=Z): ∀ n:M,at1 formHeightPR n≠Z→
    at2 safePR n (pairN x t)≠Z→
    at2 formSubPR (at2 formSubPR n (pairN x t)) (pairN y u)=
    at2 formSubPR (at2 formSubPR n (pairN y u)) (pairN x (at2 termSubPR t (pairN y u))) :=by
  refine strongQF (fun n:M=>at1 formHeightPR n≠Z→at2 safePR n (pairN x t)≠Z→
    at2 formSubPR (at2 formSubPR n (pairN x t)) (pairN y u)=
    at2 formSubPR (at2 formSubPR n (pairN y u)) (pairN x (at2 termSubPR t (pairN y u)))) (by pra_matrix) ?_
  intro n ih hv hs
  let k:=F n;let a:=G n;let d:=F a;let c:=G a
  have hp:pairN k a=n:=decodePair _
  have hd:pairN d c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    change at1 formHeightPR (pairN (lit 0) (pairN d c))≠Z at hv
    change at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN d c)) (pairN x t)) (pairN y u)=at2 formSubPR (at2 formSubPR (pairN (lit 0) (pairN d c)) (pairN y u)) (pairN x (at2 termSubPR t (pairN y u)))
    rw [formAtom _ _ 0 (.inl rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [subAtom 0 _ _ _ (.inl rfl),subAtom 0 _ _ _ (.inl rfl),subAtom 0 _ _ _ (.inl rfl),subAtom 0 _ _ _ (.inl rfl),termSubCommuteInserted x t y u hxy hu hf d hvb,termSubCommuteInserted x t y u hxy hu hf c hvc]
  by_cases h1:k=lit 1
  · rw [←hp,h1,←hd,formAtom _ _ 1 (.inr rfl)] at hv
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    rw [←hp,h1,←hd,subAtom 1 _ _ _ (.inr rfl),subAtom 1 _ _ _ (.inr rfl),subAtom 1 _ _ _ (.inr rfl),subAtom 1 _ _ _ (.inr rfl),termSubCommuteInserted x t y u hxy hu hf d hvb,termSubCommuteInserted x t y u hxy hu hf c hvc]
  by_cases h3:k=lit 3
  · have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    rw [←hp,h3,←hd,safeImp] at hs
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    obtain ⟨hsb,hsc⟩:=andNZ _ _ hs
    rw [←hp,h3,←hd,subImp,subImp,subImp,subImp,ih d hb hvb hsb,ih c hc hvc hsc]
  by_cases h4:k=lit 4
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,safeNeg] at hs
    rw [←hp,h4,subNeg,subNeg,subNeg,subNeg,ih a ha ((uPos _).mp hv) hs]
  by_cases h5:k=lit 5
  · have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,subAll,subAll]
    by_cases e:x=d
    · have hy:y≠d:=fun f=>hxy (e.trans f.symm)
      rw [ite_eq_left e,ite_eq_right hy,subAll,ite_eq_right hy,subAll,ite_eq_left e]
    · rw [ite_eq_right e,subAll]
      rw [←hp,h5,←hd,safeAll,ite_eq_right e] at hs
      by_cases f:y=d
      · rw [ite_eq_left f,ite_eq_left f,subAll,ite_eq_right e]
        have hz:at2 varPR t y=Z:=by
          rcases casesZS (at2 varPR t d) with z|⟨j,z⟩
          · rw [f,z]
          · rw [z,condS,condZ] at hs;exact False.elim (hs rfl)
        rw [termSubAbsent _ _ _ ht hz]
      · rw [ite_eq_right f,ite_eq_right f,subAll,ite_eq_right e]
        have hsc:at2 safePR c (pairN x t)≠Z:=by
          rcases casesZS (at2 varPR t d) with z|⟨j,z⟩
          · rw [z,condZ,condS] at hs;exact hs
          · rw [z,condS,condZ] at hs;exact False.elim (hs rfl)
        rw [ih c hc ((uPos _).mp hv) hsc]
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms termSubCommuteInserted
#print axioms formSubCommuteInserted
end PALogic.Spec.PA.NumericSyntax.Model
