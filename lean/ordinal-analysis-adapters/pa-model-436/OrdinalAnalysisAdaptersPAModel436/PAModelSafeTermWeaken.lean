import OrdinalAnalysisAdaptersPAModel436.PAModelSafeInvariant
import OrdinalAnalysisAdaptersPAModel436.PAModelSubAbsent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR safePR varPR
/-- Replacing the inserted term by one with no new free variables preserves
the conservative original capture-safety test. -/
theorem safeTermWeaken (x t u:M)(h:∀ b:M,at2 varPR t b=Z→at2 varPR u b=Z):
    ∀ n:M,at1 formHeightPR n≠Z→at2 safePR n (pairN x t)≠Z→at2 safePR n (pairN x u)≠Z:=by
  refine strongQF (fun n:M=>at1 formHeightPR n≠Z→at2 safePR n (pairN x t)≠Z→at2 safePR n (pairN x u)≠Z) (by pra_matrix) ?_
  intro n ih hv hs
  let k:=F n;let a:=G n;let d:=F a;let c:=G a
  have hp:pairN k a=n:=decodePair _
  have hd:pairN d c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←hp,h0,←hd]
    change at2 safePR (pairN (lit 0) (pairN d c)) (pairN x u)≠Z
    rw [safeAtom 0 _ _ _ (.inl rfl)];exact Equations.nz _
  by_cases h1:k=lit 1
  · rw [←hp,h1,←hd,safeAtom 1 _ _ _ (.inr rfl)];exact Equations.nz _
  by_cases h3:k=lit 3
  · have hb:d<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    rw [←hp,h3,←hd,safeImp] at hs ⊢
    obtain ⟨hvb,hvc⟩:=(bPos _ _).mp hv
    obtain ⟨hsb,hsc⟩:=andNZ _ _ hs
    rw [condNZ (ih d hb hvb hsb)];exact ih c hc hvc hsc
  by_cases h4:k=lit 4
  · have ha:a<ₚn:=by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    rw [←hp,h4,safeNeg] at hs ⊢
    exact ih a ha ((uPos _).mp hv) hs
  by_cases h5:k=lit 5
  · have hc:c<ₚn:=by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h5,←hd,formAll] at hv
    rw [←hp,h5,←hd,safeAll] at hs ⊢
    by_cases e:x=d
    · rw [ite_eq_left e];exact Equations.nz _
    · rw [ite_eq_right e] at hs ⊢
      have z:at2 varPR t d=Z:=by
        rcases casesZS (at2 varPR t d) with z|⟨j,z⟩
        · exact z
        · rw [z,condS,condZ] at hs;exact False.elim (hs rfl)
      rw [z,condZ,condS] at hs
      rw [h d z,condZ,condS]
      exact ih c hc ((uPos _).mp hv) hs
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))
#print axioms safeTermWeaken
end PALogic.Spec.PA.NumericSyntax.Model
