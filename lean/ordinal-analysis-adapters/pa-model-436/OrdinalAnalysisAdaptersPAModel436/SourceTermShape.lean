import OrdinalAnalysisAdaptersPAModel436.PASyntaxConstructorModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
/-- Exhaustive shape theorem for the *actual raw term syntax* at arbitrary
(nonstandard as well as standard) model codes. Recursive child codes are
strictly smaller, and every variable index is at most its parent code. -/
theorem sourceTermShape (t:M)(h:at1 termHeightPR t≠Z):
    (∃ x,t=pairN Z x ∧ x≤ₚ t) ∨
    t=pairN (lit 1) Z ∨
    (∃ a,t=pairN (lit 2) a ∧ a<ₚ t ∧ at1 termHeightPR a≠Z) ∨
    (∃ mul:Bool,∃ a b,t=pairN (lit (if mul then 4 else 3)) (pairN a b) ∧
       a<ₚ t ∧ b<ₚ t ∧ at1 termHeightPR a≠Z ∧ at1 termHeightPR b≠Z) := by
  let k:=F t
  let z:=G t
  have e:t=pairN k z:=(decodePair t).symm
  by_cases h0:k=Z
  · exact .inl ⟨z,by rw [e,h0],e ▸ sndSmall k z⟩
  by_cases h1:k=lit 1
  · by_cases hz:z=Z
    · exact .inr (.inl (by rw [e,h1,hz]))
    · have hh:=termZeroOther z hz
      rw [e,h1,hh] at h
      contradiction
  by_cases h2:k=lit 2
  · have hchild:at1 termHeightPR z≠Z:=by
      intro hz
      rw [e,h2,termSucc,uHM,ite_eq_left hz] at h
      contradiction
    exact .inr (.inr (.inl ⟨z,by rw [e,h2],e ▸ rightStrict k z h0,hchild⟩))
  by_cases hm:k=lit 3 ∨ k=lit 4
  · let a:=F z
    let b:=G z
    have ez:z=pairN a b:=(decodePair z).symm
    obtain ⟨mul,hk⟩:∃ mul:Bool,k=lit (if mul then 4 else 3):=by
      rcases hm with h3|h4
      · exact ⟨false,h3⟩
      · exact ⟨true,h4⟩
    have hh:at1 termHeightPR t=bHM (at1 termHeightPR a) (at1 termHeightPR b):=by
      rw [e,hk,ez,termBinary]
      cases mul <;> simp
    have ha:at1 termHeightPR a≠Z:=by intro ha;rw [hh,bHM,ite_eq_left ha] at h;contradiction
    have hb:at1 termHeightPR b≠Z:=by intro hb;rw [hh,bHM,ite_eq_right ha,ite_eq_left hb] at h;contradiction
    have hz:z<ₚ t:=e ▸ rightStrict k z h0
    have ea:a≤ₚ z:=ez ▸ fstSmall a b
    have eb:b≤ₚ z:=ez ▸ sndSmall a b
    exact .inr (.inr (.inr ⟨mul,a,b,by rw [e,hk,ez],leTrans (leSucc ea) hz,leTrans (leSucc eb) hz,ha,hb⟩))
  have hh:=termOther k z h0 h1 h2 (fun h=>hm (.inl h)) (fun h=>hm (.inr h))
  rw [e,hh] at h
  contradiction
#print axioms sourceTermShape
end PALogic.Spec.PA.NumericSyntax.Model
