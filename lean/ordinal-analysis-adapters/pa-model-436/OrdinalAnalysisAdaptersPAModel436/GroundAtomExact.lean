import OrdinalAnalysisAdaptersPAModel436.GroundSubstitutionExact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR termHeightPR termSubPR

theorem groundRangeAtom (tag:Nat)(tg:tag=0∨tag=1)(t u e:M):∀ k:M,
    groundRange k (pairN (lit tag) (pairN t u)) e=pairN (lit tag) (pairN (termGroundRange k t e) (termGroundRange k u e)):=by
  apply Aperture.PRA.Model.induction (fun k:M=>groundRange k (pairN (lit tag) (pairN t u)) e=pairN (lit tag) (pairN (termGroundRange k t e) (termGroundRange k u e))) (by pra_matrix)
  · rw [groundRangeZero,termGroundZero,termGroundZero]
  · intro k ih;rw [groundRangeSucc,ih,termGroundSucc,termGroundSucc]
    exact subAtom tag _ _ _ tg

theorem groundAtom (tag:Nat)(tg:tag=0∨tag=1)(t u e:M)(ht:at1 termHeightPR t≠Z)(hu:at1 termHeightPR u≠Z):
    ground (pairN (lit tag) (pairN t u)) e=pairN (lit tag) (pairN (groundTerm t e) (groundTerm u e)):=by
  unfold ground
  rw [groundRangeAtom tag tg]
  have hl:t<ₚS (pairN (lit tag) (pairN t u)):=leSucc (leTrans (fstSmall _ _) (sndSmall _ _))
  have hr:u<ₚS (pairN (lit tag) (pairN t u)):=leSucc (leTrans (sndSmall _ _) (sndSmall _ _))
  rw [termGroundAt _ _ _ ht hl,termGroundAt _ _ _ hu hr]

theorem groundEq (t u e:M)(ht:at1 termHeightPR t≠Z)(hu:at1 termHeightPR u≠Z):ground (eqN t u) e=eqN (groundTerm t e) (groundTerm u e):=groundAtom 0 (.inl rfl) t u e ht hu

theorem groundLt (t u e:M)(ht:at1 termHeightPR t≠Z)(hu:at1 termHeightPR u≠Z):ground (ltN t u) e=ltN (groundTerm t e) (groundTerm u e):=groundAtom 1 (.inr rfl) t u e ht hu

#print axioms groundEq
#print axioms groundLt
end PALogic.Spec.PA.NumericSyntax.Model
