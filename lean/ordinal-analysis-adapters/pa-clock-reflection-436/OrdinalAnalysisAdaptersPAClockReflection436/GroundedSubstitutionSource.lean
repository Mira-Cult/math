import OrdinalAnalysisAdaptersPAModel436.GroundAtomExact
import OrdinalAnalysisAdaptersPAClockReflection436.TermSubstitutionRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR termHeightPR termSubPR

theorem acceptedAllElimGroundedRead (d f e:M)(h:VProof d f)(tag:F (G d)=lit 7):
    ∃ x t p:M,G (G d)=word [x,t,p]∧VTerm t∧VForm p∧at2 safePR (G p) (pairN x (G t))≠Z∧
      ground (G f) e=impN (allN x (groundExcept (G p) e x)) (substN (groundExcept (G p) e x) x (groundTerm (G t) e)):=by
  obtain ⟨x,t,p,w,tv,pv,hs,eq⟩:=acceptedAllElimRead d f h tag
  have th:=((vTermIff _).mp tv).2
  have ph:=((vFormIff _).mp pv).2
  have ua:at1 formHeightPR (allN x (G p))≠Z:=by unfold allN;rw [formAll];exact (uPos _).mpr ph
  have sb:at1 formHeightPR (substN (G p) x (G t))≠Z:=formSubHeight _ _ th _ ph
  refine ⟨x,t,p,w,tv,pv,hs,?_⟩
  rw [eq]
  change ground (PALogic.Spec.PA.NumericSyntax.Model.rawImp (allN x (G p)) (substN (G p) x (G t))) e=_
  rw [groundImp _ _ _ ua sb]
  change impN (ground (PALogic.Spec.PA.NumericSyntax.Model.rawAll x (G p)) e) (ground (at2 formSubPR (G p) (pairN x (G t))) e)=_
  rw [groundAll _ _ _ ph,groundSubstitutionExact _ _ _ _ ph th hs]

theorem acceptedEqSubstGroundedRead (d f e:M)(h:VProof d f)(tag:F (G d)=lit 9):
    ∃ x t u p:M,G (G d)=word [x,t,u,p]∧VTerm t∧VTerm u∧VForm p∧
      at2 safePR (G p) (pairN x (G t))≠Z∧at2 safePR (G p) (pairN x (G u))≠Z∧
      ground (G f) e=impN (eqN (groundTerm (G t) e) (groundTerm (G u) e))
        (impN (substN (groundExcept (G p) e x) x (groundTerm (G t) e))
          (substN (groundExcept (G p) e x) x (groundTerm (G u) e))):=by
  obtain ⟨x,t,u,p,w,tv,uv,pv,hs,hu,eq⟩:=acceptedEqSubstRead d f h tag
  have th:=((vTermIff _).mp tv).2
  have uh:=((vTermIff _).mp uv).2
  have ph:=((vFormIff _).mp pv).2
  have eqh:at1 formHeightPR (eqN (G t) (G u))≠Z:=by unfold eqN;rw [formAtom _ _ 0 (.inl rfl)];exact (bPos _ _).mpr ⟨th,uh⟩
  have tsub:at1 formHeightPR (substN (G p) x (G t))≠Z:=formSubHeight _ _ th _ ph
  have usub:at1 formHeightPR (substN (G p) x (G u))≠Z:=formSubHeight _ _ uh _ ph
  have ih:at1 formHeightPR (impN (substN (G p) x (G t)) (substN (G p) x (G u)))≠Z:=by unfold impN;rw [formImp];exact (bPos _ _).mpr ⟨tsub,usub⟩
  refine ⟨x,t,u,p,w,tv,uv,pv,hs,hu,?_⟩
  rw [eq]
  change ground (PALogic.Spec.PA.NumericSyntax.Model.rawImp (eqN (G t) (G u)) (PALogic.Spec.PA.NumericSyntax.Model.rawImp (substN (G p) x (G t)) (substN (G p) x (G u)))) e=_
  rw [groundImp _ _ _ eqh ih,groundImp _ _ _ tsub usub,groundEq _ _ _ th uh]
  change impN (eqN (groundTerm (G t) e) (groundTerm (G u) e)) (impN (ground (at2 formSubPR (G p) (pairN x (G t))) e) (ground (at2 formSubPR (G p) (pairN x (G u))) e))=_
  rw [groundSubstitutionExact _ _ _ _ ph th hs,groundSubstitutionExact _ _ _ _ ph uh hu]

#print axioms acceptedAllElimGroundedRead
#print axioms acceptedEqSubstGroundedRead
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
