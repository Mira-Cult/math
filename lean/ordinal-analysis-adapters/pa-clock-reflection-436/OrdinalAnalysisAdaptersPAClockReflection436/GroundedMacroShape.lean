import OrdinalAnalysisAdaptersPAClockReflection436.K2K3Read
import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierRead
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingPrinter
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingUpdate
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingMasked
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR freePR
private theorem impValid (a b:M)(ha:at1 formHeightPR a≠Z)(hb:at1 formHeightPR b≠Z):at1 formHeightPR (impN a b)≠Z:=by rw [impN,formImp];exact (bPos _ _).mpr ⟨ha,hb⟩
private theorem negValid (a:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (negN a)≠Z:=by rw [negN,formNeg];exact (uPos _).mpr ha
private theorem allValid (x a:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (allN x a)≠Z:=by rw [allN,formAll];exact (uPos _).mpr ha

/-- Grounded K2 is still literally K2 of three valid grounded formulas. -/
theorem groundedK2Shape (d f e:M)(h:VProof d f)(tag:F (G d)=lit 3):
    ∃ a b c:M,at1 formHeightPR a≠Z∧at1 formHeightPR b≠Z∧at1 formHeightPR c≠Z∧
      ground (G f) e=impN (impN a (impN b c)) (impN (impN a b) (impN a c)):=by
  obtain ⟨p,q,r,hp,hq,hr,eq⟩:=acceptedK2Read d f h tag
  have hp' := ((vFormIff p).mp hp).2
  have hq' := ((vFormIff q).mp hq).2
  have hr' := ((vFormIff r).mp hr).2
  refine ⟨ground (G p) e,ground (G q) e,ground (G r) e,groundRangeValid _ _ hp' _,groundRangeValid _ _ hq' _,groundRangeValid _ _ hr' _,?_⟩
  rw [eq,groundImp _ _ e (impValid _ _ hp' (impValid _ _ hq' hr')) (impValid _ _ (impValid _ _ hp' hq') (impValid _ _ hp' hr')),
      groundImp _ _ e hp' (impValid _ _ hq' hr'),groundImp _ _ e hq' hr',
      groundImp _ _ e (impValid _ _ hp' hq') (impValid _ _ hp' hr'),groundImp _ _ e hp' hq',groundImp _ _ e hp' hr']

theorem groundedK3Shape (d f e:M)(h:VProof d f)(tag:F (G d)=lit 4):
    ∃ a b:M,at1 formHeightPR a≠Z∧at1 formHeightPR b≠Z∧ground (G f) e=impN (impN (negN b) (negN a)) (impN a b):=by
  obtain ⟨p,q,hp,hq,eq⟩:=acceptedK3Read d f h tag
  have hp' := ((vFormIff p).mp hp).2
  have hq' := ((vFormIff q).mp hq).2
  refine ⟨ground (G p) e,ground (G q) e,groundRangeValid _ _ hp' _,groundRangeValid _ _ hq' _,?_⟩
  rw [eq,groundImp _ _ e (impValid _ _ (negValid _ hq') (negValid _ hp')) (impValid _ _ hp' hq'),
      groundImp _ _ e (negValid _ hq') (negValid _ hp'),groundNeg _ e hq',groundNeg _ e hp',groundImp _ _ e hp' hq']

theorem groundedAllDistShape (d f e:M)(h:VProof d f)(tag:F (G d)=lit 5):
    ∃ x a b:M,at1 formHeightPR a≠Z∧at1 formHeightPR b≠Z∧
      ground (G f) e=impN (allN x (impN a b)) (impN (allN x a) (allN x b)):=by
  obtain ⟨x,p,q,hp,hq,eq⟩:=acceptedAllDistRead d f h tag
  have hp' := ((vFormIff p).mp hp).2
  have hq' := ((vFormIff q).mp hq).2
  refine ⟨x,groundExcept (G p) e x,groundExcept (G q) e x,groundExceptValid _ _ _ hp' _,groundExceptValid _ _ _ hq' _,?_⟩
  rw [eq,groundImp _ _ e (allValid _ _ (impValid _ _ hp' hq')) (impValid _ _ (allValid _ _ hp') (allValid _ _ hq')),
      groundImp _ _ e (allValid _ _ hp') (allValid _ _ hq'),groundAll x _ e (impValid _ _ hp' hq'),groundAll x _ e hp',groundAll x _ e hq',
      groundExceptImp (G p) (G q) e x hp' hq']

theorem groundedAllVacuousShape (d f e:M)(h:VProof d f)(tag:F (G d)=lit 6):
    ∃ x a:M,at1 formHeightPR a≠Z∧at2 freePR a x=Z∧ground (G f) e=impN a (allN x a):=by
  obtain ⟨x,p,hp,hf,eq⟩:=acceptedAllVacuousRead d f h tag
  have hp' := ((vFormIff p).mp hp).2
  refine ⟨x,ground (G p) e,groundRangeValid _ _ hp' _,groundRangeFreePreserved _ _ _ hp' hf _,?_⟩
  rw [eq,groundImp _ _ e hp' (allValid _ _ hp'),groundAll x _ e hp',groundExceptAbsent _ _ _ hp' hf]
#print axioms groundedK2Shape
#print axioms groundedAllDistShape
#print axioms groundedAllVacuousShape
end PALogic.Spec.PA.Signed.MacroPrefix
