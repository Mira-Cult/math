import OrdinalAnalysisAdaptersPAModel436.SourceGroundingMasked
import OrdinalAnalysisAdaptersPAModel436.GroundSubstitutionExact
import OrdinalAnalysisAdaptersPAClockReflection436.InductionSourceIngress

/-! Exact numeral-grounding of the original induction axiom. The bound
variable is excluded from substitution; its literal successor-variable
term commutes with every other numerical environment substitution. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.WordIndex Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR termHeightPR formSubPR termSubPR freePR varPR numeralRaw

theorem termGroundZeroLiteral (e:M):groundTerm (zeroN:M) e=zeroN := by
  unfold groundTerm
  apply Model.induction (fun k:M=>termGroundRange k (zeroN:M) e=zeroN) (by pra_matrix)
  · rw [termGroundZero]
  · intro k ih;rw [termGroundSucc,ih]
    unfold termGroundSub zeroN
    exact subZero _

theorem succVarValid (x:M):at1 termHeightPR (succN (varN x))≠Z := by
  rw [succN,varN,show (lit 0:M)=Z from rfl,termSucc,termVar]
  exact (uPos _).mpr (Equations.nz _)

theorem succVarAbsent (x k:M)(h:k≠x):
    at2 varPR (succN (varN x)) k=Z := by
  rw [succN,varN,show (lit 0:M)=Z from rfl,varSucc,varVar,ite_eq_right h]

theorem groundExceptRangeSuccSub (a e x:M)(ha:at1 formHeightPR a≠Z):∀ k:M,
    groundExceptRange k (substN a x (succN (varN x))) e x=
      substN (groundExceptRange k a e x) x (succN (varN x)) := by
  apply Model.induction (fun k:M=>groundExceptRange k (substN a x (succN (varN x))) e x=
    substN (groundExceptRange k a e x) x (succN (varN x))) (by pra_matrix)
  · rw [groundExceptZero,groundExceptZero]
  · intro k ih;rw [groundExceptSucc,groundExceptSucc,ih]
    by_cases h:k=x
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
      unfold groundSub substN
      exact formSubCommuteAbsent x _ k _ (Ne.symm h) (succVarValid x)
        (by rw [numeralHeight];exact Equations.nz _) (succVarAbsent x k h)
        (numeralNoVar _ _) _ (groundExceptValid a e x ha k)

theorem groundExceptStableAbsent (a e x b:M)(ha:at1 formHeightPR a≠Z)
    (hf:∀ z:M,b≤ₚz→at2 freePR a z=Z):∀ j:M,
    groundExceptRange (b⊕ₚj) a e x=groundExceptRange b a e x := by
  apply Model.induction (fun j:M=>groundExceptRange (b⊕ₚj) a e x=groundExceptRange b a e x) (by pra_matrix)
  · rw [addZ]
  · intro j ih;rw [addS,groundExceptSucc,ih]
    split
    · rfl
    · exact formSubAbsent _ _ _ (groundExceptValid a e x ha b)
       (groundExceptFreePreserved a e x _ ha (hf _ (leParts _ _)) b)

theorem groundExceptSuccSub (a e x:M)(ha:at1 formHeightPR a≠Z):
    groundExcept (substN a x (succN (varN x))) e x=
      substN (groundExcept a e x) x (succN (varN x)) := by
  let t:=succN (varN x)
  let p:=substN a x t
  let b:=S (a⊕ₚt)
  have ht:=succVarValid x
  have hp:at1 formHeightPR p≠Z:=formSubHeight _ _ ht _ ha
  have ab:a<ₚb:=leSucc (leParts _ _)
  have tb:t<ₚb:=leSucc (leParts' _ _)
  have hf:∀ z:M,b≤ₚz→at2 freePR p z=Z:=by
    intro z h
    exact formFreePreserved x t z (termFreeAbove z t (leTrans tb h) ht) a ha (formFreeAbove z a (leTrans ab h) ha)
  have ex:=groundExceptStableAbsent p e x b hp hf (S p)
  rw [groundExceptAt p e x _ hp (leParts' _ _)] at ex
  change groundExcept p e x=_
  rw [ex,groundExceptRangeSuccSub a e x ha b,groundExceptAt a e x _ ha ab]

#print axioms groundExceptSuccSub
#print axioms groundExceptImp
#print axioms termGroundZeroLiteral
end PALogic.Spec.PA.NumericSyntax.Model
