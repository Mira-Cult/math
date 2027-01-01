import OrdinalAnalysisAdaptersPAModel436.SourceGrounding
import OrdinalAnalysisAdaptersPAModel436.PAModelGuards

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.WordIndex Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR termHeightPR freePR numeralRaw wordGetDPR
abbrev rawImp (a b:M) := pairN (lit 3) (pairN a b)
abbrev rawNeg (a:M) := pairN (lit 4) a
abbrev rawAll (x a:M) := pairN (lit 5) (pairN x a)

theorem groundRangeImp (a b e:M):
    ∀ k:M,groundRange k (rawImp a b) e=rawImp (groundRange k a e) (groundRange k b e):=by
  apply Aperture.PRA.Model.induction (fun k:M=>groundRange k (rawImp a b) e=rawImp (groundRange k a e) (groundRange k b e)) (by pra_matrix)
  · rw [groundRangeZero,groundRangeZero,groundRangeZero]
  · intro k ih;rw [groundRangeSucc,groundRangeSucc,groundRangeSucc,ih]
    exact subImp ..

theorem groundRangeNeg (a e:M):
    ∀ k:M,groundRange k (rawNeg a) e=rawNeg (groundRange k a e):=by
  apply Aperture.PRA.Model.induction (fun k:M=>groundRange k (rawNeg a) e=rawNeg (groundRange k a e)) (by pra_matrix)
  · rw [groundRangeZero,groundRangeZero]
  · intro k ih;rw [groundRangeSucc,groundRangeSucc,ih]
    exact subNeg ..

theorem groundRangeAll (a e x:M):
    ∀ k:M,groundRange k (rawAll x a) e=rawAll x (groundExceptRange k a e x):=by
  apply Aperture.PRA.Model.induction (fun k:M=>groundRange k (rawAll x a) e=rawAll x (groundExceptRange k a e x)) (by pra_matrix)
  · rw [groundRangeZero,groundExceptZero]
  · intro k ih;rw [groundRangeSucc,ih,groundExceptSucc]
    unfold groundSub
    rw [subAll]
    split <;> rfl

theorem groundSubCommute (x n y m a:M) (h:x≠y)(ha:at1 formHeightPR a≠Z):
    groundSub y m (groundSub x n a)=groundSub x n (groundSub y m a):=
  formSubCommuteAbsent x _ y _ h
    (by rw [numeralHeight];exact Equations.nz _)
    (by rw [numeralHeight];exact Equations.nz _)
    (numeralNoVar _ _) (numeralNoVar _ _) a ha

theorem groundExceptSubCommute (a e x n:M)(ha:at1 formHeightPR a≠Z):
    ∀ k:M,groundSub x n (groundExceptRange k a e x)=
      groundExceptRange k (groundSub x n a) e x:=by
  apply Aperture.PRA.Model.induction (fun k:M=>groundSub x n (groundExceptRange k a e x)=
    groundExceptRange k (groundSub x n a) e x) (by pra_matrix)
  · rw [groundExceptZero,groundExceptZero]
  · intro k ih;rw [groundExceptSucc,groundExceptSucc]
    by_cases h:k=x
    · rw [ite_eq_left h,ite_eq_left h,ih]
    · rw [ite_eq_right h,ite_eq_right h,
        groundSubCommute k (at2 wordGetDPR k e) x n _ h (groundExceptValid a e x ha k),ih]

theorem groundRangeFreePreserved (a e z:M)(ha:at1 formHeightPR a≠Z)(hf:at2 freePR a z=Z):
    ∀ k:M,at2 freePR (groundRange k a e) z=Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at2 freePR (groundRange k a e) z=Z) (by pra_matrix)
  · rw [groundRangeZero];exact hf
  · intro k ih;rw [groundRangeSucc]
    exact formFreePreserved k _ z (numeralNoVar _ _) _ (groundRangeValid a e ha k) ih

theorem groundExceptFreePreserved (a e x z:M)(ha:at1 formHeightPR a≠Z)(hf:at2 freePR a z=Z):
    ∀ k:M,at2 freePR (groundExceptRange k a e x) z=Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at2 freePR (groundExceptRange k a e x) z=Z) (by pra_matrix)
  · rw [groundExceptZero];exact hf
  · intro k ih;rw [groundExceptSucc];split
    · exact ih
    · exact formFreePreserved k _ z (numeralNoVar _ _) _ (groundExceptValid a e x ha k) ih

theorem groundRangeRemoves (a e z:M)(ha:at1 formHeightPR a≠Z):
    ∀ k:M,z<ₚk→at2 freePR (groundRange k a e) z=Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>z<ₚk→at2 freePR (groundRange k a e) z=Z)
    (by unfold LTh LEq;pra_matrix)
  · intro h;exact False.elim (noSuccZ _ h)
  · intro k ih hz
    rw [groundRangeSucc]
    have h:z≤ₚk:=lePred hz
    rcases ltOrEq h with l|eq
    · exact formFreePreserved k _ z (numeralNoVar _ _) _ (groundRangeValid a e ha k) (ih l)
    · subst z
      exact formFreeRemoved k _ (numeralNoVar _ _) _ (groundRangeValid a e ha k)

theorem groundRangeStable (a e b:M)(ha:at1 formHeightPR a≠Z)(ab:a<ₚb):
    ∀ j:M,groundRange (b⊕ₚj) a e=groundRange b a e:=by
  apply Aperture.PRA.Model.induction (fun j:M=>groundRange (b⊕ₚj) a e=groundRange b a e) (by pra_matrix)
  · rw [addZ]
  · intro j ih;rw [addS,groundRangeSucc,ih]
    exact formSubAbsent _ _ _ (groundRangeValid a e ha b)
      (groundRangeFreePreserved a e _ ha (formFreeAbove _ a (leTrans ab (leParts _ _)) ha) b)

theorem groundExceptStable (a e x b:M)(ha:at1 formHeightPR a≠Z)(ab:a<ₚb):
    ∀ j:M,groundExceptRange (b⊕ₚj) a e x=groundExceptRange b a e x:=by
  apply Aperture.PRA.Model.induction (fun j:M=>groundExceptRange (b⊕ₚj) a e x=groundExceptRange b a e x) (by pra_matrix)
  · rw [addZ]
  · intro j ih;rw [addS,groundExceptSucc,ih];split
    · rfl
    · exact formSubAbsent _ _ _ (groundExceptValid a e x ha b)
        (groundExceptFreePreserved a e x _ ha (formFreeAbove _ a (leTrans ab (leParts _ _)) ha) b)

abbrev ground (a e:M) := groundRange (S a) a e
abbrev groundExcept (a e x:M) := groundExceptRange (S a) a e x

theorem groundClosed (a e z:M)(ha:at1 formHeightPR a≠Z):
    at2 freePR (ground a e) z=Z:=by
  by_cases h:z<ₚS a
  · exact groundRangeRemoves a e z ha _ h
  · have h':S a≤ₚz:=by
      rcases leOrLt (S a) z with l|l
      · exact l
      · exact False.elim (h l)
    exact groundRangeFreePreserved a e z ha (formFreeAbove z a h' ha) _

#print axioms groundRangeAll
#print axioms groundExceptSubCommute
#print axioms groundClosed
end PALogic.Spec.PA.NumericSyntax.Model
