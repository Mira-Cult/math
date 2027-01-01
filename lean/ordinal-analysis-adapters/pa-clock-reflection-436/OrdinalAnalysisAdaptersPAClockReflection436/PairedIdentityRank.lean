import OrdinalAnalysisAdaptersPAClockReflection436.PairedIdentitySequent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR
/-- Count actual logical connectives in the positive code; add one for
the positive phase. Numerical substitution preserves logical size,
so arithmetic term length cannot change this rank. -/
def pairCountPR :PR 1:=
  let s:=one logicalSizePR plusP
  let d:=add s s
  chooseZero phaseP (inc d) d
def pairCount (p:M):M:=at1 pairCountPR p

theorem pairCountExact (p:M):pairCount p=if phM p=Z then S (at1 logicalSizePR (plusM p)⊕ₚat1 logicalSizePR (plusM p))
    else at1 logicalSizePR (plusM p)⊕ₚat1 logicalSizePR (plusM p):=by
  unfold pairCount pairCountPR at1
  simp only [chooseE,incE,addE,oneE]
  change cond (phM p) _ _=_
  by_cases h:phM p=Z
  · rw [h,condZ,ite_eq_left rfl];rfl
  · rw [condNZ h,ite_eq_right h];rfl

theorem pairCountPositive (p i:M)(h:phM p=Z)(nz:F (pairRule p i)≠Z):pairCount (pairNext p i)<ₚpairCount p:=by
  rw [pairNextPos p i h nz]
  obtain ⟨ph,ap,bn,se,re⟩:=pairNodeFields (O:M) (plusM p) (minusM p)
    (consN (F (G (pairRule p i))) (if F (pairRule p i)=lit 2 then consN (G (G (pairRule p i))) (seqM p) else seqM p)) i
  rw [pairCountExact,pairCountExact,ph,ap,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left h]
  exact leR _

theorem pairCountNegative (p q:M)(hp:phM p=O)(hq:phM q=Z)
    (desc:at1 logicalSizePR (plusM q)<ₚat1 logicalSizePR (plusM p)):pairCount q<ₚpairCount p:=by
  rw [pairCountExact,pairCountExact,ite_eq_left hq,hp,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  have e:=leTrans (leAddRight desc (S (at1 logicalSizePR (plusM q)))) (leAddLeft (at1 logicalSizePR (plusM p)) desc)
  rw [addS,addSucc] at e
  exact e
#print axioms pairCountPositive
#print axioms pairCountNegative
end PALogic.Spec.PA.Signed.PairedIdentity
