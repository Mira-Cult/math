import OrdinalAnalysisAdaptersPAClockReflection436.K1AcceptedIngress
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR

/-- Retained-sequent rule for a negative implication, choosing its left
or right component according to the same numerical branch convention as
`Identity.nextPR`. -/
def conjExtendPR : PR 3:=
  let r:=two principalPR (negativePR (.proj 0)) .zero
  prepend (chooseZero (.proj 2) (lhsView r) (rhsView r)) (.proj 1)
def conjExtend (a w i:M):M:=at3 conjExtendPR a w i

theorem conjExtendImp (a b w i:M):conjExtend (impN a b) w i=if i=Z then consN (Signed.rawPos a) w else consN (Signed.rawNeg b) w:=by
  unfold conjExtend conjExtendPR at3 prepend
  simp only [incE,pairE,lhsView,rhsView,oneE,twoE,Equations.proj,fE,gE,Equations.zero,negativePR,chooseE,constE]
  change consN (cond i (F (G (principalM (Signed.rawNeg (impN a b)) Z))) (G (G (principalM (Signed.rawNeg (impN a b)) Z)))) w=_
  rw [principalImpNeg,Signed.pv,sndPair,fstPair,sndPair]
  by_cases hz:i=Z
  · rw [hz,condZ,ite_eq_left rfl]
  · rw [condNZ hz,ite_eq_right hz]

/-- Retained-sequent rule for a signed negation. The sign change is
computed by the actual signed principal view, not by a replacement AST. -/
def negExtendPR : PR 2:=prepend (lhsView (two principalPR (.proj 0) .zero)) (.proj 1)
def negExtend (s w:M):M:=at2 negExtendPR s w

theorem negExtendPos (a w:M):negExtend (Signed.rawPos (negN a)) w=consN (Signed.rawNeg a) w:=by
  unfold negExtend negExtendPR at2 prepend
  simp only [incE,pairE,lhsView,oneE,twoE,Equations.proj,fE,gE,Equations.zero]
  change consN (F (G (principalM (Signed.rawPos (negN a)) Z))) w=_
  rw [principalNegPos,Signed.pv,sndPair,fstPair]
theorem negExtendNeg (a w:M):negExtend (Signed.rawNeg (negN a)) w=consN (Signed.rawPos a) w:=by
  unfold negExtend negExtendPR at2 prepend
  simp only [incE,pairE,lhsView,oneE,twoE,Equations.proj,fE,gE,Equations.zero]
  change consN (F (G (principalM (Signed.rawNeg (negN a)) Z))) w=_
  rw [principalNegNeg,Signed.pv,sndPair,fstPair]

/-- Common factory: starting an identity proof is legal exactly when the
same valid formula occurs in both signs in the retained sequent. -/
theorem prefixIdentityValid (a w:M)(ha:at1 formHeightPR a≠Z)
    (hp:member (Signed.rawPos a) w)(hn:member (Signed.rawNeg a) w):identityAdmitted (nodeM Z a w Z):=by
  apply (identityAdmittedExact _).mpr
  obtain ⟨ph,fo,se,re⟩:=nodeFields (Z:M) a w Z
  unfold validIdentity
  rw [ph,fo,se]
  exact ⟨ha,hp,hn,.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩
#print axioms conjExtendImp
#print axioms negExtendPos
#print axioms prefixIdentityValid
end PALogic.Spec.PA.Signed.Identity
