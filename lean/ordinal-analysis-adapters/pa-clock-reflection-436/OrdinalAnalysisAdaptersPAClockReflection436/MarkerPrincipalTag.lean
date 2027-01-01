import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerLocal
import OrdinalAnalysisAdaptersPAClockReflection436.MarkerFalseAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.Signed
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
theorem bodyEqTag (a b:Term)(e:M):F (groundCode (.eq a b) e)=Z:=by
  unfold groundCode;rw [fixedEq,groundEq _ _ _ (fixedTermHeight _) (fixedTermHeight _),eqN,fstPair];rfl
theorem bodyLtTag (a b:Term)(e:M):F (groundCode (.lt a b) e)=O:=by
  unfold groundCode;rw [fixedLt,groundLt _ _ _ (fixedTermHeight _) (fixedTermHeight _),ltN,fstPair];rfl
theorem rowKindFromPrincipal (r:Row)(e:M)(h:¬SignedAtom (r.litM e)):
    F (principalM (r.litM e) Z)=lit r.plan.kind:=by
  rcases r with ⟨off,s,p,P⟩
  cases P
  case eqPos a b=>
    exact False.elim (h ⟨.inl (by unfold Row.litM;rw [signedGroundTag];rfl),.inl (by unfold Row.litM;rw [signedGroundBody,bodyEqTag])⟩)
  case eqNeg a b=>
    exact False.elim (h ⟨.inr (by unfold Row.litM;rw [signedGroundTag];rfl),.inl (by unfold Row.litM;rw [signedGroundBody,bodyEqTag])⟩)
  case ltPos a b=>
    exact False.elim (h ⟨.inl (by unfold Row.litM;rw [signedGroundTag];rfl),.inr (by unfold Row.litM;rw [signedGroundBody,bodyLtTag])⟩)
  case ltNeg a b=>
    exact False.elim (h ⟨.inr (by unfold Row.litM;rw [signedGroundTag];rfl),.inr (by unfold Row.litM;rw [signedGroundBody,bodyLtTag])⟩)
  case impPos P Q=>
    change F (principalM (signedGround true (.imp _ _) e) Z)=lit 2
    rw [impPosLocal,pv,fstPair]
  case impNeg P Q=>
    change F (principalM (signedGround false (.imp _ _) e) Z)=lit 1
    rw [impNegLocal,pv,fstPair]
  case flip P=>
    change F (principalM (signedGround _ (.neg _) e) Z)=lit 5
    rw [negLocal,pv,fstPair]
  case allPos v P=>
    change F (principalM (signedGround true (.all _ _) e) Z)=lit 3
    rw [allPosLocal,pv,fstPair]
  case allNeg g P=>
    change F (principalM (signedGround false (.all _ _) e) Z)=lit 4
    rw [allNegLocal,pv,fstPair]

theorem graphKindFromPrincipal (g:M)(hg:at1 (markGuardPR goalRows) g=O)
    (h:¬SignedAtom (at1 (markLiteralPR goalRows) g)):
    at1 (markKindPR goalRows) g=F (principalM (at1 (markLiteralPR goalRows) g) Z):=by
  obtain ⟨r,hr,eq,_⟩:=markAdmitted goalRows g hg
  have nd:(goalRows.map Row.label).Nodup:=by unfold goalRows;rw [rowLabels];exact List.nodup_range'
  rw [eq,markLiteralAt _ nd _ hr] at h
  rw [eq,markKindAt _ nd _ hr,markLiteralAt _ nd _ hr]
  exact (rowKindFromPrincipal _ _ h).symm

theorem goalKindFromPrincipal (f n m k:M)(hg:at3 goalMarkGuardPR (pairN f n) m k=O)
    (h:¬SignedAtom (at1 goalMarkLiteralPR m)):
    at1 goalMarkKindPR m=F (principalM (at1 goalMarkLiteralPR m) Z):=by
  rcases guardAdmitted _ _ _ _ hg with ⟨g,rfl,bad,_⟩|⟨tag,ht,z,rfl,_,_,_⟩
  · rw [literalGraphMark] at h
    rw [literalGraphMark,kindGraphMark]
    exact graphKindFromPrincipal _ bad h
  · rcases tag with _|tag
    · rw [literalEntry0,kindEntry0];unfold goalStart
      rw [goalInstance]
      change (lit 3:M)=F (principalM (signedGround true templatePA (put 0 f Z)) Z)
      rw [goalShape,allPosLocal,pv,fstPair]
    rcases tag with _|tag
    · rw [literalEntry1,kindDispatch];unfold entryMark goalAfterN Form.ex
      rw [fstPair,ite_eq_right (litNe 1 0 (by decide)),ite_eq_left rfl,negLocal,pv,fstPair]
    rcases tag with _|tag
    · rw [literalEntry2,kindDispatch];unfold entryMark goalBeforeZ
      rw [fstPair,ite_eq_right (litNe 2 0 (by decide)),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl,allNegLocal,pv,fstPair]
    rcases tag with _|tag
    · rw [literalEntry3,kindDispatch];unfold entryMark goalAfterZ
      rw [fstPair,ite_eq_right (litNe 3 0 (by decide)),ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_left rfl,negLocal,pv,fstPair]
    · omega
#print axioms goalKindFromPrincipal
end PALogic.Spec.PA.Signed.FalsePlan
