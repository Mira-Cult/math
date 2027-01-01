import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

def SignedAtom (a:M):Prop:=(F a=Z∨F a=O)∧(F (G a)=Z∨F (G a)=O)
def AtomFalse (a:M):Prop:=(F a=Z∧¬Identity.atomTruth (G a) Z)∨(F a=O∧Identity.atomTruth (G a) Z)

theorem signedGroundTag (s:Bool)(p:Form)(e:M):F (signedGround s p e)=if s then Z else O:=by
  cases s <;> simp only [signedGround,Bool.false_eq_true,ite_true,ite_false,Signed.rawPos,Signed.rawNeg,fstPair]
theorem signedGroundBody (s:Bool)(p:Form)(e:M):G (signedGround s p e)=groundCode p e:=by
  cases s <;> simp only [signedGround,Bool.false_eq_true,ite_true,ite_false,Signed.rawPos,Signed.rawNeg,sndPair]
theorem rowAtomicKind (r:Row)(e:M)(h:SignedAtom (r.litM e)):r.plan.kind=0:=by
  have tag:=h.2
  unfold Row.litM at tag
  rw [signedGroundBody] at tag
  rcases r with ⟨off,s,p,P⟩
  cases P
  all_goals try rfl
  case flip Q=>
    rw [groundCodeNeg,NumericSyntax.Model.rawNeg,fstPair] at tag
    exact False.elim (tag.elim (litNe 4 0 (by decide)) (litNe 4 1 (by decide)))
  case impPos Q R =>
    rw [groundCodeImp,NumericSyntax.Model.rawImp,fstPair] at tag
    exact False.elim (tag.elim (litNe 3 0 (by decide)) (litNe 3 1 (by decide)))
  case impNeg Q R =>
    rw [groundCodeImp,NumericSyntax.Model.rawImp,fstPair] at tag
    exact False.elim (tag.elim (litNe 3 0 (by decide)) (litNe 3 1 (by decide)))
  case allPos v Q=>
    rw [groundCodeAll,NumericSyntax.Model.rawAll,fstPair] at tag
    exact False.elim (tag.elim (litNe 5 0 (by decide)) (litNe 5 1 (by decide)))
  case allNeg v Q=>
    rw [groundCodeAll,NumericSyntax.Model.rawAll,fstPair] at tag
    exact False.elim (tag.elim (litNe 5 0 (by decide)) (litNe 5 1 (by decide)))

theorem rowAtomReject (r:Row)(e:M)(h:Bad r.plan e)(ha:SignedAtom (r.litM e)):AtomFalse (r.litM e):=by
  have hfalse:=rowAtomFalse r e Z h (rowAtomicKind r e ha)
  rcases r with ⟨off,s,p,P⟩
  unfold AtomFalse Row.litM
  rw [signedGroundTag,signedGroundBody]
  cases s
  · exact .inr ⟨rfl,hfalse⟩
  · exact .inl ⟨rfl,hfalse⟩
theorem graphMarkerAtomReject (m:M)(h:at1 (markGuardPR goalRows) m=O)
    (ha:SignedAtom (at1 (markLiteralPR goalRows) m)):AtomFalse (at1 (markLiteralPR goalRows) m):=by
  obtain ⟨r,hr,e,bad⟩:=markAdmitted goalRows m h
  have nd:(goalRows.map Row.label).Nodup:=by unfold goalRows;rw [rowLabels];exact List.nodup_range'
  have eq:at1 (markLiteralPR goalRows) m=r.litM (G m):=by conv_lhs=>rw [e];rw [markLiteralAt _ nd _ hr]
  rw [eq] at ha ⊢
  exact rowAtomReject _ _ bad ha

theorem goalMarkerSigned (f n m k:M)(h:at3 goalMarkGuardPR (pairN f n) m k=O):
    F (at1 goalMarkLiteralPR m)=Z∨F (at1 goalMarkLiteralPR m)=O:=by
  rcases guardAdmitted _ _ _ _ h with ⟨g,rfl,bad,_⟩|⟨tag,ht,z,rfl,_,_,_⟩
  · rw [literalGraphMark]
    obtain ⟨r,hr,e,_⟩:=markAdmitted goalRows g bad
    have nd:(goalRows.map Row.label).Nodup:=by unfold goalRows;rw [rowLabels];exact List.nodup_range'
    rw [e,markLiteralAt _ nd _ hr]
    unfold Row.litM
    rw [signedGroundTag]
    split <;> simp
  · rcases tag with _|tag
    · rw [literalEntry0];unfold goalStart Signed.rawPos;rw [fstPair];exact .inl rfl
    rcases tag with _|tag
    · rw [literalEntry1];unfold goalAfterN;rw [signedGroundTag];exact .inl rfl
    rcases tag with _|tag
    · rw [literalEntry2];unfold goalBeforeZ;rw [signedGroundTag];exact .inr rfl
    rcases tag with _|tag
    · rw [literalEntry3];unfold goalAfterZ;rw [signedGroundTag];exact .inr rfl
    · omega
theorem goalMarkerAtomReject (f n m k:M)(h:at3 goalMarkGuardPR (pairN f n) m k=O)
    (ha:SignedAtom (at1 goalMarkLiteralPR m)):AtomFalse (at1 goalMarkLiteralPR m):=by
  rcases guardAdmitted _ _ _ _ h with ⟨g,rfl,bad,_⟩|⟨tag,ht,z,rfl,_,_,_⟩
  · rw [literalGraphMark] at ha ⊢
    exact graphMarkerAtomReject _ bad ha
  · have ha:=ha.2
    rcases tag with _|tag
    · rw [literalEntry0] at ha
      unfold goalStart Signed.rawPos at ha
      rw [sndPair,goalInstance,goalShape,groundCodeAll,NumericSyntax.Model.rawAll,fstPair] at ha
      exact False.elim (ha.elim (litNe 5 0 (by decide)) (litNe 5 1 (by decide)))
    rcases tag with _|tag
    · rw [literalEntry1] at ha;unfold goalAfterN Form.ex at ha
      rw [signedGroundBody,groundCodeNeg,NumericSyntax.Model.rawNeg,fstPair] at ha
      exact False.elim (ha.elim (litNe 4 0 (by decide)) (litNe 4 1 (by decide)))
    rcases tag with _|tag
    · rw [literalEntry2] at ha;unfold goalBeforeZ at ha
      rw [signedGroundBody,groundCodeAll,NumericSyntax.Model.rawAll,fstPair] at ha
      exact False.elim (ha.elim (litNe 5 0 (by decide)) (litNe 5 1 (by decide)))
    rcases tag with _|tag
    · rw [literalEntry3] at ha;unfold goalAfterZ at ha
      rw [signedGroundBody,groundCodeNeg,NumericSyntax.Model.rawNeg,fstPair] at ha
      exact False.elim (ha.elim (litNe 4 0 (by decide)) (litNe 4 1 (by decide)))
    · omega
#print axioms goalMarkerSigned
#print axioms goalMarkerAtomReject
end PALogic.Spec.PA.Signed.FalsePlan
