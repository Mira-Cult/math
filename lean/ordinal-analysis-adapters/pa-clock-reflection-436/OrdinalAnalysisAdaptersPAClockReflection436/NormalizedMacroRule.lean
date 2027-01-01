import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem rawPrincipal (f:RawFamily)(L:Law f M)(p i:M)(h:f.valid p):F (G (f.ruleM p i))=f.principalM p:=by rw [(L.localRule p i h).2.1,viewPrincipal]
theorem rawWitness (f:RawFamily)(L:Law f M)(p i:M)(h:f.valid p):F (G (G (f.ruleM p i)))=f.witnessM p i:=by rw [(L.localRule p i h).2.1,viewWitness]
theorem rawMember (f:RawFamily)(L:Law f M)(p r i:M)(h:f.valid p):member (f.principalM p) (appendM r (f.endM p)):=(memberAppend _ _ _).mpr (.inr ((L.localRule p i h).1))

/-- The actual normalized source rule carries its genuine selected
signed principal and one or two actual branch literals, with the
only extra literal being the actual universal numerical absence
marker. No proper macro branch can add any other context. -/
theorem stepLocal (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s):
    let v:=ruleM f s i
    member (F (G v)) (endM f s)∧
    (if F v=lit 3 then pairIntro (G (G (G v))) (RawFamily.absent (F (G (G v)))) (endM f s) (nextEnd f s i)
      else unaryIntro (G (G (G v))) (endM f s) (nextEnd f s i)):=by
  dsimp only
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · have raw:=L.localRule p i hp
    rw [ruleNormal] -- actual selected code readback
    -- rewrite the child through the fixed next-end projection
    rw [nextEndExact,advanceNormal,endNormal]
    by_cases d:f.tagM p i=lit 8
    · rw [ite_eq_left d,ite_eq_left d,outputEndMacro,endPending]
      simp only [NormalizedIdentity.viewM,fstPair,sndPair,ite_eq_right (litNe 2 3 (by decide))]
      exact ⟨rawMember f L p r i hp,fun _ h=>h⟩
    · rw [ite_eq_right d,ite_eq_right d]
      by_cases e:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left e,ite_eq_left e,outputEndResource,(ResourceIdentity.resourceLeafFields _).2.1]
        simp only [NormalizedIdentity.viewM,fstPair,sndPair,ite_eq_right (litNe 4 3 (by decide))]
        exact ⟨rawMember f L p r i hp,resourceRoster _ _ _ (L.exMarker p i r hp hm e.1)⟩
      · rw [ite_eq_right e,ite_eq_right e,finishEnd f L p i _ hp]
        have sx:macroExpandM (f.principalM p) (f.witnessM p i) i (f.endM p)=consN (G (G (G (f.ruleM p i)))) (f.endM p):=by
          rw [raw.2.1]
          exact expandSingle _ _ _ _ (raw.2.1 ▸ d)
        rw [sx,rawPrincipal f L p i hp,rawWitness f L p i hp]
        refine ⟨rawMember f L p r i hp,?_⟩
        change (if f.tagM p i=lit 3 then _ else _)
        by_cases u:f.tagM p i=lit 3
        · rw [ite_eq_left u,updateRoster,u,ite_eq_left rfl,L.allWitness p i hp u]
          exact universalRoster _ _ _ _
        · rw [ite_eq_right u,updateRoster,ite_eq_right u]
          exact unaryRoster _ _ _
  · rw [rulePending,nextEndExact,advancePending,finishEnd f L p j r hp,endPending]
    have rr: f.ruleM p j=macroRuleViewM (f.principalM p) (f.witnessM p j) j:=(L.localRule p j hp).2.1
    have exp:macroExpandM (f.principalM p) (f.witnessM p j) j (f.endM p)=
      consN (G (G (G (f.ruleM p j)))) (consN (G (G (PALogic.Spec.PA.Signed.principalM (f.principalM p) (f.witnessM p j)))) (f.endM p)):=by
      rw [rr]
      exact expandDouble _ _ _ _ (doubleTag f L p j hp t)
    rw [exp]
    simp only [NormalizedIdentity.viewM,fstPair,sndPair,ite_eq_right (litNe 2 3 (by decide))]
    exact ⟨memberTail _ _ _ (rawMember f L p r j hp),pendingRoster _ _ _ _⟩

#print axioms stepLocal
end PALogic.Spec.PA.Signed.NormalizedMacro
