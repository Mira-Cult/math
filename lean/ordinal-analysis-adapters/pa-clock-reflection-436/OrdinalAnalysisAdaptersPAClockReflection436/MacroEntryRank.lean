import OrdinalAnalysisAdaptersPAClockReflection436.MacroCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem rankValid (f:RawFamily)(s:M):validM (rankM f s)=O:=by rw [rankExact];exact SmallRank.rankValid _ _
theorem rawChildPositive (f:RawFamily)(L:Law f M)(p i:M)(h:f.valid p):O≤ₚrawChildCount f p i:=by
  rw [rawChildCountExact]
  rcases (L.localRule p i h).2.2.2 with ⟨t,hv,_,_⟩|⟨t,hv,_,_⟩
  · rw [t,condZ];exact leTrans (leStep _) (L.countRoom _ hv)
  · rw [t,condNZ (show (O:M)≠Z from Equations.nz _)]
    have nz:=Identity.identityCountPositive _ hv
    rcases casesZS (Identity.countM (G (f.stepM p i))) with z|⟨k,z⟩
    · exact False.elim (nz z)
    · rw [z];exact leSucc (leZ _)
theorem tailRoom (f:RawFamily)(L:Law f M)(s:M)(h:Valid f s):(lit 2:M)≤ₚtailM f s:=by
  have tr3:triple (O:M)=lit 3:=by change triple (S Z)=_;rw [tripleSucc];unfold triple;rw [addZ,addZ];rfl
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,i,hp,hm,t,rfl⟩
  · rw [tailNormal]
    have e:=tripleMono (leTrans (leStep (O:M)) (L.countRoom p hp))
    rw [tr3] at e;exact leTrans (macroLitLe 2 3 (by decide)) e
  · rw [tailPending]
    have e:=tripleMono (rawChildPositive f L p i hp);rw [tr3] at e
    exact leTrans (macroLitLe 2 3 (by decide)) (leTrans e (leStep _))
theorem rankLarge (m:SourceMacro)(s:M)(h:Valid m.rawFamily s):lessM (consN Z Z) (rankM m.rawFamily s)=O:=by
  have q:lessM (Identity.finiteOrdinal (O:M)) (Identity.finiteOrdinal (tailM m.rawFamily s))=O:=Identity.finiteOrdinalStrict _ _ (tailRoom m.rawFamily m.law s h)
  rw [Identity.finiteOrdinalExact,Identity.finiteOrdinalExact] at q
  change lessM (copiesM (S Z:M) Z Z) (copiesM (tailM m.rawFamily s) Z Z)=O at q
  rw [copiesSucc,copiesZero] at q
  rw [rankExact,rankZero];exact q

theorem principalStable (f:RawFamily)(L:Law f M)(s i j:M)(h:Valid f s):F (G (ruleM f s i))=F (G (ruleM f s j)):=by
  have normalP (p r q:M)(hp:f.valid p):F (G (ruleM f (normalM p r) q))=f.principalM p:=by
    rw [ruleNormal]
    by_cases d:f.tagM p q=lit 8
    · rw [ite_eq_left d,NormalizedIdentity.viewM,sndPair,fstPair]
    · rw [ite_eq_right d]
      by_cases e:f.tagM p q=lit 4∧q=Z
      · rw [ite_eq_left e,NormalizedIdentity.viewM,sndPair,fstPair]
      · rw [ite_eq_right e,rawPrincipal f L p q hp]
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,q,hp,hm,t,rfl⟩
  · rw [normalP p r i hp,normalP p r j hp]
  · rw [rulePending,rulePending]

theorem disjRawTag (f:RawFamily)(L:Law f M)(p r i:M)(h:f.valid p)(t:tagM f (normalM p r) i=lit 2):f.tagM p i=lit 8:=by
  by_contra d;rw [normalTag,ite_eq_right d] at t
  rcases L.tags p i h with z|z|z|z|z
  · exact litNe 1 2 (by decide) (z.symm.trans t)
  · exact litNe 3 2 (by decide) (z.symm.trans t)
  · exact litNe 4 2 (by decide) (z.symm.trans t)
  · exact litNe 5 2 (by decide) (z.symm.trans t)
  · exact d z

theorem disjSideNormal (f:RawFamily)(L:Law f M)(p r i:M)(hp:f.valid p)(t:tagM f (normalM p r) i=lit 2):
    F (G (G (ruleM f (normalM p r) i)))=Z:=by
  rw [ruleNormal,ite_eq_left (disjRawTag f L p r i hp t),NormalizedIdentity.viewM,sndPair,sndPair,fstPair]
theorem disjSidePending (f:RawFamily)(p r i j:M):F (G (G (ruleM f (pendingM p r i) j)))=O:=by
  rw [rulePending,NormalizedIdentity.viewM,sndPair,sndPair,fstPair]
#print axioms rankLarge
#print axioms principalStable
end PALogic.Spec.PA.Signed.NormalizedMacro
